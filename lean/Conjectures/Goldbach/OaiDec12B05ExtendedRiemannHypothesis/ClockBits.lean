import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockIntegerEstimates
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockFormula2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Integer/Estimates.lean (part 2) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
open Real
variable (p : Params)
variable (η : ℝ) {C : Type}
variable {η}

/- Therefore split-input widths are in range of the fan estimate. -/
set_option maxRecDepth 10000 in
theorem width_le_Q (hη : 0 ≤ η) (hη' : η ≤ (p.B : ℝ) ^ 402) :
    ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 ≤ Q p := by
  exact (Classical.byContradiction (fun premise1 => @splitGuard ((rexp ((↑p.B : ℝ) ^ 50) : ℝ)) (2 * (((↑p.m : ℝ) *
      (↑p.B : ℝ) ^ 200 : ℝ))) (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux2_2 := @Rules.log_two_false;
      let aux2_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux2_4 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
      let aux2_5 : ℝ := @Rules.L false aux2_4;
      let aux2_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
      let aux2_7 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_8 := @Rules.Scale.K2 false;
      let aux2_9 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_11 : ℝ := @Rules.L false aux2_10;
      let aux2_12 := @Rules.Scale.nat 1000000;
      let aux2_13 := @Rules.Scale.liftUnit false aux2_10 false 1000000 1 aux2_12;
      let aux2_14 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_15 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux2_16 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux2_17 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux2_18 := (Params.bounds p).1;
      let aux2_19 := @Asym.natLe 1000000 p.q aux2_18.1;
      let aux2_20 := show (((0 : ℝ)) : ℝ) < aux2_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_10 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_10 1 false 1000000 0 aux2_12)];
      let aux2_21 := @liftLe false aux2_10 (((↑p.q : ℝ) : ℝ)) aux2_19 aux2_20;
      let aux2_22 := @Asym.natLe p.q p.B aux2_18.2.1;
      let aux2_23 := @chainSW ((0 : ℝ)) aux2_10 (((↑p.q : ℝ) : ℝ)) aux2_20 aux2_19;
      let aux2_24 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_22 aux2_23;
      let aux2_25 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_23 aux2_22;
      let aux2_26 : ℝ := (rexp (↑p.B : ℝ) : ℝ);
      let aux2_27 : ℝ := @Rules.L false aux2_26;
      let aux2_28 : ℝ := (rexp ((↑p.B : ℝ) ^ 50) : ℝ);
      let aux2_29 : ℝ := @Rules.L false aux2_28;
      let aux2_30 := @Rules.exp_false aux2_4;
      let aux2_31 : ℝ := ((↑p.B : ℝ) ^ 200 : ℝ);
      let aux2_32 : ℝ := @Rules.L false aux2_31;
      let aux2_33 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 200 rfl).2;
      let aux2_34 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux2_35 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux2_36 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux2_37 := @chainSW ((0 : ℝ)) aux2_35 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux2_36 aux2_35 (((@Rules.npowLit false
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux2_25) (@RealTerm.eqGe aux2_35 aux2_36 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m aux2_18.2.2.1);
      let aux2_38 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux2_39 : ℝ := @Rules.L false aux2_38;
      let aux2_40 := @Rules.mul_rules false (((↑p.m : ℝ) : ℝ)) aux2_31;
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1), (show (aux2_7 : ℝ) = (@Rules.L false 2) from aux2_8),
          (show (aux2_11 : ℝ) = aux2_9 from aux2_13), (show (aux2_9 : ℝ) = ((6 * aux2_7) + aux2_14) from aux2_15),
          (show (aux2_14 : ℝ) = (6 * aux2_0) from aux2_16), (show (aux2_11 : ℝ) ≤ aux2_17 from aux2_21),
          (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_24), (show (aux2_5 : ℝ) ≤ (aux2_3 + (2 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux2_4 (((↑p.B : ℝ) : ℝ)) (aux2_6.1 aux2_25)
          (show (aux2_4 : ℝ) ≤ (4 * (((↑p.B : ℝ) : ℝ))) from by
          have normalize0 := (show (aux2_29 : ℝ) ≤ (aux2_39 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux2_28 aux2_38 aux2_30.1 premise2)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((65536 * aux2_3) : ℝ) < ((((↑p.B : ℝ) : ℝ)) + (1048576 * 1))
              from ((@Rules.log_rules false (((↑p.B : ℝ) : ℝ))).2).1 ((@Rules.nat_rules p.B).1)),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2),
              (show (aux2_27 : ℝ) = (((↑p.B : ℝ) : ℝ)) from (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2),
              (show (aux2_29 : ℝ) = aux2_4 from aux2_30.2), (show (aux2_32 : ℝ) = (200 * aux2_3) from aux2_33.2.1),
              (show (aux2_34 : ℝ) ≤ aux2_27 from @liftLe false (((↑p.m : ℝ) : ℝ)) aux2_26 (((Params.bounds p).2).1) aux2_37),
              (show (aux2_39 : ℝ) = (aux2_34 + aux2_32) from aux2_40.2.2.2.2.2.2.2.2.2.2.1 (aux2_40.1 aux2_37
              (aux2_33.1 aux2_25))), (show ((18446744073709551616 * 1) : ℝ) < aux2_4
              from @RealTerm.notLe aux2_4 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux2_4 (18446744073709551616 * 1)) aux2_5 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux2_4 1 (aux2_6.1 aux2_25))
              (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux2_5 from by linarith only [
              (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
              (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2)]),
              (show ((87975 * 1) : ℝ) < (128 * aux2_5) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_3)
              from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_17) from by linarith only [
              (show ((3519 * 1) : ℝ) < (256 * aux2_11) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_9)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux2_7) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show (aux2_7 : ℝ) = (@Rules.L false 2) from aux2_8)]), (show ((61479 * 1) : ℝ) < (6400 * aux2_14)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux2_0) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1)]),
              (show (aux2_14 : ℝ) = (6 * aux2_0) from aux2_16)]), (show (aux2_9 : ℝ) = ((6 * aux2_7) + aux2_14) from aux2_15)]),
              (show (aux2_11 : ℝ) = aux2_9 from aux2_13)]), (show (aux2_11 : ℝ) ≤ aux2_17 from aux2_21)]),
              (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_24)]), (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0]))])
              (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux2_2 := @Rules.log_two_false;
      let aux2_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux2_4 : ℝ := ((↑p.B : ℝ) ^ 50 : ℝ);
      let aux2_5 : ℝ := @Rules.L false aux2_4;
      let aux2_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 50 rfl).2;
      let aux2_7 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_8 := @Rules.Scale.K2 false;
      let aux2_9 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_11 : ℝ := @Rules.L false aux2_10;
      let aux2_12 := @Rules.Scale.nat 1000000;
      let aux2_13 := @Rules.Scale.liftUnit false aux2_10 false 1000000 1 aux2_12;
      let aux2_14 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_15 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux2_16 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux2_17 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux2_18 := (Params.bounds p).1;
      let aux2_19 := @Asym.natLe 1000000 p.q aux2_18.1;
      let aux2_20 := show (((0 : ℝ)) : ℝ) < aux2_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_10 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_10 1 false 1000000 0 aux2_12)];
      let aux2_21 := @liftLe false aux2_10 (((↑p.q : ℝ) : ℝ)) aux2_19 aux2_20;
      let aux2_22 := @Asym.natLe p.q p.B aux2_18.2.1;
      let aux2_23 := @chainSW ((0 : ℝ)) aux2_10 (((↑p.q : ℝ) : ℝ)) aux2_20 aux2_19;
      let aux2_24 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_22 aux2_23;
      let aux2_25 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_23 aux2_22;
      let aux2_26 : ℝ := ((↑p.B : ℝ) ^ 402 : ℝ);
      let aux2_27 : ℝ := @Rules.L false aux2_26;
      let aux2_28 := @Rules.log_one_rule false;
      let aux2_29 := @Rules.nat_rules p.B;
      let aux2_30 := (((@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 402 rfl).2).2).1;
      let aux2_31 : ℝ := (rexp (↑p.B : ℝ) : ℝ);
      let aux2_32 : ℝ := @Rules.L false aux2_31;
      let aux2_33 : ℝ := (rexp ((↑p.B : ℝ) ^ 50) : ℝ);
      let aux2_34 : ℝ := @Rules.L false aux2_33;
      let aux2_35 := @Rules.exp_false aux2_4;
      let aux2_36 := ((@Rules.log_rules false aux2_4).2).1 ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 50 (@Rules.powEven 25)).1);
      let aux2_37 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
      let aux2_38 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux2_39 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux2_40 := @chainSW ((0 : ℝ)) aux2_38 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux2_39 aux2_38 (((@Rules.npowLit false
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux2_25) (@RealTerm.eqGe aux2_38 aux2_39 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m aux2_18.2.2.1);
      let aux2_41 : ℝ := ((↑p.B : ℝ) * η : ℝ);
      let aux2_42 : ℝ := @Rules.L false aux2_41;
      let aux2_43 := (@Rules.weak_mul_rules false (((↑p.B : ℝ) : ℝ)) η).2 (aux2_29.2 aux2_25);
      let aux2_44 : ℝ := ((↑p.B : ℝ) * η * (↑p.m : ℝ) : ℝ);
      let aux2_45 : ℝ := @Rules.L false aux2_44;
      let aux2_46 := @Rules.nat_rules p.m;
      let aux2_47 := (@Rules.weak_mul_rules false aux2_41 (((↑p.m : ℝ) : ℝ))).1 (aux2_46.2 aux2_40);
      let aux2_48 : ℝ := (((Nat.cast (2 * p.m * p.B) : ℝ) - (↑p.m : ℝ)) * η + (↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux2_49 := @Asym.realNLe aux2_48 aux2_33 premise1;
      let aux2_50 : ℝ := (((Nat.cast (2 * p.m * p.B) : ℝ) - (↑p.m : ℝ)) * η : ℝ);
      let aux2_51 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 200 : ℝ);
      let aux2_52 := @Rules.add_rule aux2_50 aux2_51;
      let aux2_53 : ℝ := (η * (Nat.cast (2 * p.m * p.B) : ℝ) : ℝ);
      let aux2_54 : ℝ := (η * (↑p.m : ℝ) : ℝ);
      let aux2_55 : ℝ := ((Nat.cast (2 * p.m * p.B) : ℝ) - (↑p.m : ℝ) : ℝ);
      let aux2_56 : ℝ := ((Nat.cast (2 * p.m * p.B) : ℝ) : ℝ);
      let aux2_57 : ℝ := (η * (((Nat.cast (2 * p.m * p.B) : ℝ) - (↑p.m : ℝ)) * 1) : ℝ);
      let aux2_58 : ℝ := (((Nat.cast (2 * p.m * p.B) : ℝ) - (↑p.m : ℝ)) * 1 : ℝ);
      let aux2_59 := @Monomial.Proof.single η;
      let aux2_60 := @Monomial.Proof.single aux2_55;
      let aux2_61 := @Monomial.Proof.rfl' aux2_53;
      let aux2_62 := @Monomial.Proof.dist η aux2_55 (aux2_56 + (-(((↑p.m : ℝ) : ℝ)))) aux2_50 (aux2_53 + (-aux2_54))
          (@Monomial.Proof.join ((η * ((Nat.cast (2 * p.m * p.B) : ℝ) - (↑p.m : ℝ)) : ℝ)) aux2_50 aux2_57
          (@Monomial.Proof.merge η aux2_55 (η * 1) aux2_58 aux2_57 aux2_59 aux2_60 (@Monomial.Proof.takeL η 1 aux2_58 aux2_58
          (@Monomial.Proof.left aux2_58))) (@Monomial.Proof.merge aux2_55 η aux2_58 (η * 1) aux2_57 aux2_60 aux2_59
          (@Monomial.Proof.takeR η aux2_58 1 aux2_58 (@Monomial.Proof.right aux2_58))))
          (@Monomial.Proof.add η aux2_56 (-(((↑p.m : ℝ) : ℝ))) aux2_53 (-aux2_54) aux2_61
          (@Monomial.Proof.neg η (((↑p.m : ℝ) : ℝ)) aux2_54 (@Monomial.Proof.rfl' aux2_54)))
          (@Rules.sub_rule aux2_56 (((↑p.m : ℝ) : ℝ)));
      let aux2_63 : ℝ := (η * ((Nat.cast (2 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
      let aux2_64 : ℝ := ((Nat.cast (2 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux2_65 := @Monomial.Proof.dist η aux2_56 aux2_64 aux2_53 aux2_63 aux2_61 (@Monomial.Proof.rfl' aux2_63)
          (@Rules.nat_mul (2 * p.m) p.B);
      let aux2_66 : ℝ := ((↑p.B : ℝ) * η * ((Nat.cast 2 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux2_67 : ℝ := ((Nat.cast (2 * p.m) : ℝ) : ℝ);
      let aux2_68 : ℝ := ((Nat.cast 2 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux2_69 : ℝ := ((↑p.B : ℝ) * (η * ((Nat.cast (2 * p.m) : ℝ) * 1)) : ℝ);
      let aux2_70 : ℝ := ((↑p.B : ℝ) * (η * 1) : ℝ);
      let aux2_71 : ℝ := ((Nat.cast (2 * p.m) : ℝ) * 1 : ℝ);
      let aux2_72 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux2_73 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux2_74 := @Monomial.Proof.left (η * 1);
      let aux2_75 := @Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) η aux2_72 (η * 1) aux2_70 aux2_73 aux2_59
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 (η * 1) (η * 1) aux2_74);
      let aux2_76 := @Monomial.Proof.single aux2_67;
      let aux2_77 : ℝ := (η * ((Nat.cast (2 * p.m) : ℝ) * 1) : ℝ);
      let aux2_78 := @Monomial.Proof.takeL η 1 aux2_71 aux2_71 (@Monomial.Proof.left aux2_71);
      let aux2_79 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (2 * p.m) : ℝ) * 1) : ℝ);
      let aux2_80 := @Monomial.Proof.rfl' aux2_66;
      let aux2_81 := @Monomial.Proof.dist aux2_41 aux2_67 aux2_68 aux2_63 aux2_66
          (@Monomial.Proof.join (((↑p.B : ℝ) * η * (Nat.cast (2 * p.m) : ℝ) : ℝ)) aux2_63 aux2_69
          (@Monomial.Proof.merge aux2_41 aux2_67 aux2_70 aux2_71 aux2_69 aux2_75 aux2_76
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) (η * 1) aux2_71 aux2_77 aux2_78))
          (@Monomial.Proof.merge η aux2_64 (η * 1) aux2_79 aux2_69 aux2_59 (@Monomial.Proof.merge aux2_67
          (((↑p.B : ℝ) : ℝ)) aux2_71 aux2_72 aux2_79 aux2_76 aux2_73 (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux2_71 1 aux2_71
          (@Monomial.Proof.right aux2_71))) (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) (η * 1) aux2_71 aux2_77 aux2_78))) aux2_80
          (@Rules.nat_mul 2 p.m);
      let aux2_82 := @Monomial.Proof.dist aux2_41 aux2_68 (2 * (((↑p.m : ℝ) : ℝ))) aux2_66 (2 * aux2_44) aux2_80
          (@Monomial.Proof.scale aux2_41 2 (((↑p.m : ℝ) : ℝ)) aux2_44 (@Monomial.Proof.rfl' aux2_44))
          (@Rules.Scale.linear aux2_68 (((↑p.m : ℝ) : ℝ)) false 2 0 (@Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ))
          (((↑p.m : ℝ) : ℝ)) false 2 1 (@Rules.Scale.nat 2)));
      let aux2_83 : ℝ := @Rules.L false aux2_54;
      let aux2_84 := @Rules.mul_rules false η (((↑p.m : ℝ) : ℝ));
      let aux2_85 := aux2_84.2.2.2.2.1 hη aux2_46.1;
      let aux2_86 : ℝ := ((↑p.B : ℝ) ^ 200 : ℝ);
      let aux2_87 : ℝ := ((↑p.B : ℝ) * ((↑p.m : ℝ) * (η * 1)) : ℝ);
      let aux2_88 : ℝ := ((↑p.m : ℝ) * 1 : ℝ);
      let aux2_89 := @Monomial.Proof.single (((↑p.m : ℝ) : ℝ));
      let aux2_90 : ℝ := ((↑p.m : ℝ) * (η * 1) : ℝ);
      let aux2_91 := @Monomial.Proof.takeL (((↑p.m : ℝ) : ℝ)) 1 (η * 1) (η * 1) aux2_74;
      let aux2_92 := @Monomial.Proof.takeR (((↑p.m : ℝ) : ℝ)) (η * 1) 1 (η * 1) (@Monomial.Proof.right (η * 1));
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1), (show (aux2_7 : ℝ) = (@Rules.L false 2) from aux2_8),
          (show (aux2_11 : ℝ) = aux2_9 from aux2_13), (show (aux2_9 : ℝ) = ((6 * aux2_7) + aux2_14) from aux2_15),
          (show (aux2_14 : ℝ) = (6 * aux2_0) from aux2_16), (show (aux2_11 : ℝ) ≤ aux2_17 from aux2_21),
          (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_24), (show (aux2_5 : ℝ) ≤ (aux2_3 + (2 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux2_4 (((↑p.B : ℝ) : ℝ)) (aux2_6.1 aux2_25)
          (show (aux2_4 : ℝ) ≤ (4 * (((↑p.B : ℝ) : ℝ))) from by linarith only [(show ((@Rules.L false η) : ℝ) ≤ aux2_27
          from @Rules.weak_le false η aux2_26 hη' hη (show (((0 : ℝ)) : ℝ) ≤ aux2_27 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux2_3 from @chainWW ((0 : ℝ)) (@Rules.L false 1) aux2_3 (@RealTerm.eqGe
          (@Rules.L false 1) ((0 : ℝ)) aux2_28) (@liftLe false 1 (((↑p.B : ℝ) : ℝ)) (aux2_29.2 aux2_25) @Rules.one_rule)),
          (show (aux2_27 : ℝ) = (402 * aux2_3) from aux2_30)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2),
          (show (aux2_32 : ℝ) = (((↑p.B : ℝ) : ℝ)) from (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2),
          (show (aux2_27 : ℝ) = (402 * aux2_3) from aux2_30), (show (aux2_34 : ℝ) = aux2_4 from aux2_35.2),
          (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1), (show ((65536 * aux2_5) : ℝ) < (aux2_4 + (1048576 * 1))
          from aux2_36), (show (aux2_37 : ℝ) ≤ aux2_32 from @liftLe false (((↑p.m : ℝ) : ℝ)) aux2_31
          (((Params.bounds p).2).1) aux2_40), (show ((18446744073709551616 * 1) : ℝ) < aux2_4
          from @RealTerm.notLe aux2_4 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux2_4 (18446744073709551616 * 1)) aux2_5
          ((@Rules.L false 1) + (64 * (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux2_4 1 (aux2_6.1 aux2_25))
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux2_5 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux2_28),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2)]), (show ((87975 * 1) : ℝ) < (128 * aux2_5) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_3) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_17)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_11) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_9) from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux2_7)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show (aux2_7 : ℝ) = (@Rules.L false 2) from aux2_8)]), (show ((61479 * 1) : ℝ) < (6400 * aux2_14) from by linarith only [
          (show ((20493 * 1) : ℝ) < (12800 * aux2_0) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux2_2.1), (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1)]),
          (show (aux2_14 : ℝ) = (6 * aux2_0) from aux2_16)]), (show (aux2_9 : ℝ) = ((6 * aux2_7) + aux2_14) from aux2_15)]),
          (show (aux2_11 : ℝ) = aux2_9 from aux2_13)]), (show (aux2_11 : ℝ) ≤ aux2_17 from aux2_21)]),
          (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_24)]), (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux2_42 : ℝ) ≤ (aux2_3 + (@Rules.L false η)) from aux2_43),
          (show (aux2_45 : ℝ) ≤ (aux2_42 + aux2_37) from aux2_47), (show (aux2_34 : ℝ) < (aux2_45 + (2 *
          (@Rules.L false 2))) from @Rules.compareLt false false false 0 2 aux2_33 aux2_44 aux2_35.1
          (show (aux2_33 : ℝ) < (4 * aux2_44) from by linarith only [(show ((65536 * aux2_5) : ℝ) < (aux2_4 + (1048576 * 1))
          from aux2_36), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2), (show (aux2_33 : ℝ) < aux2_48 from aux2_49),
          (show (aux2_34 : ℝ) = aux2_4 from aux2_35.2), (show (aux2_48 : ℝ) = (aux2_50 + aux2_51) from aux2_52),
          (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1), (show (aux2_50 : ℝ) = (aux2_53 + (-aux2_54)) from aux2_62),
          (show (aux2_53 : ℝ) = aux2_63 from aux2_65), (show (aux2_63 : ℝ) = aux2_66 from aux2_81),
          (show (aux2_66 : ℝ) = (2 * aux2_44) from aux2_82), (show ((65536 * aux2_83) : ℝ) < (aux2_54 + (1048576 * 1))
          from ((@Rules.log_rules false aux2_54).2).1 aux2_85), (show ((18446744073709551616 * 1) : ℝ) < aux2_4
          from @RealTerm.notLe aux2_4 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux2_4 (18446744073709551616 * 1)) aux2_5
          ((@Rules.L false 1) + (64 * (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux2_4 1 (aux2_6.1 aux2_25))
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux2_5 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux2_28),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2)]), (show ((87975 * 1) : ℝ) < (128 * aux2_5) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_3) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_17)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_11) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_9) from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux2_7)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show (aux2_7 : ℝ) = (@Rules.L false 2) from aux2_8)]), (show ((61479 * 1) : ℝ) < (6400 * aux2_14) from by linarith only [
          (show ((20493 * 1) : ℝ) < (12800 * aux2_0) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux2_2.1), (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1)]),
          (show (aux2_14 : ℝ) = (6 * aux2_0) from aux2_16)]), (show (aux2_9 : ℝ) = ((6 * aux2_7) + aux2_14) from aux2_15)]),
          (show (aux2_11 : ℝ) = aux2_9 from aux2_13)]), (show (aux2_11 : ℝ) ≤ aux2_17 from aux2_21)]),
          (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_24)]), (show (aux2_5 : ℝ) = (50 * aux2_3) from aux2_6.2.1)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux2_42 : ℝ) ≤ (aux2_3 + (@Rules.L false η)) from aux2_43),
          (show (aux2_45 : ℝ) ≤ (aux2_42 + aux2_37) from aux2_47), (show ((2 * aux2_51) : ℝ) < aux2_33 from premise2),
          (show (aux2_34 : ℝ) ≤ (aux2_45 + (2 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux2_33 aux2_44
          aux2_35.1 (show (aux2_33 : ℝ) ≤ (4 * aux2_44) from by linarith only [(show (aux2_33 : ℝ) < aux2_48 from aux2_49),
          (show (aux2_48 : ℝ) = (aux2_50 + aux2_51) from aux2_52), (show (aux2_50 : ℝ) = (aux2_53 + (-aux2_54)) from aux2_62),
          (show (aux2_53 : ℝ) = aux2_63 from aux2_65), (show (aux2_63 : ℝ) = aux2_66 from aux2_81),
          (show (aux2_66 : ℝ) = (2 * aux2_44) from aux2_82), (show (((0 : ℝ)) : ℝ) ≤ aux2_54 from aux2_85),
          (show ((2 * aux2_51) : ℝ) < aux2_33 from premise2)])), (show (aux2_83 : ℝ) = ((@Rules.L false η) + aux2_37)
          from aux2_84.2.2.2.2.2.2.2.2.2.2.1 (aux2_84.1 (@RealTerm.notLe η ((0 : ℝ)) (@revLe
          (@RealTerm.le η ((0 : ℝ))) aux2_41 ((0 : ℝ)) (((((((@Rules.mul_rules false
          (((↑p.B : ℝ) : ℝ)) η).2).2).2).2).2).1 aux2_29.1) (show (((0 : ℝ)) : ℝ) < aux2_41 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux2_86 from (@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 200 (@Rules.powEven 100)).1),
          (show (((0 : ℝ)) : ℝ) ≤ η from hη), (show ((aux2_86 + η) : ℝ) < (2 * aux2_41)
          from @RealTerm.notLe (2 * aux2_41) (aux2_86 + η) (@revLe (@RealTerm.le (2 * aux2_41) (aux2_86 + η)) (2 * aux2_44)
          (aux2_51 + aux2_54) (@Project.posLe (((↑p.m : ℝ) : ℝ)) (2 * aux2_41) (aux2_86 + η) (2 * aux2_44) (aux2_51 + aux2_54)
          (@Monomial.Proof.scale (((↑p.m : ℝ) : ℝ)) 2 aux2_41 aux2_44 (@Monomial.Proof.join (((↑p.m : ℝ) *
          ((↑p.B : ℝ) * η) : ℝ)) aux2_44 aux2_87 (@Monomial.Proof.merge (((↑p.m : ℝ) : ℝ)) aux2_41 aux2_88 aux2_70 aux2_87 aux2_89
          aux2_75 (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux2_88 (η * 1) aux2_90 aux2_91))
          (@Monomial.Proof.merge aux2_41 (((↑p.m : ℝ) : ℝ)) aux2_70 aux2_88 aux2_87 aux2_75 aux2_89
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) (η * 1) aux2_88 aux2_90 aux2_92))))
          (@Monomial.Proof.add (((↑p.m : ℝ) : ℝ)) aux2_86 η aux2_51 aux2_54 (@Monomial.Proof.rfl' aux2_51)
          (@Monomial.Proof.join (((↑p.m : ℝ) * η : ℝ)) aux2_54 aux2_90 (@Monomial.Proof.merge (((↑p.m : ℝ) : ℝ)) η aux2_88
          (η * 1) aux2_90 aux2_89 aux2_59 aux2_91) (@Monomial.Proof.merge η (((↑p.m : ℝ) : ℝ))
          (η * 1) aux2_88 aux2_90 aux2_59 aux2_89 aux2_92))) aux2_40) (show ((aux2_51 + aux2_54) : ℝ) < (2 * aux2_44)
          from by linarith only [(show (aux2_33 : ℝ) < aux2_48 from aux2_49),
          (show (aux2_48 : ℝ) = (aux2_50 + aux2_51) from aux2_52), (show (aux2_50 : ℝ) = (aux2_53 + (-aux2_54)) from aux2_62),
          (show (aux2_53 : ℝ) = aux2_63 from aux2_65), (show (aux2_63 : ℝ) = aux2_66 from aux2_81),
          (show (aux2_66 : ℝ) = (2 * aux2_44) from aux2_82), (show ((2 * aux2_51) : ℝ) < aux2_33
          from premise2)])))]))) aux2_40))]))]))])))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Integer/Realization.lean -/
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth NumberField Real

namespace Realization

variable {C R : Type} [Fintype C] [CommRing R]

/- Core operation: split an integral signal of controlled log-width. -/
def CanSplit (p : Params) (hold : (S : State) → C → (S.E → R) → Prop) : Prop :=
  ∀ (S : State) (x : S.E → R) {h : ℝ}, 0 ≤ h → h ≤ Q p → (∀ i, WidthLE (x i) h) →
    Can S (1 / Q p) fun T f (xs : T.E → C → R) =>
      (∀ i c, WidthLE (xs i c) (h + overhead p)) ∧
      IsSplit (hold T) (x ∘ f) (Function.swap xs)

variable [DecidableEq C] {p : Params} {η : ℝ} {hold : (S : State) → C → (S.E → R) → Prop}

/- Run an expression. The log-width invariant: we are granted enough allowance for
the input and the entire charge; this sum bounds the log-width of the output. -/
theorem canRun (hsplit : CanSplit p hold) (hη : 0 ≤ η)
    (e : Expr C (Letter p.B))
    {h : ℝ} (hh : 0 ≤ h) (hbudget : h + charge p η e ≤ Q p)
    (S : State) (letters : Letter p.B → S.E → R) (x : S.E → C → R)
    (hl : ∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η))
    (hx : ∀ i c, WidthLE (x i c) h) :
    Can S (e.leaves * (1 / Q p)) fun T f (y : T.E → C → R) =>
      (∀ i c, WidthLE (y i c) (h + charge p η e)) ∧
      Run (hold T) (fun l => letters l ∘ f) e (Function.swap (x ∘ f)) (Function.swap y) := by
  induction e generalizing h S with
  | diag z keep =>
    refine Can.pure (fun i c => (if keep c then z else 0) • x i c) (by simp [Expr.leaves]) ?_
    intro T f
    refine ⟨fun i c => ?_, .diag ..⟩
    rw [Function.comp_apply, zsmul_eq_mul, add_comm]
    exact (WidthLE.intCast (charge_diag p η z keep c)).mul (hx _ _)
  | block dst src l =>
    -- Spend the letter cost, then score_approx the overhead to split.
    rw [charge_block, ← add_assoc] at hbudget ⊢
    have hp := hsplit S (letters l * fun i => x i src) (by positivity)
      (le_trans (le_add_of_nonneg_right (overhead_nonneg p)) hbudget)
      (fun i => by rw [add_comm]; exact (hl _ _).mul (hx _ _))
    rw [Expr.leaves, Nat.cast_one, one_mul]
    refine hp.map (fun _ v => Pi.single dst (v dst)) ?_
    rintro T f v ⟨hv, hs⟩
    refine ⟨fun i c => ?_, ?_⟩
    · simp only [Pi.single_apply]
      split
      · exact hv _ _
      · exact .zero
    · have heq :
          Function.swap (fun i => (Pi.single dst (v i dst) : C → R)) =
            Pi.single dst (Function.swap v dst) := by
        ext c i
        by_cases hc : c = dst <;> simp [hc, Function.swap]
      rw [heq]
      exact .block hs
  | add a b ia ib =>
    -- Evaluate the two branches, each fitting by charge_add.
    have hab := charge_add p hη h a b
    have ha := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans hab)
    have hb := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans hab)
    rw [Expr.leaves, Nat.cast_add, add_mul]
    have hp := (ia hh (ha.trans hbudget) S letters x hl hx).prod
      (ib hh (hb.trans hbudget) S letters x hl hx)
    refine hp.map (fun _ z => z.1 + z.2) ?_
    rintro T f z ⟨⟨hu, hurun⟩, ⟨hv, hvrun⟩⟩
    exact ⟨fun i c => (hu i c).add_of_le (hv i c) hab, hurun.add hvrun⟩
  | mul a b ia ib =>
    -- Run b, then run a on its already-computed vector output.
    rw [charge_mul, add_comm (charge p η a), ← add_assoc] at hbudget ⊢
    have hb := (le_add_of_nonneg_right (charge_nonneg p hη a)).trans hbudget
    rw [Expr.leaves, Nat.cast_add, add_mul, add_comm (_ * (1 / Q p))]
    refine (ib hh hb S letters x hl hx).bind _ le_rfl ?_
    intro T f y hy
    refine (ia (add_nonneg hh (charge_nonneg p hη b)) hbudget T (fun l => letters l ∘ f) y
      (fun _ _ => hl _ _) (hy T (.id T)).1).weaken ?_
    rintro U g z ⟨hz, hzrun⟩
    exact ⟨hz, hzrun.mul (hy U g).2⟩

end Realization

open Realization
open Fan (Bin)

/- Realize a correction formula on the integral letters.

* A wall cell is picked for each bin of the fan, tall off its open sector.
* At birth error at most `p.tol`, we can obtain an integral `r` and a full trace,
  with split outputs held in the corresponding walls.
* Here `η` accounts for the log-width of `γ` in a low letter `γ b + A`.
  At most `d - m` such charges accumulate, fewer than the full scaled degree `d`. -/
theorem realization (hsplit : Fan.SplittingThm) (K : Type) [Field K] [NumberField K] :
    ∃ B₀ : ℕ, ∀ p : Params, B₀ ≤ p.B →
      ∀ {n} (fan : Fan n)
      (_ : (Fintype.card (Bin n) : ℝ) ≤ exp ((p.B : ℝ) ^ 4))
      {t : Bin n → ℝ} {e} (_ : IsCorrection p t e)
      (ends : Finset (Bin n)) {η : ℝ} (_ : 0 ≤ η) (_ : η ≤ (p.B : ℝ) ^ 402)
      (S : State) (letters : Letter p.B → S.E → 𝓞 K) (y : S.E → 𝓞 K),
      (∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η)) →
      (∀ i, WidthLE (y i) p.B) →
      ∃ wall : Bin n → Cell, (∀ c P, P ∉ fan.inside c → p.Z * ‖P‖ ≤ (wall c).support P) ∧
      Can S p.tol fun T f (r : T.E → 𝓞 K) =>
        (∀ i, WidthLE (r i) (((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200)) ∧
        Trace (fun c => T.center.HoldsOn (wall c)) (fun l => letters l ∘ f) (y ∘ f) e ends r := by
  obtain ⟨C, hC⟩ := hsplit K
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge C
  refine ⟨B₀, ?_⟩
  intro p hp n fan hcard t e he ends η hη hη' S letters y hl hy
  -- Fix walls and specialize the fan lemma to split from the origin.
  have hCQ := (hB₀.trans (Nat.cast_le.mpr hp)).trans (base_le_Q p)
  have hn : n ≤ Fintype.card (Bin n) := by simp
  obtain ⟨wall, hwall, hw⟩ := (hC _ hCQ).split fan
    ((Nat.cast_le.mpr hn).trans (hcard.trans (cells_le_Q p)))
  refine ⟨wall, fun c P h => ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (walls_le_Q p) (norm_nonneg _)) (hwall c P h)
  have canSplit : CanSplit (R := 𝓞 K) p (fun T c => T.center.HoldsOn (wall c)) := by
    intro T z h hlo hhi hz
    have hcan := hw T ⊥ z hlo hhi hz (by
      rintro _ rfl
      exact T.view.holds_zero _)
    simp only [bot_sup_eq] at hcan
    refine hcan.weaken ?_
    rintro U g v ⟨hs, hv, hvw⟩
    exact ⟨hvw, ⟨by funext i; rw [Finset.sum_apply]; exact hs i, hv⟩⟩
  -- Split anchor, run, sum end cells.
  refine (canSplit S y (Nat.cast_nonneg _) (base_le_Q p) hy).bind _ (birth p he.leaves) ?_
  intro T f x hx
  have hwidth := width_with_charge p hη he
  have hbudget := le_trans (le_add_of_nonneg_right (by positivity))
    (hwidth.trans (width_le_Q p hη hη'))
  have hrun := canRun canSplit hη e
    (add_nonneg (Nat.cast_nonneg _) (overhead_nonneg p)) hbudget T (fun l => letters l ∘ f) x
    (fun _ _ => hl _ _) (hx T (.id T)).1
  refine hrun.map (fun _ z => ∑ c ∈ ends, z c) ?_
  rintro U g z ⟨hz, hzrun⟩
  refine ⟨fun i => ?_, _, _, (hx U g).2, hzrun, by funext i; rw [Finset.sum_apply]⟩
  have hends : ends.card ≤ exp ((p.B : ℝ) ^ 4) :=
    (Nat.cast_le.mpr (Finset.card_le_univ ends)).trans hcard
  exact (WidthLE.sum_of_card (fun c _ => hz i c) hends).mono hwidth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/JobTheorem.lean -/
section

/- # Putting together a clock job

* Fan and timings by geometry.
* Correction formula by the ordered factorization, interpolation and efficiency arguments.
* Compute integrally. For this step we assume splitting is available.
* On the computation trace, derive both tag and peel guarantees. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/- The job theorem, assuming the fan split theorem. -/
theorem jobThm (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, card, span, ⟨_, peel⟩, speed⟩ := j.toPitch.exists_geometry
  obtain ⟨e, he⟩ := formulaThm p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Chunks.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

/- The start of chunk `i`. Here `u` is the slack base `b` from the scale data (not
`p.b`, which is the upper speed bound). We use `p.B` chunks. -/
def chunkStart (u : ℝ) (i : Fin p.B) : ℝ := 16 ^ i.val / u

/- The left endpoint of the low band for chunk `i`. The right endpoint
is `p.q` times this. -/
def freq (u : ℝ) (i : Fin p.B) : ℝ := chunkStart p u i * p.a / 8

private theorem exists_chunk {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, chunkStart p u i ≤ l ∧ l < 16 * chunkStart p u i := by
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((div_le_iff₀ hu).mp hl)
    (by norm_num : (1 : ℝ) < 16)
  have bound : i < p.B := by
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L false (((↑p.m : ℝ) : ℝ));
        let aux1_1 : ℝ := (Real.exp (↑p.B : ℝ) : ℝ);
        let aux1_2 : ℝ := @Rules.L false aux1_1;
        let aux1_3 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_4 := @Asym.natLe 1000000 p.q p.q_lower;
        let aux1_5 := @Asym.natLe p.q p.B p.B_lower;
        let aux1_6 := @Asym.natNLt i p.B premise1;
        let aux1_7 : ℝ := ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false 16 : ℝ);
        let aux1_8 : ℝ := @Rules.L false (16 ^ i);
        let aux1_9 := (@Rules.pow_rules false 16 i).2;
        let aux1_10 := @Rules.Scale.linear aux1_3 1 false 1000000 0 (@Rules.Scale.nat 1000000);
        let aux1_11 : ℝ := @Rules.L false (l * u);
        let aux1_12 := @Rules.Scale.nat 16;
        let aux1_13 := aux1_9.1 (show (((0 : ℝ)) : ℝ) < 16 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (16 : ℝ) = (16 * 1) from @Rules.Scale.linear 16 1 false 16 0 aux1_12)]);
        let aux1_14 := ((((((@Rules.mul_rules false l u).2).2).2).2).2).2;
        let aux1_15 := @chainSW ((0 : ℝ)) (16 ^ i) (l * u) aux1_13 hi;
        let aux1_16 := @Monomial.Proof.single (((↑i : ℝ) : ℝ));
        let aux1_17 : ℝ := @Rules.Scale.K false 16 1;
        let aux1_18 : ℝ := @Rules.Scale.K false 2 1;
        show False from by linarith only [(show (aux1_0 : ℝ) ≤ aux1_2 from @liftLe false (((↑p.m : ℝ) : ℝ)) aux1_1 p.m_upper
            (@chainSW ((0 : ℝ)) u (((↑p.m : ℝ) : ℝ)) hu hu')), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_3 : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from aux1_4), (show ((((↑p.q : ℝ) : ℝ)) : ℝ) ≤ (((↑p.B : ℝ) : ℝ))
            from aux1_5), (show ((((↑p.B : ℝ) : ℝ)) : ℝ) ≤ (((↑i : ℝ) : ℝ)) from aux1_6),
            (show (aux1_8 : ℝ) = aux1_7 from aux1_9.2.1), (show (aux1_3 : ℝ) = (1000000 * 1) from aux1_10),
            (show (aux1_2 : ℝ) = (((↑p.B : ℝ) : ℝ)) from (@Rules.exp_false (((↑p.B : ℝ) : ℝ))).2),
            (show ((@Rules.L false u) : ℝ) ≤ aux1_0 from @liftLe false u (((↑p.m : ℝ) : ℝ)) hu' hu),
            (show (aux1_8 : ℝ) ≤ aux1_11 from @liftLe false (16 ^ i) (l * u) hi aux1_13),
            (show (aux1_11 : ℝ) = ((@Rules.L false l) + (@Rules.L false u)) from aux1_14.2.2.2.2.1 aux1_15),
            (show ((@Rules.L false l) : ℝ) ≤ (@Rules.L false u) from @liftLe false l u hl' (@RealTerm.notLe l ((0 : ℝ)) (@revLe
            (@RealTerm.le l ((0 : ℝ))) (l * u) ((0 : ℝ)) (@skipGuard (@RealTerm.le l ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) u)
            (@RealTerm.le (l * u) ((0 : ℝ))) aux1_14.1 (@RealTerm.weaken ((0 : ℝ)) u hu)) aux1_15))),
            (show ((69 * (((↑i : ℝ) : ℝ))) : ℝ) < (25 * aux1_7) from @Project.posLt (((↑i : ℝ) : ℝ)) (69 * 1) (25 *
            (@Rules.L false 16)) (69 * (((↑i : ℝ) : ℝ))) (25 * aux1_7) (@Monomial.Proof.scale (((↑i : ℝ) : ℝ)) 69 1
            (((↑i : ℝ) : ℝ)) (@Monomial.Proof.join (((↑i : ℝ) * 1 : ℝ)) (((↑i : ℝ) : ℝ)) (((↑i : ℝ) * 1 : ℝ))
            (@Monomial.Proof.merge (((↑i : ℝ) : ℝ)) 1 (((↑i : ℝ) * 1 : ℝ)) 1 (((↑i : ℝ) * 1 : ℝ)) aux1_16
            (@Monomial.Proof.rfl' 1) (@Monomial.Proof.right (((↑i : ℝ) * 1 : ℝ)))) aux1_16))
            (@Monomial.Proof.scale (((↑i : ℝ) : ℝ)) 25 (@Rules.L false 16) aux1_7 (@Monomial.Proof.rfl' aux1_7))
            (@chainSW ((0 : ℝ)) (((↑p.B : ℝ) : ℝ)) (((↑i : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ))
            (@chainSW ((0 : ℝ)) aux1_3 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_3 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_3 : ℝ) = (1000000 * 1)
            from aux1_10)]) aux1_4) aux1_5) aux1_6) (show ((69 * 1) : ℝ) < (25 * (@Rules.L false 16)) from by linarith only [
            (show ((69 * 1) : ℝ) < (25 * aux1_17) from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux1_18)
            from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from @Rules.log_two_false.1),
            (show (aux1_18 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false)]),
            (show (aux1_17 : ℝ) = (4 * aux1_18) from @Rules.Scale.Kpower false 16 4 2 rfl)]),
            (show ((@Rules.L false 16) : ℝ) = aux1_17 from @Rules.Scale.liftUnit false 16 false 16 1 aux1_12)]))]))
  refine ⟨⟨i, bound⟩, (div_le_iff₀ hu).mpr hi, ?_⟩
  unfold chunkStart
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hu).mpr (by simpa only [pow_succ'] using hi')

set_option maxRecDepth 10000 in
theorem freq_pos {u : ℝ} (hu : 0 < u) (i : Fin p.B) : 0 < freq p u i := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_1 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_2 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_3 := @chainSW ((0 : ℝ)) aux1_2 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_2 : ℝ) = (1000000 * 1)
          from @Rules.Scale.linear aux1_2 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
          (@Asym.natLe 1000000 p.q ((Params.lower p).1));
      let aux1_4 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_3 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
      let aux1_5 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_6 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_7 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_8 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_9 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_10 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
      let aux1_11 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_12 : ℝ := (16 ^ (↑i : ℕ) * u⁻¹ * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_13 : ℝ := (16 ^ (↑i : ℕ) * u⁻¹ : ℝ);
      let aux1_14 : ℝ := (16 ^ (↑i : ℕ) : ℝ);
      let aux1_15 : ℝ := (16 ^ (↑i : ℕ) / u * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ);
      let aux1_16 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_17 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ * (16 ^ (↑i : ℕ) * (u⁻¹ * 1)) : ℝ);
      let aux1_18 : ℝ := (16 ^ (↑i : ℕ) * (u⁻¹ * 1) : ℝ);
      let aux1_19 := @Monomial.Proof.merge aux1_13 aux1_16 aux1_18 ((1 * (10 * (↑p.q : ℝ) * (Nat.cast
          (4 * p.m * p.B) : ℝ))⁻¹ * 1 : ℝ)) aux1_17 (@Monomial.Proof.merge aux1_14 u⁻¹ ((16 ^ (↑i : ℕ) * 1 : ℝ)) (u⁻¹ * 1) aux1_18
          (@Monomial.Proof.single aux1_14) (@Monomial.Proof.single u⁻¹) (@Monomial.Proof.takeL aux1_14 1 (u⁻¹ * 1) (u⁻¹ * 1)
          (@Monomial.Proof.left (u⁻¹ * 1)))) (@Monomial.Proof.single aux1_16) (@Monomial.Proof.takeR aux1_16 aux1_18 1 aux1_18
          (@Monomial.Proof.right aux1_18));
      let aux1_20 : ℝ := (16 ^ (↑i : ℕ) / u * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) * 8⁻¹ : ℝ);
      let aux1_21 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_22 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_23 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux1_24 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux1_25 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux1_26 := @Monomial.Proof.single aux1_21;
      show False from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_0 from
          (@Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_1).1 aux1_4 (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from @chainSW ((0 : ℝ)) aux1_5 (((↑p.m : ℝ) : ℝ))
          (@chainSW ((0 : ℝ)) aux1_6 aux1_5 (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_4)
          (@RealTerm.eqGe aux1_5 aux1_6 (@Rules.nat_pow p.B 500))) (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))),
          (show (aux1_1 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_1 (((↑p.m : ℝ) : ℝ)) false 4 0
          (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)))])),
          (show (aux1_7 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_7 aux1_8 ((0 : ℝ)) (@RealTerm.eqGe aux1_8 aux1_7
          (@Rules.nat_mul (4 * p.m) p.B)) (@RealTerm.notLt ((0 : ℝ)) aux1_8 (@revLt
          (@RealTerm.lt ((0 : ℝ)) aux1_8) ((0 : ℝ)) aux1_9 ((@Rules.mul_rules true aux1_10 aux1_8).1
          (show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_3),
          (show (aux1_10 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_10 (((↑p.q : ℝ) : ℝ)) false 10 0
          (@Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10)))])) (@RealTerm.notLt ((0 : ℝ)) aux1_9
          (@revLt (@RealTerm.lt ((0 : ℝ)) aux1_9) ((0 : ℝ)) aux1_11 (((@Rules.inv_rules true aux1_9).2).1)
          (@RealTerm.notLt ((0 : ℝ)) aux1_11 (@revLt (@RealTerm.lt ((0 : ℝ)) aux1_11) ((0 : ℝ)) aux1_12
          ((@Rules.mul_rules true aux1_13 aux1_11).1 ((@Rules.mul_rules true aux1_14 u⁻¹).1 (((@Rules.pow_rules true 16
          ((↑i : ℕ))).2).1 (show (((0 : ℝ)) : ℝ) < 16 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (16 : ℝ) = (16 * 1) from @Rules.Scale.linear 16 1 false 16 0
          (@Rules.Scale.nat 16))])) (((@Rules.inv_rules true u).2).1 hu))) (@chainWW aux1_12 aux1_15 ((0 : ℝ))
          (@RealTerm.eqGe aux1_15 aux1_12 (@Monomial.Proof.dist aux1_13 aux1_16 aux1_11 aux1_15 aux1_12
          (@Monomial.Proof.join ((16 ^ (↑i : ℕ) * u⁻¹ * (1 * (10 * (↑p.q : ℝ) * (Nat.cast
          (4 * p.m * p.B) : ℝ))⁻¹) : ℝ)) aux1_15 aux1_17 aux1_19 aux1_19) (@Monomial.Proof.rfl' aux1_12)
          (@Rules.Scale.linear aux1_16 aux1_11 false 1 0 (@Rules.Scale.left 1 aux1_11 false 1 1 @Rules.Scale.one))))
          (show (aux1_15 : ℝ) ≤ ((0 : ℝ)) from by linarith only [(show (aux1_20 : ℝ) ≤ ((0 : ℝ))
          from @Asym.realNLt 0 ((16 ^ (↑i : ℕ) / u * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) / 8 : ℝ)) premise1),
          (show ((8 * aux1_20) : ℝ) = aux1_15 from @Rules.Scale.linear aux1_20 aux1_15 false 1 7
          (@Rules.Scale.right aux1_15 8⁻¹ false 1 8 (@Rules.Scale.inv 8 false 8 1 (@Rules.Scale.nat 8))))]))))))))),
          (show (aux1_7 : ℝ) = aux1_0 from @Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_21 aux1_1 aux1_7 aux1_0
          (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_7 aux1_22
          (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_21 aux1_23 aux1_24 aux1_22 aux1_25 aux1_26
          (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_24 aux1_24 (@Monomial.Proof.left aux1_24)))
          (@Monomial.Proof.merge aux1_21 (((↑p.B : ℝ) : ℝ)) aux1_24 aux1_23 aux1_22 aux1_26 aux1_25
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_24 1 aux1_24 (@Monomial.Proof.right aux1_24))))
          (@Monomial.Proof.rfl' aux1_0) (@Rules.nat_mul 4 p.m))]))

/- (a:band), including enough horizontal speed to reach past the gap. -/
set_option maxRecDepth 10000 in
theorem exists_good_freq {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      freq p u i < l * s ∧ l * s < p.q * freq p u i ∧ 1 < p.V * s := by
  obtain ⟨i, hi, hi'⟩ := exists_chunk p hu hu' hl hl'
  refine ⟨i, fun s hs hs' => ?_⟩
  exact (⟨Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (chunkStart p u i);
      let aux1_1 : ℝ := 16 * chunkStart p u i;
      let aux1_2 := @Rules.Scale.linear aux1_1 (chunkStart p u i) false 16 0 (@Rules.Scale.left 16 (chunkStart p u i) false 16 1
          (@Rules.Scale.nat 16));
      let aux1_3 := show (((0 : ℝ)) : ℝ) < (chunkStart p u i) from by linarith only [(show ((chunkStart p u i) : ℝ) ≤ l from hi),
          (show (l : ℝ) < aux1_1 from hi'), (show (aux1_1 : ℝ) = (16 * (chunkStart p u i)) from aux1_2)];
      let aux1_4 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_5 : ℝ := @Rules.Scale.K true 4 1;
      let aux1_6 : ℝ := @Rules.Scale.K true 1 4;
      let aux1_7 : ℝ := @Rules.Scale.K true 8 1;
      let aux1_8 : ℝ := @Rules.Scale.K true 1 8;
      let aux1_9 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_10 : ℝ := @Rules.L true aux1_9;
      let aux1_11 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) * 4⁻¹ : ℝ);
      let aux1_12 : ℝ := @Rules.L true aux1_11;
      let aux1_13 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ);
      let aux1_14 := @Rules.Scale.right aux1_13 4⁻¹ false 1 4 (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4));
      let aux1_15 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_16 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
      let aux1_17 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_18 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_19 := @chainSW ((0 : ℝ)) aux1_18 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_18 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_18 : ℝ) = (1000000 * 1)
          from @Rules.Scale.linear aux1_18 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
          (@Asym.natLe 1000000 p.q ((Params.lower p).1));
      let aux1_20 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_21 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_22 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_23 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_24 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_25 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_19 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
      let aux1_26 := @chainSW ((0 : ℝ)) aux1_15 aux1_9 (((@Rules.inv_rules true ((10 * (↑p.q : ℝ) * (Nat.cast
          (4 * p.m * p.B) : ℝ) : ℝ))).2).1 ((@Rules.mul_rules true aux1_16 aux1_17).1
          (show (((0 : ℝ)) : ℝ) < aux1_16 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_19),
          (show (aux1_16 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_16 (((↑p.q : ℝ) : ℝ)) false 10 0
          (@Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10)))])
          (@chainSW ((0 : ℝ)) aux1_20 aux1_17 ((@Rules.mul_rules true aux1_21 (((↑p.B : ℝ) : ℝ))).1
          (@chainSW ((0 : ℝ)) aux1_22 aux1_21 (show (((0 : ℝ)) : ℝ) < aux1_22 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from @chainSW ((0 : ℝ)) aux1_23 (((↑p.m : ℝ) : ℝ))
          (@chainSW ((0 : ℝ)) aux1_24 aux1_23 (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_25)
          (@RealTerm.eqGe aux1_23 aux1_24 (@Rules.nat_pow p.B 500))) (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))),
          (show (aux1_22 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_22 (((↑p.m : ℝ) : ℝ)) false 4 0
          (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)))])
          (@RealTerm.eqGe aux1_21 aux1_22 (@Rules.nat_mul 4 p.m))) aux1_25) (@RealTerm.eqGe aux1_17 aux1_20
          (@Rules.nat_mul (4 * p.m) p.B))))) (@RealTerm.eqGe aux1_9 aux1_15 (@Rules.Scale.linear aux1_9 aux1_15 false 1 0
          (@Rules.Scale.left 1 aux1_15 false 1 1 @Rules.Scale.one)));
      let aux1_27 := show (((0 : ℝ)) : ℝ) < aux1_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_9 from aux1_26),
          (show ((4 * aux1_11) : ℝ) = aux1_9 from @Rules.Scale.linear aux1_11 aux1_13 false 1 3 aux1_14)];
      let aux1_28 : ℝ := @Rules.L true (l * s);
      let aux1_29 : ℝ := (chunkStart p u i * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) * 8⁻¹ : ℝ);
      let aux1_30 : ℝ := @Rules.L true aux1_29;
      let aux1_31 := @Rules.mul_rules true l s;
      let aux1_32 := aux1_31.1 (show (((0 : ℝ)) : ℝ) < l from by linarith only [(show ((chunkStart p u i) : ℝ) ≤ l from hi),
          (show (l : ℝ) < aux1_1 from hi'), (show (aux1_1 : ℝ) = (16 * (chunkStart p u i)) from aux1_2)])
          (@chainSW ((0 : ℝ)) aux1_11 s aux1_27 hs);
      let aux1_33 : ℝ := (chunkStart p u i * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ);
      let aux1_34 : ℝ := @Rules.L true aux1_33;
      let aux1_35 := @Rules.mul_rules true (chunkStart p u i) aux1_13;
      let aux1_36 := aux1_35.1 aux1_3 aux1_26;
      show False from by linarith only [(show (aux1_0 : ℝ) ≤ (@Rules.L true l) from @liftLe true (chunkStart p u i) l hi aux1_3),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
          (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_4 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_5 : ℝ) = (2 * aux1_4) from @Rules.Scale.Kpower true 4 2 2 rfl),
          (show (aux1_6 : ℝ) = (-aux1_5) from @Rules.Scale.Kinv true 4), (show (aux1_7 : ℝ) = (3 * aux1_4)
          from @Rules.Scale.Kpower true 8 3 2 rfl), (show (aux1_8 : ℝ) = (-aux1_7) from @Rules.Scale.Kinv true 8),
          (show (aux1_12 : ℝ) = (aux1_10 + aux1_6) from (@Rules.Scale.lift true aux1_11 aux1_13 false 1 4 aux1_14 rfl).1 aux1_26),
          (show (aux1_12 : ℝ) ≤ (@Rules.L true s) from @liftLe true aux1_11 s hs aux1_27),
          (show (aux1_28 : ℝ) ≤ aux1_30 from @liftLe true (l * s) aux1_29 (@Asym.realNLt ((chunkStart p u i * (1 / (10 *
          (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) / 8 : ℝ)) (l * s) premise1) aux1_32),
          (show (aux1_28 : ℝ) = ((@Rules.L true l) + (@Rules.L true s)) from aux1_31.2.2.2.2.2.2.2.2.2.2.1 aux1_32),
          (show (aux1_34 : ℝ) = (aux1_0 + aux1_10) from aux1_35.2.2.2.2.2.2.2.2.2.2.1 aux1_36),
          (show (aux1_30 : ℝ) = (aux1_34 + aux1_8) from (@Rules.Scale.lift true aux1_29 aux1_33 false 1 8
          (@Rules.Scale.right aux1_33 8⁻¹ false 1 8 (@Rules.Scale.inv 8 false 8 1
          (@Rules.Scale.nat 8))) rfl).1 aux1_36)]), ⟨Classical.byContradiction
          (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
      let aux1_1 : ℝ := (chunkStart p u i * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) * 8⁻¹ : ℝ);
      let aux1_2 : ℝ := @Rules.L true aux1_1;
      let aux1_3 : ℝ := ((↑p.q : ℝ) * (chunkStart p u i * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) / 8) : ℝ);
      let aux1_4 : ℝ := @Rules.L true aux1_3;
      let aux1_5 := @Rules.mul_rules true (((↑p.q : ℝ) : ℝ)) ((chunkStart p u i * (1 / (10 * (↑p.q : ℝ) * (Nat.cast
          (4 * p.m * p.B) : ℝ))) / 8 : ℝ));
      let aux1_6 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_7 := @Rules.Scale.nat 1000000;
      let aux1_8 := show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_6 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_6 1 false 1000000 0 aux1_7)];
      let aux1_9 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux1_10 := @chainSW ((0 : ℝ)) aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_8 aux1_9;
      let aux1_11 : ℝ := (chunkStart p u i * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ);
      let aux1_12 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ);
      let aux1_13 := @Rules.mul_rules true (chunkStart p u i) aux1_12;
      let aux1_14 : ℝ := 16 * chunkStart p u i;
      let aux1_15 := @Rules.Scale.left 16 (chunkStart p u i) false 16 1 (@Rules.Scale.nat 16);
      let aux1_16 := @Rules.Scale.linear aux1_14 (chunkStart p u i) false 16 0 aux1_15;
      let aux1_17 := show (((0 : ℝ)) : ℝ) < (chunkStart p u i) from by linarith only [(show ((chunkStart p u i) : ℝ) ≤ l from hi),
          (show (l : ℝ) < aux1_14 from hi'), (show (aux1_14 : ℝ) = (16 * (chunkStart p u i)) from aux1_16)];
      let aux1_18 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_19 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_20 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_21 := @Rules.inv_rules true aux1_20;
      let aux1_22 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
      let aux1_23 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_24 := @Rules.mul_rules true aux1_22 aux1_23;
      let aux1_25 := @Rules.Scale.nat 10;
      let aux1_26 := @Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_25;
      let aux1_27 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_28 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_29 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_30 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_31 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_32 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_10 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
      let aux1_33 := show (((0 : ℝ)) : ℝ) < aux1_29 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
          from @chainSW ((0 : ℝ)) aux1_30 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_31 aux1_30 (((@Rules.npowLit true
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_32) (@RealTerm.eqGe aux1_30 aux1_31 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))), (show (aux1_29 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ)))
          from @Rules.Scale.linear aux1_29 (((↑p.m : ℝ) : ℝ)) false 4 0 (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ))
          (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)))];
      let aux1_34 := @Rules.nat_mul 4 p.m;
      let aux1_35 := @Rules.nat_mul (4 * p.m) p.B;
      let aux1_36 := aux1_24.1 (show (((0 : ℝ)) : ℝ) < aux1_22 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_10), (show (aux1_22 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
          from @Rules.Scale.linear aux1_22 (((↑p.q : ℝ) : ℝ)) false 10 0 aux1_26)])
          (@chainSW ((0 : ℝ)) aux1_27 aux1_23 ((@Rules.mul_rules true aux1_28 (((↑p.B : ℝ) : ℝ))).1
          (@chainSW ((0 : ℝ)) aux1_29 aux1_28 aux1_33 (@RealTerm.eqGe aux1_28 aux1_29 aux1_34)) aux1_32)
          (@RealTerm.eqGe aux1_23 aux1_27 aux1_35));
      let aux1_37 := @Rules.Scale.linear aux1_19 aux1_18 false 1 0 (@Rules.Scale.left 1 aux1_18 false 1 1 @Rules.Scale.one);
      let aux1_38 := @chainSW ((0 : ℝ)) aux1_18 aux1_19 (aux1_21.2.1 aux1_36) (@RealTerm.eqGe aux1_19 aux1_18 aux1_37);
      let aux1_39 := aux1_13.1 aux1_17 aux1_38;
      let aux1_40 := @Rules.Scale.right aux1_11 8⁻¹ false 1 8 (@Rules.Scale.inv 8 false 8 1 (@Rules.Scale.nat 8));
      let aux1_41 := aux1_5.1 aux1_10 (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux1_11 from aux1_39), (show ((8 * aux1_1) : ℝ) = aux1_11
          from @Rules.Scale.linear aux1_1 aux1_11 false 1 7 aux1_40)]);
      let aux1_42 : ℝ := @Rules.L true aux1_18;
      let aux1_43 : ℝ := @Rules.L true aux1_19;
      let aux1_44 : ℝ := @Rules.L true aux1_20;
      let aux1_45 : ℝ := (((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_46 : ℝ := @Rules.L true aux1_45;
      let aux1_47 : ℝ := ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_48 : ℝ := @Rules.L true aux1_47;
      let aux1_49 := @Rules.inv_rules true aux1_47;
      let aux1_50 : ℝ := @Rules.Scale.K true 8 1;
      let aux1_51 : ℝ := @Rules.Scale.K true 1 8;
      let aux1_52 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_53 : ℝ := @Rules.L true aux1_23;
      let aux1_54 : ℝ := @Rules.L true aux1_27;
      let aux1_55 : ℝ := @Rules.Scale.K true 10 1;
      let aux1_56 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_57 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
      let aux1_58 : ℝ := @Rules.L true aux1_57;
      let aux1_59 := @Monomial.Proof.dist (((↑p.q : ℝ) : ℝ)) aux1_23 aux1_27 aux1_47 aux1_57 (@Monomial.Proof.rfl' aux1_47)
          (@Monomial.Proof.rfl' aux1_57) aux1_35;
      let aux1_60 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_61 : ℝ := @Rules.L true aux1_60;
      let aux1_62 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_63 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux1_64 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux1_65 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux1_66 := @Monomial.Proof.single aux1_28;
      let aux1_67 := @Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_64 aux1_64 (@Monomial.Proof.left aux1_64);
      let aux1_68 := @Monomial.Proof.merge aux1_28 (((↑p.B : ℝ) : ℝ)) aux1_64 aux1_63 aux1_62 aux1_66 aux1_65
          (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_64 1 aux1_64 (@Monomial.Proof.right aux1_64));
      let aux1_69 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_70 : ℝ := @Rules.L true aux1_69;
      let aux1_71 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_72 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
      let aux1_73 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * 1) : ℝ);
      let aux1_74 : ℝ := ((↑p.q : ℝ) * 1 : ℝ);
      let aux1_75 := @Monomial.Proof.single (((↑p.q : ℝ) : ℝ));
      let aux1_76 := @Monomial.Proof.dist aux1_71 aux1_28 aux1_29 aux1_57 aux1_69
          (@Monomial.Proof.join (((↑p.q : ℝ) * (↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_57 aux1_72
          (@Monomial.Proof.merge aux1_71 aux1_28 aux1_73 aux1_64 aux1_72 (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ))
          (((↑p.B : ℝ) : ℝ)) aux1_74 aux1_63 aux1_73 aux1_75 aux1_65 (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_63 aux1_63
          (@Monomial.Proof.left aux1_63))) aux1_66 (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) aux1_63 aux1_64 aux1_62 aux1_67))
          (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_27 aux1_74 aux1_62 aux1_72 aux1_75 aux1_68
          (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_62 aux1_62 (@Monomial.Proof.left aux1_62))))
          (@Monomial.Proof.rfl' aux1_69) aux1_34;
      let aux1_77 : ℝ := @Rules.Scale.K true 1000000 1;
      let aux1_78 : ℝ := @Rules.L true aux1_6;
      let aux1_79 : ℝ := @Rules.Scale.K true 15625 1;
      let aux1_80 : ℝ := @Rules.Scale.K true 16 1;
      let aux1_81 : ℝ := @Rules.L true aux1_22;
      let aux1_82 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
      let aux1_83 : ℝ := @Rules.L true aux1_71;
      let aux1_84 := @Rules.mul_rules true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ));
      let aux1_85 := aux1_84.1 aux1_10 aux1_32;
      let aux1_86 : ℝ := @Rules.L true aux1_29;
      let aux1_87 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_29;
      let aux1_88 := @Rules.mul_rules true aux1_71 aux1_29;
      let aux1_89 := aux1_88.1 aux1_85 aux1_33;
      let aux1_90 : ℝ := (10 * ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_91 : ℝ := @Rules.L true aux1_90;
      let aux1_92 := @Rules.Scale.left 10 aux1_45 false 10 1 aux1_25;
      let aux1_93 := aux1_49.2.1 (@chainSW ((0 : ℝ)) aux1_57 aux1_47 (@chainSW ((0 : ℝ)) aux1_69 aux1_57 aux1_89
          (@RealTerm.eqGe aux1_57 aux1_69 aux1_76)) (@RealTerm.eqGe aux1_47 aux1_57 aux1_59));
      let aux1_94 : ℝ := (8 * (10 / ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ);
      let aux1_95 : ℝ := @Rules.L true aux1_94;
      let aux1_96 : ℝ := (10 / ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ);
      let aux1_97 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) * 4⁻¹ : ℝ);
      let aux1_98 := @chainSW ((0 : ℝ)) aux1_97 s (show (((0 : ℝ)) : ℝ) < aux1_97 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux1_19 from aux1_38), (show ((4 * aux1_97) : ℝ) = aux1_19
          from @Rules.Scale.linear aux1_97 aux1_12 false 1 3 (@Rules.Scale.right aux1_12 4⁻¹ false 1 4
          (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4))))]) hs;
      let aux1_99 : ℝ := @Rules.L true aux1_14;
      let aux1_100 := show (((0 : ℝ)) : ℝ) < l from by linarith only [(show ((chunkStart p u i) : ℝ) ≤ l from hi),
          (show (l : ℝ) < aux1_14 from hi'), (show (aux1_14 : ℝ) = (16 * (chunkStart p u i)) from aux1_16)];
      let aux1_101 : ℝ := @Rules.L true (chunkStart p u i);
      let aux1_102 : ℝ := @Rules.L true (l * s);
      let aux1_103 := @Rules.mul_rules true l s;
      let aux1_104 : ℝ := @Rules.L true aux1_11;
      show False from by
          have normalize0 := (show (aux1_55 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_52) + aux1_56)
              from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux1_4 : ℝ) = (aux1_0 + aux1_2) from aux1_5.2.2.2.2.2.2.2.2.2.2.1 aux1_41),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
              (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_43 : ℝ) = aux1_42
              from @Rules.compareEq true aux1_19 aux1_18 aux1_37), (show (aux1_42 : ℝ) = (-aux1_44) from aux1_21.1),
              (show (aux1_46 : ℝ) = (-aux1_48) from aux1_49.1), (show (aux1_51 : ℝ) = (-aux1_50) from @Rules.Scale.Kinv true 8),
              (show (aux1_50 : ℝ) = (3 * aux1_52) from @Rules.Scale.Kpower true 8 3 2 rfl),
              (show (aux1_53 : ℝ) = aux1_54 from @Rules.compareEq true aux1_23 aux1_27 aux1_35),
              (show (aux1_52 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true), normalize0,
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_56) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show (aux1_48 : ℝ) = aux1_58 from @Rules.compareEq true aux1_47 aux1_57 aux1_59),
              (show (aux1_54 : ℝ) = aux1_61 from @Rules.compareEq true aux1_27 aux1_60
              (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_28 aux1_29 aux1_27 aux1_60
              (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_27 aux1_62
              (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_28 aux1_63 aux1_64 aux1_62 aux1_65 aux1_66 aux1_67) aux1_68)
              (@Monomial.Proof.rfl' aux1_60) aux1_34)), (show (aux1_58 : ℝ) = aux1_70
              from @Rules.compareEq true aux1_57 aux1_69 aux1_76), (show (aux1_78 : ℝ) = aux1_77
              from @Rules.Scale.liftUnit true aux1_6 false 1000000 1 aux1_7),
              (show (aux1_77 : ℝ) = ((6 * aux1_52) + aux1_79) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
              (show (aux1_80 : ℝ) = (4 * aux1_52) from @Rules.Scale.Kpower true 16 4 2 rfl),
              (show (aux1_79 : ℝ) = (6 * aux1_56) from @Rules.Scale.Kpower true 15625 6 5 rfl),
              (show (aux1_78 : ℝ) ≤ aux1_0 from @liftLe true aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_9 aux1_8),
              (show (aux1_81 : ℝ) = (aux1_0 + aux1_55) from (@Rules.Scale.lift true aux1_22
              (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_26 rfl).1 aux1_10), (show (aux1_83 : ℝ) = (aux1_0 + aux1_82)
              from aux1_84.2.2.2.2.2.2.2.2.2.2.1 aux1_85), (show (aux1_61 : ℝ) = (aux1_82 + aux1_86)
              from aux1_87.2.2.2.2.2.2.2.2.2.2.1 (aux1_87.1 aux1_32 aux1_33)),
              (show (aux1_70 : ℝ) = (aux1_83 + aux1_86) from aux1_88.2.2.2.2.2.2.2.2.2.2.1 aux1_89),
              (show (aux1_44 : ℝ) = (aux1_81 + aux1_53) from aux1_24.2.2.2.2.2.2.2.2.2.2.1 aux1_36),
              (show (aux1_91 : ℝ) = (aux1_46 + aux1_55) from (@Rules.Scale.lift true aux1_90 aux1_45 false 10 1 aux1_92 rfl).1
              aux1_93), (show (aux1_95 : ℝ) = (aux1_91 + aux1_50) from (@Rules.Scale.lift true aux1_94 aux1_96 false 8 1
              (@Rules.Scale.left 8 aux1_96 false 8 1 (@Rules.Scale.nat 8)) rfl).1
              (show (((0 : ℝ)) : ℝ) < aux1_90 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_45 from aux1_93),
              (show (aux1_90 : ℝ) = (10 * aux1_45) from @Rules.Scale.linear aux1_90 aux1_45 false 10 0 aux1_92)])),
              (show ((@Rules.L true s) : ℝ) ≤ aux1_95 from @liftLe true s aux1_94 hs' aux1_98),
              (show ((@Rules.L true l) : ℝ) < aux1_99 from @liftLt true l aux1_14 hi' aux1_100),
              (show (aux1_99 : ℝ) = (aux1_101 + aux1_80) from (@Rules.Scale.lift true aux1_14
              (chunkStart p u i) false 16 1 aux1_15 rfl).1 aux1_17), (show (aux1_102 : ℝ) = ((@Rules.L true l) +
              (@Rules.L true s)) from aux1_103.2.2.2.2.2.2.2.2.2.2.1 (aux1_103.1 aux1_100 aux1_98)),
              (show (aux1_2 : ℝ) = (aux1_104 + aux1_51) from (@Rules.Scale.lift true aux1_1 aux1_11 false 1 8 aux1_40 rfl).1
              aux1_39), (show (aux1_104 : ℝ) = (aux1_101 + aux1_43) from aux1_13.2.2.2.2.2.2.2.2.2.2.1 aux1_39),
              (show (aux1_4 : ℝ) ≤ aux1_102 from @liftLe true aux1_3 (l * s)
              (@Asym.realNLt (l * s) aux1_3 premise1) aux1_41)]), Classical.byContradiction
              (fun premise1 => let aux1_0 : ℝ := (((↑p.m : ℝ) * p.M) ^ 40 * s : ℝ);
      let aux1_1 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_2 : ℝ := @Rules.L true aux1_1;
      let aux1_3 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_4 : ℝ := @Rules.L true aux1_3;
      let aux1_5 := @Rules.nat_pow p.B 500;
      let aux1_6 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
      let aux1_7 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
      let aux1_8 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_9 : ℝ := @Rules.L true aux1_8;
      let aux1_10 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_11 : ℝ := @Rules.L true aux1_10;
      let aux1_12 := @Rules.Scale.linear aux1_10 aux1_8 false 1 0 (@Rules.Scale.left 1 aux1_8 false 1 1 @Rules.Scale.one);
      let aux1_13 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
      let aux1_14 : ℝ := @Rules.L true aux1_13;
      let aux1_15 : ℝ := (((↑p.m : ℝ) * p.M) ^ 40 : ℝ);
      let aux1_16 : ℝ := @Rules.L true aux1_15;
      let aux1_17 := (@Rules.npowLit true aux1_13 40 rfl).2;
      let aux1_18 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_19 : ℝ := @Rules.L true aux1_18;
      let aux1_20 := @Rules.inv_rules true aux1_18;
      let aux1_21 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_22 : ℝ := @Rules.L true aux1_21;
      let aux1_23 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_24 : ℝ := @Rules.L true aux1_23;
      let aux1_25 := @Rules.nat_mul (4 * p.m) p.B;
      let aux1_26 : ℝ := @Rules.Scale.K true 10 1;
      let aux1_27 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_28 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_29 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_30 : ℝ := @Rules.L true aux1_29;
      let aux1_31 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_32 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_33 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_34 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux1_35 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux1_36 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux1_37 := @Monomial.Proof.single aux1_31;
      let aux1_38 := @Rules.nat_mul 4 p.m;
      let aux1_39 : ℝ := @Rules.Scale.K true 4 1;
      let aux1_40 : ℝ := @Rules.Scale.K true 1000000 1;
      let aux1_41 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_42 : ℝ := @Rules.L true aux1_41;
      let aux1_43 := @Rules.Scale.nat 1000000;
      let aux1_44 : ℝ := @Rules.Scale.K true 15625 1;
      let aux1_45 : ℝ := @Rules.Scale.K true 125 1;
      let aux1_46 : ℝ := @Rules.Scale.K true 1000 1;
      let aux1_47 : ℝ := @Rules.Scale.K true 1 4;
      let aux1_48 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
      let aux1_49 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux1_50 := show (((0 : ℝ)) : ℝ) < aux1_41 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_41 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_41 1 false 1000000 0 aux1_43)];
      let aux1_51 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux1_52 := @chainSW ((0 : ℝ)) aux1_41 (((↑p.q : ℝ) : ℝ)) aux1_50 aux1_49;
      let aux1_53 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
      let aux1_54 : ℝ := @Rules.L true aux1_53;
      let aux1_55 := ((Params.lower p).2).2;
      let aux1_56 := @Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
      let aux1_57 := show (((0 : ℝ)) : ℝ) < aux1_53 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ))
          from aux1_52), (show (aux1_53 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_53
          (((↑p.q : ℝ) : ℝ)) false 1000 0 aux1_56)];
      let aux1_58 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
      let aux1_59 : ℝ := @Rules.L true aux1_58;
      let aux1_60 := @Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10);
      let aux1_61 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
      let aux1_62 := @Asym.natLe (p.B ^ 500) p.m aux1_55.1;
      let aux1_63 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_52 aux1_51;
      let aux1_64 := @chainSW ((0 : ℝ)) aux1_1 aux1_3 (aux1_7.1 aux1_63) (@RealTerm.eqGe aux1_3 aux1_1 aux1_5);
      let aux1_65 : ℝ := @Rules.L true aux1_32;
      let aux1_66 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
      let aux1_67 := @chainSW ((0 : ℝ)) aux1_3 (((↑p.m : ℝ) : ℝ)) aux1_64 aux1_62;
      let aux1_68 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M;
      let aux1_69 := aux1_68.1 aux1_67 (@chainSW ((0 : ℝ)) aux1_53 p.M aux1_57 aux1_55.2);
      let aux1_70 : ℝ := @Rules.L true aux1_0;
      let aux1_71 := @Rules.mul_rules true aux1_15 s;
      let aux1_72 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) * 4⁻¹ : ℝ);
      let aux1_73 := @Rules.mul_rules true aux1_58 aux1_21;
      let aux1_74 := @Rules.Scale.linear aux1_58 (((↑p.q : ℝ) : ℝ)) false 10 0 aux1_60;
      let aux1_75 : ℝ := (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ);
      let aux1_76 := @Rules.Scale.right aux1_75 4⁻¹ false 1 4 (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4));
      let aux1_77 := @Rules.Scale.linear aux1_72 aux1_75 false 1 3 aux1_76;
      let aux1_78 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_32;
      let aux1_79 := show (((0 : ℝ)) : ℝ) < aux1_32 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
          from aux1_67), (show (aux1_32 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_32
          (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_66)];
      let aux1_80 := aux1_73.1 (show (((0 : ℝ)) : ℝ) < aux1_58 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_52), (show (aux1_58 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
          from aux1_74)]) (@chainSW ((0 : ℝ)) aux1_23 aux1_21 ((@Rules.mul_rules true aux1_31 (((↑p.B : ℝ) : ℝ))).1
          (@chainSW ((0 : ℝ)) aux1_32 aux1_31 aux1_79 (@RealTerm.eqGe aux1_31 aux1_32 aux1_38)) aux1_63)
          (@RealTerm.eqGe aux1_21 aux1_23 aux1_25));
      let aux1_81 : ℝ := @Rules.L true aux1_72;
      let aux1_82 := @chainSW ((0 : ℝ)) aux1_8 aux1_10 (aux1_20.2.1 aux1_80) (@RealTerm.eqGe aux1_10 aux1_8 aux1_12);
      let aux1_83 := show (((0 : ℝ)) : ℝ) < aux1_72 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_10 from aux1_82),
          (show ((4 * aux1_72) : ℝ) = aux1_10 from aux1_77)];
      show False from by
          have normalize0 := (show (aux1_26 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_27) + aux1_28)
              from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux1_0 : ℝ) ≤ 1 from @Asym.realNLt 1 aux1_0 premise1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
              (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_4 : ℝ) = aux1_2
              from @Rules.compareEq true aux1_3 aux1_1 aux1_5), (show (aux1_2 : ℝ) = (500 * aux1_6) from aux1_7.2.1),
              (show (aux1_11 : ℝ) = aux1_9 from @Rules.compareEq true aux1_10 aux1_8 aux1_12),
              (show (aux1_16 : ℝ) = (40 * aux1_14) from aux1_17.2.1), (show (aux1_9 : ℝ) = (-aux1_19) from aux1_20.1),
              (show (aux1_22 : ℝ) = aux1_24 from @Rules.compareEq true aux1_21 aux1_23 aux1_25), normalize0,
              (show (aux1_27 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_28) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show (aux1_24 : ℝ) = aux1_30 from @Rules.compareEq true aux1_23 aux1_29
              (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_31 aux1_32 aux1_23 aux1_29
              (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_23 aux1_33
              (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_31 aux1_34 aux1_35 aux1_33 aux1_36 aux1_37
              (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_35 aux1_35 (@Monomial.Proof.left aux1_35)))
              (@Monomial.Proof.merge aux1_31 (((↑p.B : ℝ) : ℝ)) aux1_35 aux1_34 aux1_33 aux1_37 aux1_36
              (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_35 1 aux1_35 (@Monomial.Proof.right aux1_35))))
              (@Monomial.Proof.rfl' aux1_29) aux1_38)), (show (aux1_39 : ℝ) = (2 * aux1_27)
              from @Rules.Scale.Kpower true 4 2 2 rfl), (show (aux1_42 : ℝ) = aux1_40
              from @Rules.Scale.liftUnit true aux1_41 false 1000000 1 aux1_43),
              (show (aux1_40 : ℝ) = ((6 * aux1_27) + aux1_44) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
              (show (aux1_46 : ℝ) = ((3 * aux1_27) + aux1_45) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux1_47 : ℝ) = (-aux1_39) from @Rules.Scale.Kinv true 4),
              (show (aux1_44 : ℝ) = (6 * aux1_28) from @Rules.Scale.Kpower true 15625 6 5 rfl),
              (show (aux1_45 : ℝ) = (3 * aux1_28) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show (aux1_42 : ℝ) ≤ aux1_48 from @liftLe true aux1_41 (((↑p.q : ℝ) : ℝ)) aux1_49 aux1_50),
              (show (aux1_48 : ℝ) ≤ aux1_6 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_51 aux1_52),
              (show (aux1_54 : ℝ) ≤ (@Rules.L true p.M) from @liftLe true aux1_53 p.M aux1_55.2 aux1_57),
              (show (aux1_59 : ℝ) = (aux1_48 + aux1_26) from (@Rules.Scale.lift true aux1_58
              (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_60 rfl).1 aux1_52), (show (aux1_54 : ℝ) = (aux1_48 + aux1_46) from
              (@Rules.Scale.lift true aux1_53 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_56 rfl).1 aux1_52),
              (show (aux1_4 : ℝ) ≤ aux1_61 from @liftLe true aux1_3 (((↑p.m : ℝ) : ℝ)) aux1_62 aux1_64),
              (show (aux1_65 : ℝ) = (aux1_61 + aux1_39) from (@Rules.Scale.lift true aux1_32
              (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_66 rfl).1 aux1_67), (show (aux1_14 : ℝ) = (aux1_61 +
              (@Rules.L true p.M)) from aux1_68.2.2.2.2.2.2.2.2.2.2.1 aux1_69),
              (show ((65536 * aux1_70) : ℝ) < (aux1_0 + (1048576 * 1)) from ((@Rules.log_rules true aux1_0).2).1
              (aux1_71.2.2.2.2.1 ((@Rules.powEvenRules aux1_13 40 (@Rules.powEven 20)).1) (@chainWW ((0 : ℝ)) aux1_72 s
              (show (((0 : ℝ)) : ℝ) ≤ aux1_72 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux1_10
              from @chainWW ((0 : ℝ)) aux1_8 aux1_10 (aux1_20.2.2.2.1 (aux1_73.2.2.2.2.1
              (show (((0 : ℝ)) : ℝ) ≤ aux1_58 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from
              (@Rules.nat_rules p.q).1), (show (aux1_58 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
              from aux1_74)]) ((@Rules.nat_rules (4 * p.m * p.B)).1))) (@RealTerm.eqGe aux1_10 aux1_8 aux1_12)),
              (show ((4 * aux1_72) : ℝ) = aux1_10 from aux1_77)]) hs))), (show (aux1_30 : ℝ) = (aux1_6 + aux1_65)
              from aux1_78.2.2.2.2.2.2.2.2.2.2.1 (aux1_78.1 aux1_63 aux1_79)),
              (show (aux1_19 : ℝ) = (aux1_59 + aux1_22) from aux1_73.2.2.2.2.2.2.2.2.2.2.1 aux1_80),
              (show (aux1_81 : ℝ) = (aux1_11 + aux1_47) from (@Rules.Scale.lift true aux1_72 aux1_75 false 1 4 aux1_76 rfl).1
              aux1_82), (show (aux1_81 : ℝ) ≤ (@Rules.L true s) from @liftLe true aux1_72 s hs aux1_83),
              (show (aux1_70 : ℝ) = (aux1_16 + (@Rules.L true s)) from aux1_71.2.2.2.2.2.2.2.2.2.2.1 (aux1_71.1
              (aux1_17.1 aux1_69) (@chainSW ((0 : ℝ)) aux1_72 s aux1_83 hs)))])⟩⟩)

set_option maxRecDepth 10000 in
theorem inv_freq_le {u : ℝ} (hu : 0 < u) (i : Fin p.B) :
    (freq p u i)⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
      let aux1_3 : ℝ := @Rules.L true aux1_2;
      let aux1_4 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
      let aux1_5 : ℝ := @Rules.L true aux1_4;
      let aux1_6 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_7 := @Rules.inv_rules true aux1_0;
      let aux1_8 : ℝ := (16 ^ (↑i : ℕ) * u⁻¹ * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_9 : ℝ := (16 ^ (↑i : ℕ) * u⁻¹ : ℝ);
      let aux1_10 : ℝ := (16 ^ (↑i : ℕ) : ℝ);
      let aux1_11 := @Rules.mul_rules true aux1_10 u⁻¹;
      let aux1_12 := (@Rules.pow_rules true 16 ((↑i : ℕ))).2;
      let aux1_13 := @Rules.Scale.nat 16;
      let aux1_14 := @Rules.inv_rules true u;
      let aux1_15 := aux1_11.1 (aux1_12.1 (show (((0 : ℝ)) : ℝ) < 16 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (16 : ℝ) = (16 * 1)
          from @Rules.Scale.linear 16 1 false 16 0 aux1_13)])) (aux1_14.2.1 hu);
      let aux1_16 : ℝ := (16 ^ (↑i : ℕ) / u * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) : ℝ);
      let aux1_17 : ℝ := (16 ^ (↑i : ℕ) / u * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) * 8⁻¹ : ℝ);
      let aux1_18 : ℝ := ((16 ^ (↑i : ℕ) / u * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) / 8)⁻¹ : ℝ);
      let aux1_19 := @Rules.inv_rules true ((16 ^ (↑i : ℕ) / u * (1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))) / 8 : ℝ));
      let aux1_20 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 3 * u : ℝ);
      let aux1_21 : ℝ := ((↑p.m : ℝ) * (↑p.B : ℝ) ^ 3 : ℝ);
      let aux1_22 := @Rules.mul_rules true aux1_21 u;
      let aux1_23 : ℝ := ((↑p.B : ℝ) ^ 3 : ℝ);
      let aux1_24 := @Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) aux1_23;
      let aux1_25 := @Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 3 rfl;
      let aux1_26 := @Asym.realNLe aux1_18 aux1_20 premise1;
      let aux1_27 := @Rules.Scale.right aux1_16 8⁻¹ false 1 8 (@Rules.Scale.inv 8 false 8 1 (@Rules.Scale.nat 8));
      let aux1_28 := show (((0 : ℝ)) : ℝ) < aux1_16 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_17
          from @RealTerm.notLe aux1_17 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_17 ((0 : ℝ))) aux1_18 ((0 : ℝ)) aux1_19.2.2.2.2
          (@chainWS ((0 : ℝ)) aux1_20 aux1_18 (aux1_22.2.2.2.2.1 (aux1_24.2.2.2.2.1 ((@Rules.nat_rules p.m).1) (aux1_25.1
          ((@Rules.nat_rules p.B).1))) (@RealTerm.weaken ((0 : ℝ)) u hu)) aux1_26))),
          (show ((8 * aux1_17) : ℝ) = aux1_16 from @Rules.Scale.linear aux1_17 aux1_16 false 1 7 aux1_27)];
      let aux1_29 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
      let aux1_30 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ * (16 ^ (↑i : ℕ) * (u⁻¹ * 1)) : ℝ);
      let aux1_31 : ℝ := (16 ^ (↑i : ℕ) * (u⁻¹ * 1) : ℝ);
      let aux1_32 := @Monomial.Proof.merge aux1_9 aux1_29 aux1_31 ((1 * (10 * (↑p.q : ℝ) * (Nat.cast
          (4 * p.m * p.B) : ℝ))⁻¹ * 1 : ℝ)) aux1_30 (@Monomial.Proof.merge aux1_10 u⁻¹ ((16 ^ (↑i : ℕ) * 1 : ℝ)) (u⁻¹ * 1) aux1_31
          (@Monomial.Proof.single aux1_10) (@Monomial.Proof.single u⁻¹) (@Monomial.Proof.takeL aux1_10 1 (u⁻¹ * 1) (u⁻¹ * 1)
          (@Monomial.Proof.left (u⁻¹ * 1)))) (@Monomial.Proof.single aux1_29) (@Monomial.Proof.takeR aux1_29 aux1_31 1 aux1_31
          (@Monomial.Proof.right aux1_31));
      let aux1_33 := @Rules.Scale.linear aux1_29 aux1_6 false 1 0 (@Rules.Scale.left 1 aux1_6 false 1 1 @Rules.Scale.one);
      let aux1_34 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux1_35 : ℝ := @Rules.L true aux1_18;
      let aux1_36 : ℝ := @Rules.L true aux1_17;
      let aux1_37 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
      let aux1_38 : ℝ := @Rules.L true aux1_23;
      let aux1_39 : ℝ := @Rules.Scale.K true 8 1;
      let aux1_40 : ℝ := @Rules.Scale.K true 1 8;
      let aux1_41 : ℝ := @Rules.L true aux1_6;
      let aux1_42 : ℝ := @Rules.L true aux1_29;
      let aux1_43 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_44 : ℝ := ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true 16 : ℝ);
      let aux1_45 : ℝ := @Rules.L true aux1_10;
      let aux1_46 : ℝ := ((↑(↑i : ℕ) : ℝ) : ℝ);
      let aux1_47 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
      let aux1_48 : ℝ := @Rules.L true aux1_47;
      let aux1_49 : ℝ := @Rules.Scale.K true 10 1;
      let aux1_50 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_51 : ℝ := ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true 16 1 : ℝ);
      let aux1_52 : ℝ := @Rules.Scale.K true 16 1;
      let aux1_53 := @Monomial.Proof.rfl' aux1_51;
      let aux1_54 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
      let aux1_55 : ℝ := @Rules.L true aux1_54;
      let aux1_56 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
      let aux1_57 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
      let aux1_58 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
      let aux1_59 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
      let aux1_60 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
      let aux1_61 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
      let aux1_62 := @Monomial.Proof.single aux1_56;
      let aux1_63 : ℝ := ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.Scale.K true 2 1 : ℝ);
      let aux1_64 := @Monomial.Proof.rfl' aux1_63;
      let aux1_65 : ℝ := ((↑(↑i : ℕ) : ℝ) * Transcendence.Arith.Scl.Rules.L true 2 : ℝ);
      let aux1_66 := @Monomial.Proof.rfl' aux1_65;
      let aux1_67 : ℝ := ((↑(↑i : ℕ) : ℝ) * 1 : ℝ);
      let aux1_68 := @Monomial.Proof.single aux1_46;
      let aux1_69 : ℝ := @Rules.Scale.K true 4 1;
      let aux1_70 : ℝ := @Rules.Scale.K true 1000000 1;
      let aux1_71 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_72 : ℝ := @Rules.L true aux1_71;
      let aux1_73 := @Rules.Scale.nat 1000000;
      let aux1_74 : ℝ := @Rules.Scale.K true 15625 1;
      let aux1_75 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
      let aux1_76 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux1_77 := show (((0 : ℝ)) : ℝ) < aux1_71 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_71 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_71 1 false 1000000 0 aux1_73)];
      let aux1_78 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
      let aux1_79 := @chainSW ((0 : ℝ)) aux1_71 (((↑p.q : ℝ) : ℝ)) aux1_77 aux1_76;
      let aux1_80 : ℝ := @Rules.L true aux1_9;
      let aux1_81 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
      let aux1_82 : ℝ := @Rules.L true aux1_21;
      let aux1_83 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_84 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_85 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_79 aux1_78;
      let aux1_86 := @chainSW ((0 : ℝ)) aux1_83 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_84 aux1_83 (((@Rules.npowLit true
          (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_85) (@RealTerm.eqGe aux1_83 aux1_84 (@Rules.nat_pow p.B 500)))
          (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1));
      let aux1_87 := aux1_24.1 aux1_86 (aux1_25.2.1 aux1_85);
      let aux1_88 : ℝ := @Rules.L true aux1_57;
      let aux1_89 := @Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4);
      let aux1_90 : ℝ := @Rules.L true aux1_20;
      let aux1_91 := aux1_22.1 aux1_87 hu;
      let aux1_92 : ℝ := @Rules.L true aux1_16;
      let aux1_93 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_57;
      show False from by
          have normalize0 := (show (aux1_49 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_43) + aux1_50)
              from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux1_1 : ℝ) = (aux1_3 + aux1_5) from (((((((((((@Rules.mul_rules true aux1_2
              aux1_4).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe aux1_0 ((0 : ℝ)) (@revLe
              (@RealTerm.le aux1_0 ((0 : ℝ))) aux1_6 ((0 : ℝ)) aux1_7.2.2.2.2 (@RealTerm.notLe aux1_6 ((0 : ℝ)) (@revLe
              (@RealTerm.le aux1_6 ((0 : ℝ))) aux1_8 ((0 : ℝ)) (((((((@Rules.mul_rules true aux1_9 aux1_6).2).2).2).2).2).1
              (@RealTerm.weaken ((0 : ℝ)) aux1_9 aux1_15)) (@chainSW ((0 : ℝ)) aux1_16 aux1_8 aux1_28
              (@RealTerm.eqLe aux1_16 aux1_8 (@Monomial.Proof.dist aux1_9 aux1_29 aux1_6 aux1_16 aux1_8
              (@Monomial.Proof.join ((16 ^ (↑i : ℕ) * u⁻¹ * (1 * (10 * (↑p.q : ℝ) * (Nat.cast
              (4 * p.m * p.B) : ℝ))⁻¹) : ℝ)) aux1_16 aux1_30 aux1_32 aux1_32) (@Monomial.Proof.rfl' aux1_8) aux1_33)))))))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_34),
              (show (aux1_35 : ℝ) = (-aux1_36) from aux1_19.1), (show (aux1_38 : ℝ) = (3 * aux1_37) from aux1_25.2.2.1),
              (show (aux1_40 : ℝ) = (-aux1_39) from @Rules.Scale.Kinv true 8),
              (show (aux1_42 : ℝ) = aux1_41 from @Rules.compareEq true aux1_29 aux1_6 aux1_33),
              (show (aux1_39 : ℝ) = (3 * aux1_43) from @Rules.Scale.Kpower true 8 3 2 rfl),
              (show (aux1_45 : ℝ) = aux1_44 from aux1_12.2.1), (show ((@Rules.L true u⁻¹) : ℝ) = (-(@Rules.L true u))
              from aux1_14.1), (show (aux1_41 : ℝ) = (-aux1_1) from aux1_7.1),
              (show (((0 : ℝ)) : ℝ) ≤ aux1_46 from (@Rules.nat_rules ((↑i : ℕ))).1),
              (show (aux1_5 : ℝ) = aux1_48 from @Rules.compareEq true aux1_4 aux1_47
              (@Rules.nat_mul (4 * p.m) p.B)), normalize0, (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_50) from
              (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (aux1_44 : ℝ) = aux1_51
              from @Monomial.Proof.dist aux1_46 (@Rules.L true 16) aux1_52 aux1_44 aux1_51 (@Monomial.Proof.rfl' aux1_44) aux1_53
              (@Rules.Scale.liftUnit true 16 false 16 1 aux1_13)), (show (aux1_48 : ℝ) = aux1_55
              from @Rules.compareEq true aux1_47 aux1_54 (@Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_56 aux1_57 aux1_47 aux1_54
              (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_47 aux1_58
              (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_56 aux1_59 aux1_60 aux1_58 aux1_61 aux1_62
              (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_60 aux1_60 (@Monomial.Proof.left aux1_60)))
              (@Monomial.Proof.merge aux1_56 (((↑p.B : ℝ) : ℝ)) aux1_60 aux1_59 aux1_58 aux1_62 aux1_61
              (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_60 1 aux1_60 (@Monomial.Proof.right aux1_60))))
              (@Monomial.Proof.rfl' aux1_54) (@Rules.nat_mul 4 p.m))), (show (aux1_51 : ℝ) = (4 * aux1_63)
              from @Monomial.Proof.dist aux1_46 aux1_52 (4 * aux1_43) aux1_51 (4 * aux1_63) aux1_53
              (@Monomial.Proof.scale aux1_46 4 aux1_43 aux1_63 aux1_64) (@Rules.Scale.Kpower true 16 4 2 rfl)),
              (show (aux1_63 : ℝ) = aux1_65 from @Monomial.Proof.dist aux1_46 aux1_43
              (@Rules.L true 2) aux1_63 aux1_65 aux1_64 aux1_66 (@Rules.Scale.K2 true)),
              (show (aux1_65 : ℝ) = aux1_46 from @Monomial.Proof.dist aux1_46 (@Rules.L true 2) 1 aux1_65 aux1_46 aux1_66
              (@Monomial.Proof.join aux1_67 aux1_46 aux1_67 (@Monomial.Proof.merge aux1_46 1 aux1_67 1 aux1_67 aux1_68
              (@Monomial.Proof.rfl' 1) (@Monomial.Proof.right aux1_67)) aux1_68) aux1_34),
              (show (aux1_69 : ℝ) = (2 * aux1_43) from @Rules.Scale.Kpower true 4 2 2 rfl),
              (show (aux1_72 : ℝ) = aux1_70 from @Rules.Scale.liftUnit true aux1_71 false 1000000 1 aux1_73),
              (show (aux1_70 : ℝ) = ((6 * aux1_43) + aux1_74) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
              (show (aux1_74 : ℝ) = (6 * aux1_50) from @Rules.Scale.Kpower true 15625 6 5 rfl),
              (show (aux1_72 : ℝ) ≤ aux1_75 from @liftLe true aux1_71 (((↑p.q : ℝ) : ℝ)) aux1_76 aux1_77),
              (show (aux1_75 : ℝ) ≤ aux1_37 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_78 aux1_79),
              (show (aux1_3 : ℝ) = (aux1_75 + aux1_49) from (@Rules.Scale.lift true aux1_2 (((↑p.q : ℝ) : ℝ)) false 10 1
              (@Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10)) rfl).1 aux1_79),
              (show (aux1_80 : ℝ) = (aux1_45 + (@Rules.L true u⁻¹)) from aux1_11.2.2.2.2.2.2.2.2.2.2.1 aux1_15),
              (show (aux1_82 : ℝ) = (aux1_81 + aux1_38) from aux1_24.2.2.2.2.2.2.2.2.2.2.1 aux1_87),
              (show (aux1_88 : ℝ) = (aux1_81 + aux1_69) from (@Rules.Scale.lift true aux1_57
              (((↑p.m : ℝ) : ℝ)) false 4 1 aux1_89 rfl).1 aux1_86), (show (aux1_90 : ℝ) < aux1_35
              from @liftLt true aux1_20 aux1_18 aux1_26 aux1_91), (show (aux1_90 : ℝ) = (aux1_82 +
              (@Rules.L true u)) from aux1_22.2.2.2.2.2.2.2.2.2.2.1 aux1_91),
              (show (aux1_36 : ℝ) = (aux1_92 + aux1_40) from (@Rules.Scale.lift true aux1_17 aux1_16 false 1 8 aux1_27 rfl).1
              aux1_28), (show (aux1_92 : ℝ) = (aux1_80 + aux1_42) from (((((((((((@Rules.mul_rules true ((16 ^ (↑i : ℕ) / u : ℝ))
              ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 aux1_28),
              (show (aux1_55 : ℝ) = (aux1_37 + aux1_88) from aux1_93.2.2.2.2.2.2.2.2.2.2.1 (aux1_93.1 aux1_85
              (show (((0 : ℝ)) : ℝ) < aux1_57 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ)) from aux1_86),
              (show (aux1_57 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_57
              (((↑p.m : ℝ) : ℝ)) false 4 0 aux1_89)])))]))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

end
end

end

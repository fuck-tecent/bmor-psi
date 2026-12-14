import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.DigitSumEstimates

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Estimates.lean (part 2) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Real Filter
variable {sa : ScaleParams}
variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

private lemma low_polylog (D J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ m k : ℝ, m = b ^ J → m * b ^ 2 ≤ 2 * k →
      m * (log (m ^ 100)) ^ D + log (k ^ 2) ≤ c * k := by
  exact (let aux0_0 := @Internal.Event.empty ℝ atTop;
      let aux0_1 := @Internal.Event.merge ℝ atTop aux0_0 aux0_0;
      let aux0_2 := @Internal.Event.merge ℝ atTop aux0_1 aux0_1;
      @Internal.enter ℝ atTop (fun premise1 => ∀ (m k : ℝ), m = premise1 ^ J → m * premise1 ^ 2 ≤ 2 * k → m * log
          (m ^ 100) ^ D + log (k ^ 2) ≤ c * k) (@Internal.Event.merge ℝ atTop aux0_0 (@Internal.Event.merge ℝ atTop
          (@Internal.Event.merge ℝ atTop (@Internal.Event.merge ℝ atTop (@Internal.Event.merge ℝ atTop
          (@Internal.Event.mk ℝ atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 ((↑J : ℝ))) (@Asym.envelope (@Asym.costOf 1048576
          (@Rules.L false c)) (@Asym.costOf 1048576 ((↑D : ℝ)))))) 3 premise1) (@Asym.realTop false (@Asym.envelope
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 ((↑J : ℝ)))
          (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false c)) (@Asym.costOf 1048576 ((↑D : ℝ)))))) 3 ℝ atTop
          (fun premise1 => premise1) (@Asym.idTendsto ℝ atTop))) aux0_0) aux0_1) aux0_2)
          (@Internal.Event.merge ℝ atTop aux0_2 aux0_2))) (fun premise1 => fun premise2 => fun premise3 => fun premise4 => fun
          premise5 => fun premise6 => Classical.byContradiction (fun premise7 => let aux7_0 : ℝ := @Asym.costOf 1048576 1;
      let aux7_1 : ℝ := @Asym.costOf 1048576 2;
      let aux7_2 : ℝ := @Asym.envelope aux7_0 aux7_1;
      let aux7_3 : ℝ := @Asym.costOf 1048576 ((↑J : ℝ));
      let aux7_4 : ℝ := @Asym.costOf 1048576 (@Rules.L false c);
      let aux7_5 : ℝ := @Asym.costOf 1048576 ((↑D : ℝ));
      let aux7_6 : ℝ := @Asym.envelope aux7_4 aux7_5;
      let aux7_7 : ℝ := @Asym.envelope aux7_3 aux7_6;
      let aux7_8 : ℝ := @Asym.envelope aux7_2 aux7_7;
      let aux7_9 := @Asym.envelopeRight aux7_8 aux7_2 aux7_7 (@RealTerm.reflex aux7_8);
      let aux7_10 := @Rules.log_two_false;
      let aux7_11 : ℝ := @Rules.L false premise1;
      let aux7_12 : ℝ := @Rules.L false aux7_11;
      let aux7_13 : ℝ := @Rules.L false aux7_12;
      let aux7_14 := @Internal.here ℝ atTop (fun premise8 => @Asym.Wide false (@Asym.envelope (@Asym.envelope
          (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 ((↑J : ℝ))) (@Asym.envelope
          (@Asym.costOf 1048576 (@Rules.L false c)) (@Asym.costOf 1048576 ((↑D : ℝ)))))) 3 premise8)
          (@Asym.realTop false aux7_8 3 ℝ atTop (fun premise8 => premise8) (@Asym.idTendsto ℝ atTop)) premise1 premise2.1.2.1.1.1.1;
      let aux7_15 := @Asym.wideTail false aux7_8 2 premise1 aux7_14;
      let aux7_16 := @Asym.wideTail false aux7_8 1 aux7_11 aux7_15;
      let aux7_17 := @Asym.wideHead false aux7_8 0 aux7_13 (@Asym.wideTail false aux7_8 0 aux7_12 aux7_16);
      let aux7_18 := @Asym.envelopeRight aux7_8 aux7_3 aux7_6 aux7_9;
      let aux7_19 := (@Asym.costSpecs aux7_8 1048576 ((↑D : ℝ)) (@Asym.envelopeRight aux7_8 aux7_4 aux7_5 aux7_18)).1;
      let aux7_20 : ℝ := @Rules.L false ((↑J : ℝ));
      let aux7_21 := (@Rules.nat_rules J).1;
      let aux7_22 : ℝ := @Rules.L false ((↑D : ℝ));
      let aux7_23 := ((@Rules.log_rules false ((↑D : ℝ))).2).1 ((@Rules.nat_rules D).1);
      let aux7_24 := @Asym.envelopeLeft aux7_8 aux7_2 aux7_7 (@RealTerm.reflex aux7_8);
      let aux7_25 := @chainWS ((0 : ℝ)) aux7_8 aux7_12 (@RealTerm.weaken ((0 : ℝ)) aux7_8
          (show (((0 : ℝ)) : ℝ) < aux7_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 1
          (@Asym.envelopeLeft aux7_8 aux7_0 aux7_1 aux7_24)).1)])) (@Asym.wideHead false aux7_8 1 aux7_12 aux7_16);
      let aux7_26 := ((@Rules.log_rules false aux7_12).2).1 (@RealTerm.weaken ((0 : ℝ)) aux7_12 aux7_25);
      let aux7_27 := @Rules.log_one_rule false;
      let aux7_28 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2)];
      let aux7_29 : ℝ := (↑J * Transcendence.Arith.Scl.Rules.L false premise1 : ℝ);
      let aux7_30 : ℝ := @Rules.L false aux7_29;
      let aux7_31 := ((((@Rules.mul_rules false ((↑J : ℝ)) aux7_11).2).2).2).2;
      let aux7_32 : ℝ := @Rules.L false (premise1 ^ J);
      let aux7_33 : ℝ := @Rules.L false premise3;
      let aux7_34 : ℝ := @Rules.L false (premise3 ^ 100);
      let aux7_35 : ℝ := log (premise3 ^ 100) ^ D;
      let aux7_36 : ℝ := log (premise3 ^ 100);
      let aux7_37 := @Rules.pow_rules false aux7_36 D;
      let aux7_38 := @Asym.wideHead false aux7_8 2 aux7_11 aux7_15;
      let aux7_39 := @chainWS ((0 : ℝ)) aux7_8 aux7_11 (@RealTerm.weaken ((0 : ℝ)) aux7_8
          (show (((0 : ℝ)) : ℝ) < aux7_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 1
          (@Asym.envelopeLeft aux7_8 aux7_0 aux7_1 aux7_24)).1)])) aux7_38;
      let aux7_40 := aux7_31.1 aux7_21 (@RealTerm.weaken ((0 : ℝ)) aux7_11 aux7_39);
      let aux7_41 := (@Rules.pow_rules false premise1 J).2;
      let aux7_42 := @chainWW ((0 : ℝ)) aux7_29 aux7_32 aux7_40 (@RealTerm.eqGe aux7_32 aux7_29 aux7_41.2.1);
      let aux7_43 := @Rules.compareEq false premise3 (premise1 ^ J) premise5;
      let aux7_44 := @chainWW ((0 : ℝ)) aux7_32 aux7_33 aux7_42 (@RealTerm.eqGe aux7_33 aux7_32 aux7_43);
      let aux7_45 := (((@Rules.npowLit false premise3 100 rfl).2).2).1;
      let aux7_46 := show (((0 : ℝ)) : ℝ) ≤ aux7_34 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux7_33 from aux7_44),
          (show (aux7_34 : ℝ) = (100 * aux7_33) from aux7_45)];
      let aux7_47 : ℝ := @Rules.L false (premise1 ^ 2);
      let aux7_48 := (@Rules.npowLit false premise1 2 rfl).2;
      let aux7_49 : ℝ := @Rules.Scale.K false 2 1;
      let aux7_50 := @Rules.Scale.K2 false;
      let aux7_51 := (@Asym.costSpecs aux7_8 1048576 (@Rules.L false c) (@Asym.envelopeLeft aux7_8 aux7_4 aux7_5 aux7_18)).2;
      let aux7_52 := ((@Rules.log_rules false aux7_11).2).1 (@RealTerm.weaken ((0 : ℝ)) aux7_11 aux7_39);
      let aux7_53 : ℝ := premise3 * premise1 ^ 2;
      let aux7_54 : ℝ := @Rules.L false aux7_53;
      let aux7_55 := @Rules.mul_rules false premise3 (premise1 ^ 2);
      let aux7_56 := @chainWS ((0 : ℝ)) aux7_8 premise1 (@RealTerm.weaken ((0 : ℝ)) aux7_8
          (show (((0 : ℝ)) : ℝ) < aux7_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 1
          (@Asym.envelopeLeft aux7_8 aux7_0 aux7_1 aux7_24)).1)])) (@Asym.wideHead false aux7_8 3 premise1 aux7_14);
      let aux7_57 := @chainSW ((0 : ℝ)) (premise1 ^ J) premise3 (aux7_41.1 aux7_56) (@RealTerm.eqGe premise3 (premise1 ^ J) premise5);
      let aux7_58 := aux7_55.1 aux7_57 (aux7_48.1 aux7_56);
      let aux7_59 := aux7_55.2.2.2.2.2.2.2.2.2.2.1 aux7_58;
      let aux7_60 : ℝ := @Rules.L false (2 * premise4);
      let aux7_61 := @liftLe false aux7_53 (2 * premise4) premise6 aux7_58;
      let aux7_62 : ℝ := @Rules.L false aux7_35;
      let aux7_63 : ℝ := @Rules.L false premise4;
      let aux7_64 := @Rules.Scale.left 2 premise4 false 2 1 (@Rules.Scale.nat 2);
      let aux7_65 := show (((0 : ℝ)) : ℝ) < premise4 from by linarith only [(show (((0 : ℝ)) : ℝ) < (2 * premise4)
          from @chainSW ((0 : ℝ)) aux7_53 (2 * premise4) aux7_58 premise6),
          (show ((2 * premise4) : ℝ) = (2 * premise4) from @Rules.Scale.linear (2 * premise4) premise4 false 2 0 aux7_64)];
      let aux7_66 := (@Rules.Scale.lift false (2 * premise4) premise4 false 2 1 aux7_64 rfl).1 aux7_65;
      let aux7_67 : ℝ := @Rules.L false (c * premise4);
      let aux7_68 : ℝ := premise3 * log (premise3 ^ 100) ^ D + log (premise4 ^ 2);
      let aux7_69 : ℝ := @Rules.L false aux7_68;
      let aux7_70 := @Asym.realNLe aux7_68 (c * premise4) premise7;
      let aux7_71 := @Rules.mul_rules false c premise4;
      let aux7_72 := aux7_71.1 hc aux7_65;
      let aux7_73 := @liftLt false (c * premise4) aux7_68 aux7_70 aux7_72;
      let aux7_74 := aux7_71.2.2.2.2.2.2.2.2.2.2.1 aux7_72;
      let aux7_75 : ℝ := premise3 * log (premise3 ^ 100) ^ D;
      let aux7_76 : ℝ := @Rules.L false aux7_75;
      let aux7_77 := (@Rules.weak_mul_rules false premise3 aux7_35).2 (@chainWW 1 (premise1 ^ J) premise3
          (@RealTerm.notLt (premise1 ^ J) 1 (@revLt (@RealTerm.lt (premise1 ^ J) 1) aux7_32 (@Rules.L false 1)
          (@Rules.compareLt false false false 0 0 (premise1 ^ J) 1 (aux7_41.1 aux7_56)) (@chainWW
          (@Rules.L false 1) ((0 : ℝ)) aux7_32 (@RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27) aux7_42)))
          (@RealTerm.eqGe premise3 (premise1 ^ J) premise5));
      let aux7_78 := @chainWS ((0 : ℝ)) (c * premise4) aux7_68 (@RealTerm.weaken ((0 : ℝ)) (c * premise4) aux7_72) aux7_70;
      let aux7_79 : ℝ := @Rules.L false (premise4 ^ 2);
      let aux7_80 := @Rules.add_rule aux7_75 (log (premise4 ^ 2));
      let aux7_81 := (((@Rules.npowLit false premise4 2 rfl).2).2).1;
      let aux7_82 := @Rules.compareLe false false false 0 1 aux7_68 aux7_75 aux7_78
          (show (aux7_68 : ℝ) ≤ (2 * aux7_75) from by linarith only [(show (aux7_8 : ℝ) < aux7_11 from aux7_38),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2),
          (show (aux7_33 : ℝ) = aux7_32 from aux7_43), (show (aux7_32 : ℝ) = aux7_29 from aux7_41.2.1),
          (show (aux7_68 : ℝ) = (aux7_75 + aux7_79) from aux7_80), (show (aux7_47 : ℝ) = (2 * aux7_11) from aux7_48.2.1),
          (show (aux7_79 : ℝ) = (2 * aux7_63) from aux7_81), (show (aux7_49 : ℝ) = (@Rules.L false 2) from aux7_50),
          (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux7_8 from aux7_51),
          (show ((65536 * aux7_12) : ℝ) < (aux7_11 + (1048576 * 1)) from aux7_52), (show (((0 : ℝ)) : ℝ) ≤ aux7_29 from aux7_40),
          (show (aux7_54 : ℝ) = (aux7_33 + aux7_47) from aux7_59), (show (aux7_54 : ℝ) ≤ aux7_60 from aux7_61),
          (show (aux7_60 : ℝ) = (aux7_63 + aux7_49) from aux7_66), (show (aux7_67 : ℝ) < aux7_69 from aux7_73),
          (show (aux7_67 : ℝ) = ((@Rules.L false c) + aux7_63) from aux7_74),
          (show ((65536 * aux7_69) : ℝ) < (aux7_68 + (1048576 * 1)) from ((@Rules.log_rules false aux7_68).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux7_68 aux7_78)), (show ((18446744073709551616 * 1) : ℝ) < aux7_12
          from @RealTerm.notLe aux7_12 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux7_12
          (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show ((2097152 * 1) : ℝ) < aux7_13
          from @chainWS (2097152 * 1) aux7_8 aux7_13 (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
          (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
          (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]);
      let aux7_83 := ((((@Rules.mul_rules false premise3 aux7_35).2).2).2).2;
      let aux7_84 := aux7_83.1 (@RealTerm.weaken ((0 : ℝ)) premise3 aux7_57) (aux7_37.1 aux7_46);
      let aux7_85 := @chainSW ((0 : ℝ)) aux7_32 aux7_29 (@chainSW ((0 : ℝ)) aux7_33 aux7_32
          (show (((0 : ℝ)) : ℝ) < aux7_33 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux7_34
          from @RealTerm.notLe aux7_34 ((0 : ℝ)) (@revEq (@RealTerm.le aux7_34 ((0 : ℝ))) aux7_35 ((0 : ℝ)) (@skipGuard
          (@RealTerm.le aux7_34 ((0 : ℝ))) (@RealTerm.lt ((0 : ℝ)) ((↑D : ℝ)))
          (@RealTerm.eq aux7_35 ((0 : ℝ))) (aux7_37.2.2.2.2 aux7_46) (@RealTerm.notLe ((↑D : ℝ)) ((0 : ℝ)) (@revEq
          (@RealTerm.le ((↑D : ℝ)) ((0 : ℝ))) aux7_35 1 aux7_37.2.2.2.1 (show (1 : ℝ) < aux7_35 from by
          have normalize0 := (show (aux7_69 : ℝ) ≤ (aux7_76 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_82)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show (aux7_8 : ℝ) < aux7_11 from aux7_38), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2),
              (show (aux7_47 : ℝ) = (2 * aux7_11) from aux7_48.2.1), (show (aux7_49 : ℝ) = (@Rules.L false 2) from aux7_50),
              (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux7_8 from aux7_51),
              (show ((65536 * aux7_12) : ℝ) < (aux7_11 + (1048576 * 1)) from aux7_52),
              (show (aux7_54 : ℝ) = (aux7_33 + aux7_47) from aux7_59), (show (aux7_54 : ℝ) ≤ aux7_60 from aux7_61),
              (show ((65536 * aux7_62) : ℝ) < (aux7_35 + (1048576 * 1)) from ((@Rules.log_rules false aux7_35).2).1
              (aux7_37.1 aux7_46)), (show (aux7_60 : ℝ) = (aux7_63 + aux7_49) from aux7_66),
              (show (aux7_67 : ℝ) < aux7_69 from aux7_73), (show (aux7_67 : ℝ) = ((@Rules.L false c) + aux7_63) from aux7_74),
              (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show ((2097152 * 1) : ℝ) < aux7_13
              from @chainWS (2097152 * 1) aux7_8 aux7_13 (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [
              (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
              (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
              (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux7_76 : ℝ) ≤ (aux7_33 + aux7_62)
              from aux7_77), normalize0])))) (@RealTerm.notLe aux7_35 ((0 : ℝ)) (@revLe
              (@RealTerm.le aux7_35 ((0 : ℝ))) aux7_75 ((0 : ℝ)) (aux7_83.2.1 (@RealTerm.weaken ((0 : ℝ)) premise3 aux7_57))
              (@RealTerm.notLe aux7_75 ((0 : ℝ)) (@revEq (@RealTerm.le aux7_75 ((0 : ℝ))) aux7_76 ((0 : ℝ)) (@skipGuard
              (@RealTerm.le aux7_75 ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux7_75)
              (@RealTerm.eq aux7_76 ((0 : ℝ))) ((@Rules.log_rules false aux7_75).1) aux7_84)
              (show (((0 : ℝ)) : ℝ) < aux7_76 from by linarith only [(show ((2173 * 1) : ℝ) < (50 * aux7_76) from by
          have normalize0 := (show (aux7_69 : ℝ) ≤ (aux7_76 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_82)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28),
              (show ((1104 * 1) : ℝ) < (25 * aux7_69) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤
              (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux7_27),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux7_10.1),
              (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux7_69
              from @Rules.compareLt false false false 64 0 1 aux7_68 @Rules.one_rule
              (show ((18446744073709551616 * 1) : ℝ) < aux7_68 from by linarith only [
              (show ((24178516392292583473151993 * 1) : ℝ) < (5 * aux7_68) from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ aux7_75 from aux7_84), (show ((24178516392292583473151993 * 1) : ℝ) < (5 * aux7_79)
              from by linarith only [(show ((24178516392292583473151993 * 1) : ℝ) < (10 * aux7_63) from by linarith only [
              (show ((10 * aux7_49) : ℝ) < (7 * 1) from by linarith only [(show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show (aux7_49 : ℝ) = (@Rules.L false 2) from aux7_50)]),
              (show ((2417851639229258347315200 * 1) : ℝ) < aux7_60 from @chainSW (2417851639229258347315200 * 1) aux7_54 aux7_60
              (show ((2417851639229258347315200 * 1) : ℝ) < aux7_54 from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ aux7_33 from aux7_44), (show ((2417851639229258347315200 * 1) : ℝ) < aux7_47
              from by linarith only [(show ((1208925819614629173657600 * 1) : ℝ) < aux7_11 from by linarith only [
              (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show ((2097152 * 1) : ℝ) < aux7_13
              from @chainWS (2097152 * 1) aux7_8 aux7_13 (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [
              (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
              (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
              (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((65536 * aux7_12) : ℝ) < (aux7_11 + (1048576 * 1))
              from aux7_52)]), (show (aux7_47 : ℝ) = (2 * aux7_11) from aux7_48.2.1)]),
              (show (aux7_54 : ℝ) = (aux7_33 + aux7_47) from aux7_59)]) aux7_61),
              (show (aux7_60 : ℝ) = (aux7_63 + aux7_49) from aux7_66)]), (show (aux7_79 : ℝ) = (2 * aux7_63) from aux7_81)]),
              (show (aux7_68 : ℝ) = (aux7_75 + aux7_79) from aux7_80)]), (show (((0 : ℝ)) : ℝ) < 1
              from @Rules.one_rule)]))]), normalize0]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))))))),
              (show (aux7_34 : ℝ) = (100 * aux7_33) from aux7_45)]) (@RealTerm.eqLe aux7_33 aux7_32 aux7_43))
              (@RealTerm.eqLe aux7_32 aux7_29 aux7_41.2.1);
      let aux7_86 := aux7_31.2.2.2.2.2.2.1 aux7_85;
      let aux7_87 : ℝ := @Rules.L false aux7_34;
      let aux7_88 : ℝ := @Rules.L false aux7_87;
      let aux7_89 := show (((0 : ℝ)) : ℝ) < aux7_87 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤
          (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux7_27),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 2) from @RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2)
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
          from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from aux7_10.1)])), (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux7_87 from @Rules.compareLt false false false 64 0 1 aux7_34 @Rules.one_rule
          (show ((18446744073709551616 * 1) : ℝ) < aux7_34 from by linarith only [
          (show ((120892581961462917365760000 * 1) : ℝ) < aux7_34 from by linarith only [
          (show ((1208925819614629173657600 * 1) : ℝ) < aux7_33 from @chainSW (1208925819614629173657600 * 1) aux7_32 aux7_33
          (@chainSW (1208925819614629173657600 * 1) aux7_29 aux7_32 (show ((1208925819614629173657600 * 1) : ℝ) < aux7_29
          from by linarith only [(show ((18446744073709551616 * 1) : ℝ) < aux7_30 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux7_20 from @chainWW ((0 : ℝ)) (@Rules.L false 1) aux7_20 (@RealTerm.eqGe
          (@Rules.L false 1) ((0 : ℝ)) aux7_27) (@liftLe false 1 ((↑J : ℝ)) ((@Rules.nat_rules J).2
          (@RealTerm.notLe ((↑J : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le ((↑J : ℝ)) ((0 : ℝ))) aux7_29 ((0 : ℝ)) (@skipGuard
          (@RealTerm.le ((↑J : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux7_11) (@RealTerm.le aux7_29 ((0 : ℝ))) aux7_31.2.2.1
          (@RealTerm.weaken ((0 : ℝ)) aux7_11 aux7_39)) aux7_85))) @Rules.one_rule)),
          (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show ((2097152 * 1) : ℝ) < aux7_13
          from @chainWS (2097152 * 1) aux7_8 aux7_13 (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
          (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
          (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
          (show (aux7_30 : ℝ) = (aux7_20 + aux7_12) from aux7_86)]), (show ((65536 * aux7_30) : ℝ) < (aux7_29 + (1048576 * 1))
          from ((@Rules.log_rules false aux7_29).2).1 aux7_40)]) (@RealTerm.eqGe aux7_32 aux7_29 aux7_41.2.1))
          (@RealTerm.eqGe aux7_33 aux7_32 aux7_43)), (show (aux7_34 : ℝ) = (100 * aux7_33) from aux7_45)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))];
      let aux7_90 := ((@Rules.log_rules false aux7_87).2).1 (@RealTerm.weaken ((0 : ℝ)) aux7_87 aux7_89);
      let aux7_91 : ℝ := (↑D * Transcendence.Arith.Scl.Rules.L false (log (premise3 ^ 100)) : ℝ);
      let aux7_92 : ℝ := @Rules.L false aux7_91;
      let aux7_93 := @Rules.mul_rules false ((↑D : ℝ)) (@Rules.L false aux7_36);
      let aux7_94 := aux7_93.2.2.2.2.2.2.2.2.2.2.1 (aux7_93.1 (@RealTerm.notLe ((↑D : ℝ)) ((0 : ℝ)) (@revEq
          (@RealTerm.le ((↑D : ℝ)) ((0 : ℝ))) aux7_35 1 aux7_37.2.2.2.1 (show (1 : ℝ) < aux7_35 from by
          have normalize0 := (show (aux7_69 : ℝ) ≤ (aux7_76 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_82)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show (aux7_8 : ℝ) < aux7_11 from aux7_38), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2),
              (show (aux7_47 : ℝ) = (2 * aux7_11) from aux7_48.2.1), (show (aux7_49 : ℝ) = (@Rules.L false 2) from aux7_50),
              (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux7_8 from aux7_51),
              (show ((65536 * aux7_12) : ℝ) < (aux7_11 + (1048576 * 1)) from aux7_52),
              (show (aux7_54 : ℝ) = (aux7_33 + aux7_47) from aux7_59), (show (aux7_54 : ℝ) ≤ aux7_60 from aux7_61),
              (show ((65536 * aux7_62) : ℝ) < (aux7_35 + (1048576 * 1)) from ((@Rules.log_rules false aux7_35).2).1
              (aux7_37.1 aux7_46)), (show (aux7_60 : ℝ) = (aux7_63 + aux7_49) from aux7_66),
              (show (aux7_67 : ℝ) < aux7_69 from aux7_73), (show (aux7_67 : ℝ) = ((@Rules.L false c) + aux7_63) from aux7_74),
              (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show ((2097152 * 1) : ℝ) < aux7_13
              from @chainWS (2097152 * 1) aux7_8 aux7_13 (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [
              (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
              (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
              (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux7_76 : ℝ) ≤ (aux7_33 + aux7_62)
              from aux7_77), normalize0]))) aux7_89);
      let aux7_95 := @Rules.compareLe false false false 0 1 aux7_11 aux7_91 aux7_39 (show (aux7_11 : ℝ) ≤ (2 * aux7_91) from by
          have normalize0 := (show (aux7_69 : ℝ) ≤ (aux7_76 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_82)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show (aux7_8 : ℝ) < aux7_11 from aux7_38), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2),
              (show (aux7_47 : ℝ) = (2 * aux7_11) from aux7_48.2.1), (show (aux7_62 : ℝ) = aux7_91 from aux7_37.2.2.1),
              (show (aux7_49 : ℝ) = (@Rules.L false 2) from aux7_50), (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux7_8
              from aux7_51), (show ((65536 * aux7_12) : ℝ) < (aux7_11 + (1048576 * 1)) from aux7_52),
              (show (aux7_54 : ℝ) = (aux7_33 + aux7_47) from aux7_59), (show (aux7_54 : ℝ) ≤ aux7_60 from aux7_61),
              (show (aux7_60 : ℝ) = (aux7_63 + aux7_49) from aux7_66), (show (aux7_67 : ℝ) < aux7_69 from aux7_73),
              (show (aux7_67 : ℝ) = ((@Rules.L false c) + aux7_63) from aux7_74),
              (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show ((2097152 * 1) : ℝ) < aux7_13
              from @chainWS (2097152 * 1) aux7_8 aux7_13 (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [
              (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
              (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
              (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux7_76 : ℝ) ≤ (aux7_33 + aux7_62)
              from aux7_77), normalize0]);
      show False from by
          have normalize0 := (show (aux7_12 : ℝ) ≤ (aux7_92 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_95)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show ((1048576 * ((↑J : ℝ))) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 ((↑J : ℝ))
              (@Asym.envelopeLeft aux7_8 aux7_3 aux7_6 aux7_9)).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2), (show (aux7_8 : ℝ) < aux7_13 from aux7_17),
              (show ((1048576 * ((↑D : ℝ))) : ℝ) ≤ aux7_8 from aux7_19), (show ((65536 * aux7_20) : ℝ) < (((↑J : ℝ)) +
              (1048576 * 1)) from ((@Rules.log_rules false ((↑J : ℝ))).2).1 aux7_21),
              (show ((65536 * aux7_22) : ℝ) < (((↑D : ℝ)) + (1048576 * 1)) from aux7_23),
              (show ((65536 * aux7_13) : ℝ) < (aux7_12 + (1048576 * 1)) from aux7_26),
              (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show ((2097152 * 1) : ℝ) < aux7_13
              from @chainWS (2097152 * 1) aux7_8 aux7_13 (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [
              (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
              (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
              (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux7_30 : ℝ) = (aux7_20 + aux7_12) from aux7_86),
              (show ((65536 * aux7_88) : ℝ) < (aux7_87 + (1048576 * 1)) from aux7_90),
              (show (aux7_92 : ℝ) = (aux7_22 + aux7_88) from aux7_94), normalize0,
              (show (aux7_87 : ℝ) ≤ (aux7_30 + (7 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 7 aux7_34
              aux7_29 (@RealTerm.notLe aux7_34 ((0 : ℝ)) (@revEq (@RealTerm.le aux7_34 ((0 : ℝ))) aux7_35 ((0 : ℝ)) (@skipGuard
              (@RealTerm.le aux7_34 ((0 : ℝ))) (@RealTerm.lt ((0 : ℝ)) ((↑D : ℝ)))
              (@RealTerm.eq aux7_35 ((0 : ℝ))) (aux7_37.2.2.2.2 aux7_46) (@RealTerm.notLe ((↑D : ℝ)) ((0 : ℝ)) (@revEq
              (@RealTerm.le ((↑D : ℝ)) ((0 : ℝ))) aux7_35 1 aux7_37.2.2.2.1 (show (1 : ℝ) < aux7_35 from by
              have normalize0 := (show (aux7_69 : ℝ) ≤ (aux7_76 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_82)
              simp only [Nat.cast_one] at normalize0
              linarith only [(show (aux7_8 : ℝ) < aux7_11 from aux7_38), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2),
                  (show (aux7_47 : ℝ) = (2 * aux7_11) from aux7_48.2.1), (show (aux7_49 : ℝ) = (@Rules.L false 2) from aux7_50),
                  (show ((1048576 * (-(@Rules.L false c))) : ℝ) ≤ aux7_8 from aux7_51),
                  (show ((65536 * aux7_12) : ℝ) < (aux7_11 + (1048576 * 1)) from aux7_52),
                  (show (aux7_54 : ℝ) = (aux7_33 + aux7_47) from aux7_59), (show (aux7_54 : ℝ) ≤ aux7_60 from aux7_61),
                  (show ((65536 * aux7_62) : ℝ) < (aux7_35 + (1048576 * 1))
                  from ((@Rules.log_rules false aux7_35).2).1 (aux7_37.1 aux7_46)),
                  (show (aux7_60 : ℝ) = (aux7_63 + aux7_49) from aux7_66), (show (aux7_67 : ℝ) < aux7_69 from aux7_73),
                  (show (aux7_67 : ℝ) = ((@Rules.L false c) + aux7_63) from aux7_74),
                  (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1)
                  (@revLe (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 *
                  (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25)
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27),
                  (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28),
                  (show ((2097152 * 1) : ℝ) < aux7_13 from @chainWS (2097152 * 1) aux7_8 aux7_13
                  (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [(show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1)
                  (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
                  (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
                  (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux7_76 : ℝ) ≤ (aux7_33 + aux7_62)
                  from aux7_77), normalize0])))) (@RealTerm.notLe aux7_35 ((0 : ℝ)) (@revLe
                  (@RealTerm.le aux7_35 ((0 : ℝ))) aux7_75 ((0 : ℝ)) (aux7_83.2.1 (@RealTerm.weaken ((0 : ℝ)) premise3 aux7_57))
                  (@RealTerm.notLe aux7_75 ((0 : ℝ)) (@revEq (@RealTerm.le aux7_75 ((0 : ℝ))) aux7_76 ((0 : ℝ)) (@skipGuard
                  (@RealTerm.le aux7_75 ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux7_75)
                  (@RealTerm.eq aux7_76 ((0 : ℝ))) ((@Rules.log_rules false aux7_75).1) aux7_84)
                  (show (((0 : ℝ)) : ℝ) < aux7_76 from by linarith only [(show ((2173 * 1) : ℝ) < (50 * aux7_76) from by
              have normalize0 := (show (aux7_69 : ℝ) ≤ (aux7_76 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_82)
              simp only [Nat.cast_one] at normalize0
              linarith only [(show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28),
                  (show ((1104 * 1) : ℝ) < (25 * aux7_69) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤
                  (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux7_27),
                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux7_10.1),
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux7_69
                  from @Rules.compareLt false false false 64 0 1 aux7_68 @Rules.one_rule
                  (show ((18446744073709551616 * 1) : ℝ) < aux7_68 from by linarith only [
                  (show ((24178516392292583473151993 * 1) : ℝ) < (5 * aux7_68) from by linarith only [
                  (show (((0 : ℝ)) : ℝ) ≤ aux7_75 from aux7_84), (show ((24178516392292583473151993 * 1) : ℝ) < (5 * aux7_79)
                  from by linarith only [(show ((24178516392292583473151993 * 1) : ℝ) < (10 * aux7_63) from by linarith only [
                  (show ((10 * aux7_49) : ℝ) < (7 * 1) from by linarith only [(show ((10 *
                  (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28), (show (aux7_49 : ℝ) = (@Rules.L false 2) from aux7_50)]),
                  (show ((2417851639229258347315200 * 1) : ℝ) < aux7_60 from @chainSW
                  (2417851639229258347315200 * 1) aux7_54 aux7_60 (show ((2417851639229258347315200 * 1) : ℝ) < aux7_54
                  from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux7_33 from aux7_44),
                  (show ((2417851639229258347315200 * 1) : ℝ) < aux7_47 from by linarith only [
                  (show ((1208925819614629173657600 * 1) : ℝ) < aux7_11 from by linarith only [
                  (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1)
                  (@revLe (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 *
                  (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25)
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27),
                  (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28),
                  (show ((2097152 * 1) : ℝ) < aux7_13 from @chainWS (2097152 * 1) aux7_8 aux7_13
                  (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [(show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1)
                  (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
                  (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
                  (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((65536 * aux7_12) : ℝ) < (aux7_11 +
                  (1048576 * 1)) from aux7_52)]), (show (aux7_47 : ℝ) = (2 * aux7_11) from aux7_48.2.1)]),
                  (show (aux7_54 : ℝ) = (aux7_33 + aux7_47) from aux7_59)]) aux7_61),
                  (show (aux7_60 : ℝ) = (aux7_63 + aux7_49) from aux7_66)]), (show (aux7_79 : ℝ) = (2 * aux7_63) from aux7_81)]),
                  (show (aux7_68 : ℝ) = (aux7_75 + aux7_79) from aux7_80)]),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]), normalize0]),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))))))) (show (aux7_34 : ℝ) ≤ (128 * aux7_29) from by
              have normalize0 := (show (aux7_12 : ℝ) ≤ (aux7_92 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux7_95)
              simp only [Nat.cast_one] at normalize0
              linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux7_10.2), (show (aux7_33 : ℝ) = aux7_32 from aux7_43),
                  (show (aux7_8 : ℝ) < aux7_13 from aux7_17), (show (aux7_32 : ℝ) = aux7_29 from aux7_41.2.1),
                  (show (aux7_34 : ℝ) = (100 * aux7_33) from aux7_45), (show ((1048576 * ((↑D : ℝ))) : ℝ) ≤ aux7_8 from aux7_19),
                  (show ((65536 * aux7_22) : ℝ) < (((↑D : ℝ)) + (1048576 * 1)) from aux7_23),
                  (show ((65536 * aux7_13) : ℝ) < (aux7_12 + (1048576 * 1)) from aux7_26),
                  (show ((65536 * aux7_87) : ℝ) < (aux7_34 + (1048576 * 1)) from ((@Rules.log_rules false aux7_34).2).1 aux7_46),
                  (show ((18446744073709551616 * 1) : ℝ) < aux7_12 from @RealTerm.notLe aux7_12 (18446744073709551616 * 1)
                  (@revLe (@RealTerm.le aux7_12 (18446744073709551616 * 1)) aux7_13 ((@Rules.L false 1) + (64 *
                  (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux7_12 1 aux7_25)
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux7_13 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux7_27),
                  (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux7_28),
                  (show ((2097152 * 1) : ℝ) < aux7_13 from @chainWS (2097152 * 1) aux7_8 aux7_13
                  (show ((2097152 * 1) : ℝ) ≤ aux7_8 from by linarith only [(show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1)
                  (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
                  (show ((1048576 * 2) : ℝ) ≤ aux7_8 from (@Asym.costSpecs aux7_8 1048576 2
                  (@Asym.envelopeRight aux7_8 aux7_0 aux7_1 aux7_24)).1)]) aux7_17),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((65536 * aux7_88) : ℝ) < (aux7_87 +
                  (1048576 * 1)) from aux7_90), (show (aux7_92 : ℝ) = (aux7_22 + aux7_88) from aux7_94), normalize0]))])))

/- At large scales the accumulator growth schedule can afford each digit. -/
lemma eventually_fits (D : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, Fits Q D s := by
  filter_upwards [
    Scale.tendsto_b_real.eventually (initial_estimate Q.c_pos (2 * Q.C + log 2)),
    Scale.tendsto_b_real.eventually (low_polylog D sa.J Q.c_pos),
    Scale.tendsto_m.eventually (high_polylog D Q.c_pos)] with s hi hl hh
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    rw [outputWidth, add_assoc, Scale.N]
    push_cast
    exact hi _ (by exact_mod_cast s.b_le_m)
  intro d
  apply add_exp_le d.lt
  rw [add_assoc, ← le_sub_iff_add_le', add_sub_right_comm, ← sub_mul, mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [ite_eq_left hd, d.R_low hd]
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    apply hl _ _ (by exact_mod_cast s.m_eq)
    have : 2 * (d.j : ℝ) < s.N := by exact_mod_cast hd
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Scale.N]
    linarith
  · rw [ite_eq_right hd, one_mul, Digit.R, d.r_high hd]
    exact hh _ (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast d.lt)

lemma eventually_outputWidth_le {C : ℝ} (h : Q.c < C) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + C * √(log m) := by
  simp only [outputWidth, add_mul, add_assoc, add_le_add_iff_left]
  exact (let aux0_0 := @Internal.Event.empty ℕ atTop;
      let aux0_1 := @Internal.Event.merge ℕ atTop aux0_0 aux0_0;
      let aux0_2 := @Internal.Event.merge ℕ atTop aux0_1 aux0_1;
      @Internal.enter ℕ atTop (fun premise1 => ↑⌊√(log ↑premise1)⌋₊ * Q.c + (2 * Q.C + log 2) ≤ C * √(log ↑premise1))
          (@Internal.Event.merge ℕ atTop aux0_0 (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop
          (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop (@Internal.Event.mk ℕ atTop
          (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))
          (@Asym.envelope (@Asym.costOf 1048576 (2 * Q.C + log 2)) (@Asym.costOf 1048576
          (@Rules.L false (C - Q.c))))) 3 ((↑premise1 : ℝ))) (@Asym.natTop false (@Asym.envelope (@Asym.envelope
          (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (2 * Q.C + log 2))
          (@Asym.costOf 1048576 (@Rules.L false (C - Q.c))))) 3 ℕ atTop (fun premise1 => premise1)
          (@Asym.idTendsto ℕ atTop))) aux0_0) aux0_1) aux0_2) (@Internal.Event.merge ℕ atTop aux0_2 aux0_2)))
          (fun premise1 => fun premise2 => Classical.byContradiction (fun premise3
          => let aux3_0 : ℝ := (↑⌊√(log ↑premise1)⌋₊ * Q.c : ℝ);
      let aux3_1 : ℝ := (√(log ↑premise1) * Q.c : ℝ);
      let aux3_2 : ℝ := (↑⌊√(log ↑premise1)⌋₊ : ℝ);
      let aux3_3 : ℝ := (√(log ↑premise1) : ℝ);
      let aux3_4 : ℝ := (Q.c * (↑⌊√(log ↑premise1)⌋₊ * 1) : ℝ);
      let aux3_5 : ℝ := (↑⌊√(log ↑premise1)⌋₊ * 1 : ℝ);
      let aux3_6 := @Monomial.Proof.single Q.c;
      let aux3_7 := @Monomial.Proof.single aux3_2;
      let aux3_8 : ℝ := (Q.c * (√(log ↑premise1) * 1) : ℝ);
      let aux3_9 : ℝ := (√(log ↑premise1) * 1 : ℝ);
      let aux3_10 := @Monomial.Proof.single aux3_3;
      let aux3_11 := @Monomial.Proof.left aux3_9;
      let aux3_12 := @Monomial.Proof.right aux3_9;
      let aux3_13 : ℝ := (max (√(log ↑premise1)) 0 : ℝ);
      let aux3_14 : ℝ := (max 0 (log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux3_15 : ℝ := (max 0 (log ↑premise1) : ℝ);
      let aux3_16 := @Rules.rpow_rules false aux3_15 (1 / 2);
      let aux3_17 : ℝ := (log ↑premise1 : ℝ);
      let aux3_18 := @Rules.max_rules 0 aux3_17;
      let aux3_19 := @Rules.sqrt_rule aux3_17;
      let aux3_20 := @chainWW ((0 : ℝ)) aux3_14 aux3_3 (aux3_16.1 aux3_18.1) (@RealTerm.eqGe aux3_3 aux3_14 aux3_19);
      let aux3_21 := @Rules.log_two_false.2;
      let aux3_22 : ℝ := (C * √(log ↑premise1) : ℝ);
      let aux3_23 : ℝ := (↑⌊√(log ↑premise1)⌋₊ * Q.c + (2 * Q.C + log 2) : ℝ);
      let aux3_24 : ℝ := @Asym.costOf 1048576 1;
      let aux3_25 : ℝ := @Asym.costOf 1048576 2;
      let aux3_26 : ℝ := @Asym.envelope aux3_24 aux3_25;
      let aux3_27 : ℝ := @Asym.costOf 1048576 (2 * Q.C + log 2);
      let aux3_28 : ℝ := @Rules.L false (C - Q.c);
      let aux3_29 : ℝ := @Asym.costOf 1048576 aux3_28;
      let aux3_30 : ℝ := @Asym.envelope aux3_27 aux3_29;
      let aux3_31 : ℝ := @Asym.envelope aux3_26 aux3_30;
      let aux3_32 : ℝ := @Rules.L false ((↑premise1 : ℝ));
      let aux3_33 : ℝ := @Rules.L false aux3_32;
      let aux3_34 : ℝ := @Rules.L false aux3_33;
      let aux3_35 := @Asym.wideTail false aux3_31 2 ((↑premise1 : ℝ)) (@Internal.here ℕ atTop (fun premise4 => @Asym.Wide false
          (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope
          (@Asym.costOf 1048576 (2 * Q.C + log 2)) (@Asym.costOf 1048576 (@Rules.L false (C - Q.c))))) 3 ((↑premise4 : ℝ)))
          (@Asym.natTop false aux3_31 3 ℕ atTop (fun premise4 => premise4) (@Asym.idTendsto ℕ atTop)) premise1
          premise2.1.2.1.1.1.1);
      let aux3_36 := @Asym.wideTail false aux3_31 1 aux3_32 aux3_35;
      let aux3_37 := @Asym.wideHead false aux3_31 0 aux3_34 (@Asym.wideTail false aux3_31 0 aux3_33 aux3_36);
      let aux3_38 : ℝ := @Rules.L false aux3_14;
      let aux3_39 : ℝ := @Rules.L false aux3_3;
      let aux3_40 : ℝ := (√(log ↑premise1) * (C - Q.c) : ℝ);
      let aux3_41 : ℝ := (C * (√(log ↑premise1) * 1) : ℝ);
      let aux3_42 := @Monomial.Proof.single C;
      let aux3_43 : ℝ := @Rules.Scale.K false 2 1;
      let aux3_44 := @Rules.Scale.K2 false;
      let aux3_45 : ℝ := @Rules.Scale.K false 1 2;
      let aux3_46 := @Rules.Scale.Kinv false 2;
      let aux3_47 := @Asym.envelopeRight aux3_31 aux3_26 aux3_30 (@RealTerm.reflex aux3_31);
      let aux3_48 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 (log ↑premise1)) : ℝ);
      let aux3_49 : ℝ := @Rules.L false aux3_15;
      let aux3_50 : ℝ := @Rules.L false aux3_49;
      let aux3_51 := @Asym.envelopeLeft aux3_31 aux3_26 aux3_30 (@RealTerm.reflex aux3_31);
      let aux3_52 := @chainWS ((0 : ℝ)) aux3_31 aux3_32 (@RealTerm.weaken ((0 : ℝ)) aux3_31
          (show (((0 : ℝ)) : ℝ) < aux3_31 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_31 from (@Asym.costSpecs aux3_31 1048576 1
          (@Asym.envelopeLeft aux3_31 aux3_24 aux3_25 aux3_51)).1)])) (@Asym.wideHead false aux3_31 2 aux3_32 aux3_35);
      let aux3_53 := @Rules.compareEq false aux3_49 aux3_33 (@Rules.compareEq false aux3_15 aux3_32 (aux3_18.2.2.1
          (@RealTerm.weaken ((0 : ℝ)) aux3_32 aux3_52)));
      let aux3_54 : ℝ := @Rules.L false aux3_48;
      let aux3_55 := @Rules.Scale.left (1 / 2) aux3_49 false 1 2 (@Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one
          (@Rules.Scale.nat 2));
      let aux3_56 := @chainSW ((0 : ℝ)) aux3_33 aux3_49 (@chainWS ((0 : ℝ)) aux3_31 aux3_33
          (@RealTerm.weaken ((0 : ℝ)) aux3_31 (show (((0 : ℝ)) : ℝ) < aux3_31 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_31 from
          (@Asym.costSpecs aux3_31 1048576 1 (@Asym.envelopeLeft aux3_31 aux3_24 aux3_25 aux3_51)).1)]))
          (@Asym.wideHead false aux3_31 1 aux3_33 aux3_36)) (@liftLe false aux3_32 aux3_15 aux3_18.2.1 aux3_52);
      let aux3_57 := (@Rules.Scale.lift false aux3_48 aux3_49 false 1 2 aux3_55 rfl).1 aux3_56;
      let aux3_58 : ℝ := @Rules.L false aux3_40;
      let aux3_59 := @Rules.mul_rules false aux3_3 (C - Q.c);
      let aux3_60 := @Monomial.Proof.grew Q.c C h;
      let aux3_61 := show (((0 : ℝ)) : ℝ) < aux3_48 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_49 from aux3_56),
          (show ((2 * aux3_48) : ℝ) = aux3_49 from @Rules.Scale.linear aux3_48 aux3_49 false 1 1 aux3_55)];
      let aux3_62 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_21)];
      show False from by linarith only [(show (aux3_0 : ℝ) ≤ aux3_1 from @Project.posLe Q.c aux3_2 aux3_3 aux3_0 aux3_1
          (@Monomial.Proof.join ((Q.c * ↑⌊√(log ↑premise1)⌋₊ : ℝ)) aux3_0 aux3_4
          (@Monomial.Proof.merge Q.c aux3_2 (Q.c * 1) aux3_5 aux3_4 aux3_6 aux3_7 (@Monomial.Proof.takeL Q.c 1 aux3_5 aux3_5
          (@Monomial.Proof.left aux3_5))) (@Monomial.Proof.merge aux3_2 Q.c aux3_5 (Q.c * 1) aux3_4 aux3_7 aux3_6
          (@Monomial.Proof.takeR Q.c aux3_5 1 aux3_5 (@Monomial.Proof.right aux3_5))))
          (@Monomial.Proof.join ((Q.c * √(log ↑premise1) : ℝ)) aux3_1 aux3_8
          (@Monomial.Proof.merge Q.c aux3_3 (Q.c * 1) aux3_9 aux3_8 aux3_6 aux3_10
          (@Monomial.Proof.takeL Q.c 1 aux3_9 aux3_9 aux3_11)) (@Monomial.Proof.merge aux3_3 Q.c aux3_9
          (Q.c * 1) aux3_8 aux3_10 aux3_6 (@Monomial.Proof.takeR Q.c aux3_9 1 aux3_9 aux3_12))) (DigitPrime.c_pos Q)
          (show (aux3_2 : ℝ) ≤ aux3_3 from by linarith only [(show (aux3_13 : ℝ) = aux3_3
          from (((@Rules.max_rules aux3_3 0).2).2).2 aux3_20), (show (aux3_2 : ℝ) ≤ aux3_13 from (@Rules.nat_floor aux3_3).1)])),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_21),
          (show (aux3_22 : ℝ) < aux3_23 from @Asym.realNLe aux3_23 aux3_22 premise3), (show (aux3_31 : ℝ) < aux3_34 from aux3_37),
          (show (aux3_23 : ℝ) = (aux3_0 + (2 * Q.C + log 2)) from @Rules.add_rule aux3_0 (2 * Q.C + log 2)),
          (show (aux3_39 : ℝ) = aux3_38 from @Rules.compareEq false aux3_3 aux3_14 aux3_19),
          (show (aux3_22 : ℝ) = (aux3_1 + aux3_40) from @Monomial.Proof.gapR aux3_3 Q.c C aux3_1 aux3_22
          (@Monomial.Proof.rfl' aux3_1) (@Monomial.Proof.join ((√(log ↑premise1) * C : ℝ)) aux3_22 aux3_41
          (@Monomial.Proof.merge aux3_3 C aux3_9 (C * 1) aux3_41 aux3_10 aux3_42
          (@Monomial.Proof.takeR C aux3_9 1 aux3_9 aux3_12)) (@Monomial.Proof.merge C aux3_3
          (C * 1) aux3_9 aux3_41 aux3_42 aux3_10 (@Monomial.Proof.takeL C 1 aux3_9 aux3_9 aux3_11)))),
          (show (aux3_43 : ℝ) = (@Rules.L false 2) from aux3_44), (show (aux3_45 : ℝ) = -aux3_43 from aux3_46),
          (show ((1048576 * (2 * Q.C + log 2)) : ℝ) ≤ aux3_31 from (@Asym.costSpecs aux3_31 1048576 (2 * Q.C + log 2)
          (@Asym.envelopeLeft aux3_31 aux3_27 aux3_29 aux3_47)).1), (show ((1048576 * -aux3_28) : ℝ) ≤ aux3_31 from
          (@Asym.costSpecs aux3_31 1048576 aux3_28 (@Asym.envelopeRight aux3_31 aux3_27 aux3_29 aux3_47)).2),
          (show (aux3_38 : ℝ) = aux3_48 from aux3_16.2.2.1 aux3_18.1), (show (aux3_50 : ℝ) = aux3_34 from aux3_53),
          (show (aux3_54 : ℝ) = (aux3_50 + aux3_45) from aux3_57), (show (aux3_58 : ℝ) = (aux3_39 + aux3_28)
          from aux3_59.2.2.2.2.2.2.2.2.2.2.1 (aux3_59.1 (@chainSW ((0 : ℝ)) aux3_14 aux3_3 (aux3_16.2.1
          (@chainSW ((0 : ℝ)) aux3_32 aux3_15 aux3_52 aux3_18.2.1)) (@RealTerm.eqGe aux3_3 aux3_14 aux3_19)) aux3_60)),
          (show ((65536 * aux3_58) : ℝ) < (aux3_40 + (1048576 * 1)) from ((@Rules.log_rules false aux3_40).2).1
          (aux3_59.2.2.2.2.1 aux3_20 (@RealTerm.weaken ((0 : ℝ)) (C - Q.c) aux3_60))),
          (show ((65536 * aux3_54) : ℝ) < (aux3_48 + (1048576 * 1)) from ((@Rules.log_rules false aux3_48).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_48 aux3_61)), (show ((18446744073709551616 * 1) : ℝ) < aux3_48
          from @RealTerm.notLe aux3_48 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux3_48
          (18446744073709551616 * 1)) aux3_54 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux3_48 1 aux3_61) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux3_54 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_62), (show ((20971513 * 1) : ℝ) < (10 * aux3_54)
          from by linarith only [(show ((2097152 * 1) : ℝ) < aux3_50 from @chainSW (2097152 * 1) aux3_34 aux3_50
          (@chainWS (2097152 * 1) aux3_31 aux3_34 (show ((2097152 * 1) : ℝ) ≤ aux3_31 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
          (show ((1048576 * 2) : ℝ) ≤ aux3_31 from (@Asym.costSpecs aux3_31 1048576 2
          (@Asym.envelopeRight aux3_31 aux3_24 aux3_25 aux3_51)).1)]) aux3_37) (@RealTerm.eqGe aux3_50 aux3_34 aux3_53)),
          (show ((-(7 * 1)) : ℝ) < (10 * aux3_45) from by linarith only [(show ((10 * aux3_43) : ℝ) < (7 * 1)
          from by linarith only [(show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_62),
          (show (aux3_43 : ℝ) = (@Rules.L false 2) from aux3_44)]), (show (aux3_45 : ℝ) = -aux3_43 from aux3_46)]),
          (show (aux3_54 : ℝ) = (aux3_50 + aux3_45) from aux3_57)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))])))

/- Extra digits pay for the final carry (and any bounded losses). -/
lemma eventually_extra_dominates (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * slack m ≤ v * extra m := by
  exact (let aux0_0 := @Internal.Event.empty ℕ atTop;
      let aux0_1 := @Internal.Event.merge ℕ atTop aux0_0 aux0_0;
      let aux0_2 := @Internal.Event.merge ℕ atTop aux0_1 aux0_1;
      @Internal.enter ℕ atTop (fun premise1 => r + t * √√(log ↑premise1) ≤ v * ↑⌊√(log ↑premise1)⌋₊)
          (@Internal.Event.merge ℕ atTop aux0_0 (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop
          (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop (@Internal.Event.mk ℕ atTop
          (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))
          (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false v)) (@Asym.envelope (@Asym.costOf 1048576 r)
          (@Asym.costOf 1048576 (@Rules.L false t))))) 3 ((↑premise1 : ℝ))) (@Asym.natTop false (@Asym.envelope (@Asym.envelope
          (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false v))
          (@Asym.envelope (@Asym.costOf 1048576 r) (@Asym.costOf 1048576 (@Rules.L false t))))) 3 ℕ atTop
          (fun premise1 => premise1) (@Asym.idTendsto ℕ atTop))) aux0_0) aux0_1) aux0_2)
          (@Internal.Event.merge ℕ atTop aux0_2 aux0_2))) (fun premise1 => fun premise2 => Classical.byContradiction
          (fun premise3 => let aux3_0 : ℝ := @Asym.costOf 1048576 1;
      let aux3_1 : ℝ := @Asym.costOf 1048576 2;
      let aux3_2 : ℝ := @Asym.envelope aux3_0 aux3_1;
      let aux3_3 : ℝ := @Asym.costOf 1048576 (@Rules.L false v);
      let aux3_4 : ℝ := @Asym.costOf 1048576 r;
      let aux3_5 : ℝ := @Asym.costOf 1048576 (@Rules.L false t);
      let aux3_6 : ℝ := @Asym.envelope aux3_4 aux3_5;
      let aux3_7 : ℝ := @Asym.envelope aux3_3 aux3_6;
      let aux3_8 : ℝ := @Asym.envelope aux3_2 aux3_7;
      let aux3_9 := @Asym.envelopeRight aux3_8 aux3_2 aux3_7 (@RealTerm.reflex aux3_8);
      let aux3_10 := @Asym.envelopeRight aux3_8 aux3_3 aux3_6 aux3_9;
      let aux3_11 := @Rules.log_two_false.2;
      let aux3_12 : ℝ := @Rules.L false ((↑premise1 : ℝ));
      let aux3_13 : ℝ := @Rules.L false aux3_12;
      let aux3_14 : ℝ := @Rules.L false aux3_13;
      let aux3_15 := @Asym.wideTail false aux3_8 2 ((↑premise1 : ℝ)) (@Internal.here ℕ atTop (fun premise4 => @Asym.Wide false
          (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope
          (@Asym.costOf 1048576 (@Rules.L false v)) (@Asym.envelope (@Asym.costOf 1048576 r) (@Asym.costOf 1048576
          (@Rules.L false t))))) 3 ((↑premise4 : ℝ))) (@Asym.natTop false aux3_8 3 ℕ atTop (fun premise4 => premise4)
          (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.1);
      let aux3_16 := @Asym.wideTail false aux3_8 1 aux3_12 aux3_15;
      let aux3_17 := @Asym.wideHead false aux3_8 0 aux3_14 (@Asym.wideTail false aux3_8 0 aux3_13 aux3_16);
      let aux3_18 : ℝ := (max 0 (log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux3_19 : ℝ := @Rules.L false aux3_18;
      let aux3_20 : ℝ := (√(log ↑premise1) : ℝ);
      let aux3_21 : ℝ := @Rules.L false aux3_20;
      let aux3_22 : ℝ := (log ↑premise1 : ℝ);
      let aux3_23 := @Rules.sqrt_rule aux3_22;
      let aux3_24 := @Rules.compareEq false aux3_20 aux3_18 aux3_23;
      let aux3_25 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 √(log ↑premise1)) : ℝ);
      let aux3_26 : ℝ := (max 0 √(log ↑premise1) : ℝ);
      let aux3_27 : ℝ := @Rules.L false aux3_26;
      let aux3_28 := @Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one (@Rules.Scale.nat 2);
      let aux3_29 := @Rules.Scale.left (1 / 2) aux3_27 false 1 2 aux3_28;
      let aux3_30 := @Rules.Scale.linear aux3_25 aux3_27 false 1 1 aux3_29;
      let aux3_31 : ℝ := @Rules.Scale.K false 2 1;
      let aux3_32 : ℝ := @Rules.Scale.K false 1 2;
      let aux3_33 := @Rules.Scale.Kinv false 2;
      let aux3_34 := @Rules.Scale.K2 false;
      let aux3_35 := (@Asym.costSpecs aux3_8 1048576 (@Rules.L false v) (@Asym.envelopeLeft aux3_8 aux3_3 aux3_6 aux3_9)).2;
      let aux3_36 : ℝ := (max 0 √(log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux3_37 : ℝ := @Rules.L false aux3_36;
      let aux3_38 := @Rules.rpow_rules false aux3_26 (1 / 2);
      let aux3_39 := @Rules.max_rules 0 aux3_20;
      let aux3_40 := aux3_38.2.2.1 aux3_39.1;
      let aux3_41 : ℝ := (max 0 (log ↑premise1) : ℝ);
      let aux3_42 : ℝ := @Rules.L false aux3_41;
      let aux3_43 : ℝ := @Rules.L false aux3_42;
      let aux3_44 := @Rules.max_rules 0 aux3_22;
      let aux3_45 := @Asym.envelopeLeft aux3_8 aux3_2 aux3_7 (@RealTerm.reflex aux3_8);
      let aux3_46 := @chainWS ((0 : ℝ)) aux3_8 aux3_12 (@RealTerm.weaken ((0 : ℝ)) aux3_8
          (show (((0 : ℝ)) : ℝ) < aux3_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 1
          (@Asym.envelopeLeft aux3_8 aux3_0 aux3_1 aux3_45)).1)])) (@Asym.wideHead false aux3_8 2 aux3_12 aux3_15);
      let aux3_47 := @Rules.compareEq false aux3_42 aux3_13 (@Rules.compareEq false aux3_41 aux3_12 (aux3_44.2.2.1
          (@RealTerm.weaken ((0 : ℝ)) aux3_12 aux3_46)));
      let aux3_48 := @Rules.rpow_rules false aux3_41 (1 / 2);
      let aux3_49 := aux3_48.1 aux3_44.1;
      let aux3_50 := @Rules.compareEq false aux3_26 aux3_18 (@eqComp aux3_26 aux3_20 aux3_18 (aux3_39.2.2.1
          (@chainWW ((0 : ℝ)) aux3_18 aux3_20 aux3_49 (@RealTerm.eqGe aux3_20 aux3_18 aux3_23))) aux3_23);
      let aux3_51 : ℝ := (1 / 2 * Transcendence.Arith.Scl.Rules.L false (max 0 (log ↑premise1)) : ℝ);
      let aux3_52 : ℝ := @Rules.L false aux3_51;
      let aux3_53 : ℝ := @Rules.L false aux3_27;
      let aux3_54 := aux3_48.2.2.1 aux3_44.1;
      let aux3_55 := @Rules.compareEq false aux3_27 aux3_51 (@eqComp aux3_27 aux3_19 aux3_51 aux3_50 aux3_54);
      let aux3_56 := @Rules.Scale.left (1 / 2) aux3_42 false 1 2 aux3_28;
      let aux3_57 := @chainSW ((0 : ℝ)) aux3_13 aux3_42 (@chainWS ((0 : ℝ)) aux3_8 aux3_13 (@RealTerm.weaken ((0 : ℝ)) aux3_8
          (show (((0 : ℝ)) : ℝ) < aux3_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 1
          (@Asym.envelopeLeft aux3_8 aux3_0 aux3_1 aux3_45)).1)])) (@Asym.wideHead false aux3_8 1 aux3_13 aux3_16))
          (@liftLe false aux3_12 aux3_41 aux3_44.2.1 aux3_46);
      let aux3_58 := (@Rules.Scale.lift false aux3_51 aux3_42 false 1 2 aux3_56 rfl).1 aux3_57;
      let aux3_59 : ℝ := @Rules.L false aux3_25;
      let aux3_60 := show (((0 : ℝ)) : ℝ) < aux3_51 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_42 from aux3_57),
          (show ((2 * aux3_51) : ℝ) = aux3_42 from @Rules.Scale.linear aux3_51 aux3_42 false 1 1 aux3_56)];
      let aux3_61 := @chainSW ((0 : ℝ)) aux3_19 aux3_27 (@chainSW ((0 : ℝ)) aux3_51 aux3_19 aux3_60
          (@RealTerm.eqGe aux3_19 aux3_51 aux3_54)) (@RealTerm.eqGe aux3_27 aux3_19 aux3_50);
      let aux3_62 := (@Rules.Scale.lift false aux3_25 aux3_27 false 1 2 aux3_29 rfl).1 aux3_61;
      let aux3_63 := show (((0 : ℝ)) : ℝ) < aux3_25 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_27 from aux3_61),
          (show ((2 * aux3_25) : ℝ) = aux3_27 from aux3_30)];
      let aux3_64 := ((@Rules.log_rules false aux3_25).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_25 aux3_63);
      let aux3_65 : ℝ := (↑⌊√(log ↑premise1)⌋₊ : ℝ);
      let aux3_66 : ℝ := @Rules.L false aux3_65;
      let aux3_67 : ℝ := (v * ↑⌊√(log ↑premise1)⌋₊ : ℝ);
      let aux3_68 : ℝ := @Rules.L false aux3_67;
      let aux3_69 := @Rules.mul_rules false v aux3_65;
      let aux3_70 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_11)];
      let aux3_71 := show ((-(7 * 1)) : ℝ) < (10 * aux3_32) from by linarith only [
          (show ((10 * aux3_31) : ℝ) < (7 * 1) from by linarith only [(show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_70), (show (aux3_31 : ℝ) = (@Rules.L false 2) from aux3_34)]),
          (show (aux3_32 : ℝ) = -aux3_31 from aux3_33)];
      let aux3_72 := show ((20971513 * 1) : ℝ) < (10 * aux3_52) from by linarith only [
          (show ((2097152 * 1) : ℝ) < aux3_43 from @chainSW (2097152 * 1) aux3_14 aux3_43
          (@chainWS (2097152 * 1) aux3_8 aux3_14 (show ((2097152 * 1) : ℝ) ≤ aux3_8 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
          (show ((1048576 * 2) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 2
          (@Asym.envelopeRight aux3_8 aux3_0 aux3_1 aux3_45)).1)]) aux3_17) (@RealTerm.eqGe aux3_43 aux3_14 aux3_47)),
          (show ((-(7 * 1)) : ℝ) < (10 * aux3_32) from aux3_71), (show (aux3_52 : ℝ) = (aux3_43 + aux3_32) from aux3_58)];
      let aux3_73 := (@Rules.nat_floor aux3_20).2;
      let aux3_74 := show (((0 : ℝ)) : ℝ) < aux3_65 from by linarith only [(show ((45035637638692859 * 1) : ℝ) < (5 * aux3_65)
          from by linarith only [(show ((45035637638692864 * 1) : ℝ) < (5 * aux3_20) from by linarith only [
          (show ((45035637638692864 * 1) : ℝ) < (5 * aux3_18) from by linarith only [
          (show ((687189295104 * 1) : ℝ) < (5 * aux3_19) from by linarith only [(show ((687189295104 * 1) : ℝ) < (5 * aux3_51)
          from by linarith only [(show ((20971513 * 1) : ℝ) < (10 * aux3_52) from aux3_72),
          (show ((65536 * aux3_52) : ℝ) < (aux3_51 + (1048576 * 1)) from ((@Rules.log_rules false aux3_51).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_51 aux3_60))]), (show (aux3_19 : ℝ) = aux3_51 from aux3_54)]),
          (show ((65536 * aux3_19) : ℝ) < (aux3_18 + (1048576 * 1)) from ((@Rules.log_rules false aux3_18).2).1 aux3_49)]),
          (show (aux3_20 : ℝ) = aux3_18 from aux3_23)]), (show (aux3_20 : ℝ) < (aux3_65 + 1) from aux3_73)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)];
      let aux3_75 := aux3_69.1 hv aux3_74;
      let aux3_76 := aux3_69.2.2.2.2.2.2.2.2.2.2.1 aux3_75;
      let aux3_77 := @Rules.nat_rules (⌊√(log ↑premise1)⌋₊);
      let aux3_78 := @Rules.compareLt false false false 0 1 aux3_20 aux3_65 (@chainSW ((0 : ℝ)) aux3_18 aux3_20 (aux3_48.2.1
          (@chainSW ((0 : ℝ)) aux3_12 aux3_41 aux3_46 aux3_44.2.1)) (@RealTerm.eqGe aux3_20 aux3_18 aux3_23))
          (show (aux3_20 : ℝ) < (2 * aux3_65) from by linarith only [(show (aux3_20 : ℝ) < (aux3_65 + 1) from aux3_73),
          (show (1 : ℝ) ≤ aux3_65 from aux3_77.2 aux3_74)]);
      let aux3_79 : ℝ := (t * max 0 √(log ↑premise1) ^ (1 / 2 : ℝ) : ℝ);
      let aux3_80 : ℝ := @Rules.L false aux3_79;
      let aux3_81 : ℝ := (r + t * √√(log ↑premise1) : ℝ);
      let aux3_82 := @Asym.realNLe aux3_81 aux3_67 premise3;
      let aux3_83 : ℝ := (t * √√(log ↑premise1) : ℝ);
      let aux3_84 : ℝ := @Rules.L false aux3_81;
      show False from by
          have normalize0 := (show (aux3_21 : ℝ) < (aux3_66 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux3_78)
          simp only [Nat.cast_one] at normalize0
          have normalize1 := (show (aux3_68 : ℝ) ≤ (aux3_80 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux3_67 aux3_79 aux3_75
              (show (aux3_67 : ℝ) ≤ (2 * aux3_79) from by
              have normalize0 := (show (aux3_21 : ℝ) < (aux3_66 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux3_78)
              simp only [Nat.cast_one] at normalize0
              linarith only [(show (aux3_67 : ℝ) < aux3_81 from aux3_82), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_11), (show (aux3_8 : ℝ) < aux3_14 from aux3_17),
                  (show (aux3_81 : ℝ) = (r + aux3_83) from @Rules.add_rule r aux3_83),
                  (show (aux3_21 : ℝ) = aux3_19 from aux3_24), (show ((2 * aux3_25) : ℝ) = aux3_27 from aux3_30),
                  (show (aux3_83 : ℝ) = aux3_79 from @Monomial.Proof.dist t ((√√(log ↑premise1) : ℝ)) aux3_36 aux3_83 aux3_79
                  (@Monomial.Proof.rfl' aux3_83) (@Monomial.Proof.rfl' aux3_79) (@Rules.sqrt_rule aux3_20)),
                  (show (aux3_32 : ℝ) = -aux3_31 from aux3_33), (show (aux3_31 : ℝ) = (@Rules.L false 2) from aux3_34),
                  (show ((1048576 * (-(@Rules.L false v))) : ℝ) ≤ aux3_8 from aux3_35),
                  (show ((1048576 * r) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 r
                  (@Asym.envelopeLeft aux3_8 aux3_4 aux3_5 aux3_10)).1), (show (aux3_43 : ℝ) = aux3_14 from aux3_47),
                  (show (aux3_27 : ℝ) = aux3_19 from aux3_50), (show (aux3_53 : ℝ) = aux3_52 from aux3_55),
                  (show ((65536 * aux3_84) : ℝ) < (aux3_81 + (1048576 * 1)) from ((@Rules.log_rules false aux3_81).2).1
                  (@RealTerm.weaken ((0 : ℝ)) aux3_81 (@chainWS ((0 : ℝ)) aux3_67 aux3_81 (aux3_69.2.2.2.2.1
                  (@RealTerm.weaken ((0 : ℝ)) v hv) aux3_77.1) aux3_82))), (show (aux3_52 : ℝ) = (aux3_43 + aux3_32)
                  from aux3_58), (show (aux3_59 : ℝ) = (aux3_53 + aux3_32) from aux3_62),
                  (show ((65536 * aux3_59) : ℝ) < (aux3_25 + (1048576 * 1)) from aux3_64),
                  (show (aux3_68 : ℝ) < aux3_84 from @liftLt false aux3_67 aux3_81 aux3_82 aux3_75),
                  (show (aux3_68 : ℝ) = ((@Rules.L false v) + aux3_66) from aux3_76),
                  (show ((18446744073709551616 * 1) : ℝ) < aux3_25 from @RealTerm.notLe aux3_25 (18446744073709551616 * 1)
                  (@revLe (@RealTerm.le aux3_25 (18446744073709551616 * 1)) aux3_59 ((@Rules.L false 1) + (64 *
                  (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux3_25 1 aux3_63)
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux3_59 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                  (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_70),
                  (show ((10485753 * 1) : ℝ) < (5 * aux3_59) from by linarith only [
                  (show ((20971513 * 1) : ℝ) < (10 * aux3_53) from by linarith only [
                  (show ((20971513 * 1) : ℝ) < (10 * aux3_52) from aux3_72), (show (aux3_53 : ℝ) = aux3_52 from aux3_55)]),
                  (show ((-(7 * 1)) : ℝ) < (10 * aux3_32) from aux3_71), (show (aux3_59 : ℝ) = (aux3_53 + aux3_32)
                  from aux3_62)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0]))
          simp only [Nat.cast_one] at normalize1
          linarith only [(show ((1048576 * (@Rules.L false t)) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576
              (@Rules.L false t) (@Asym.envelopeRight aux3_8 aux3_4 aux3_5 aux3_10)).1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_11),
              (show (aux3_8 : ℝ) < aux3_14 from aux3_17), (show (aux3_21 : ℝ) = aux3_19 from aux3_24),
              (show ((2 * aux3_25) : ℝ) = aux3_27 from aux3_30), (show (aux3_32 : ℝ) = -aux3_31 from aux3_33),
              (show (aux3_31 : ℝ) = (@Rules.L false 2) from aux3_34), (show ((1048576 * (-(@Rules.L false v))) : ℝ) ≤ aux3_8
              from aux3_35), (show (aux3_37 : ℝ) = aux3_25 from aux3_40), (show (aux3_43 : ℝ) = aux3_14 from aux3_47),
              (show (aux3_27 : ℝ) = aux3_19 from aux3_50), (show (aux3_53 : ℝ) = aux3_52 from aux3_55),
              (show (aux3_52 : ℝ) = (aux3_43 + aux3_32) from aux3_58), (show (aux3_59 : ℝ) = (aux3_53 + aux3_32) from aux3_62),
              (show ((65536 * aux3_59) : ℝ) < (aux3_25 + (1048576 * 1)) from aux3_64),
              (show (aux3_68 : ℝ) = ((@Rules.L false v) + aux3_66) from aux3_76),
              (show ((18446744073709551616 * 1) : ℝ) < aux3_25 from @RealTerm.notLe aux3_25 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux3_25 (18446744073709551616 * 1)) aux3_59 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux3_25 1 aux3_63) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux3_59 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_70),
              (show ((10485753 * 1) : ℝ) < (5 * aux3_59) from by linarith only [(show ((20971513 * 1) : ℝ) < (10 * aux3_53)
              from by linarith only [(show ((20971513 * 1) : ℝ) < (10 * aux3_52) from aux3_72),
              (show (aux3_53 : ℝ) = aux3_52 from aux3_55)]), (show ((-(7 * 1)) : ℝ) < (10 * aux3_32) from aux3_71),
              (show (aux3_59 : ℝ) = (aux3_53 + aux3_32) from aux3_62)]), (show (((0 : ℝ)) : ℝ) < 1
              from @Rules.one_rule)]))), normalize0, (show (aux3_80 : ℝ) ≤ ((@Rules.L false t) + aux3_37) from
              (@Rules.weak_mul_rules false t aux3_36).1 (show (1 : ℝ) ≤ aux3_36 from by linarith only [
              (show ((1208925819614629173657600 * 1) : ℝ) < aux3_36 from by linarith only [
              (show ((18446744073709551616 * 1) : ℝ) < aux3_37 from @chainSW (18446744073709551616 * 1) aux3_25 aux3_37
              (@RealTerm.notLe aux3_25 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux3_25
              (18446744073709551616 * 1)) aux3_59 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux3_25 1 aux3_63) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux3_59 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux3_70),
              (show ((10485753 * 1) : ℝ) < (5 * aux3_59) from by linarith only [(show ((20971513 * 1) : ℝ) < (10 * aux3_53)
              from by linarith only [(show ((20971513 * 1) : ℝ) < (10 * aux3_52) from aux3_72),
              (show (aux3_53 : ℝ) = aux3_52 from aux3_55)]), (show ((-(7 * 1)) : ℝ) < (10 * aux3_32) from aux3_71),
              (show (aux3_59 : ℝ) = (aux3_53 + aux3_32) from aux3_62)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))
              (@RealTerm.eqGe aux3_37 aux3_25 aux3_40)), (show ((65536 * aux3_37) : ℝ) < (aux3_36 + (1048576 * 1))
              from ((@Rules.log_rules false aux3_36).2).1 (aux3_38.1 aux3_39.1))]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])), normalize1])))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Invariant.lean -/
section

/- # Digit sum invariant

We build up a tensor with low signals, outputs `y`, and a running
signal `w`, initially `y`. After accumulation, `w` will be shared.

In `Progress`, the tag, width and budget conditions do not depend
on any sharing of `w`. But the price estimate includes the hypothetical cost
of reading `w` to the current precision. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable (Q : DigitPrime K)

/- Coefficient of price losses. -/
def penalty (D : ℕ) : ℝ :=
  2 * (D : ℝ) + log Q.q

/- Required progress per lane, on reaching depth `j`. -/
def quota (s : Scale Q.q sa) (D j : ℕ) : ℝ :=
  ((j : ℝ) + extra s.m / (100 : ℝ)) * apertureMass * log Q.q -
    credit s.N j * penalty Q D

/- Reduce a family of signals, treating it as a single vector signal. -/
def residue {E : Type} {n : ℕ} (j : ℕ) (w : Fin n → E → 𝓞 K) (e : E) (i : Fin n) :
    ZMod (Q.q ^ j) :=
  Q.red j (w i e)

variable {Q}

/- Digit sum invariant (maintained for `m ≤ j ≤ N`).
`D` is the uniform digit size/error constant. Nothing here depends on any
particular construction of the tensors. The price inequality tracks how
much we'd have if stopping now to read `w` mod `α^j` (before subtracting
the normalized cost of that read under `H`, and without yet sending
any carry). -/
structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (outputWidth Q s.m)
  width (i e) : WidthLE (w i e) (accWidth Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * quota Q s D j ≤
      J.center (V.withFinal lows y) - H.center V - charge lows +
      J.readCost (V.withFinal lows y) (residue Q j w) r.F

variable (Q)

/- Progress to depth `j`, at fixed lane count. -/
def Attainable (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), Progress s H J D r j V lows y w

lemma log_q_pos : 0 < log Q.q :=
  log_pos (by exact_mod_cast Q.q_one_lt)

lemma penalty_nonneg (D : ℕ) : 0 ≤ penalty Q D := add_nonneg (by positivity) (log_q_pos Q).le

lemma log_card_fin_fun (n : ℕ) (A : Type) :
    log (Nat.card (Fin n → A)) = n * log (Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]

lemma log_card_vec (q j n : ℕ) :
    log (Nat.card (Fin n → ZMod (q ^ j))) = n * (j * log q) := by
  rw [log_card_fin_fun, Nat.card_zmod, Nat.cast_pow, log_pow]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Diagonal.lean -/
section

/- # Initializing with output labels

We set the outputs `y` by concatenating two blocks: the first `m` digits
and a box of `extra m` further digits. The alphabet is the product of the
two blocks (over all lanes), and we hold the pair at each anchor.

For the hypothetical read appearing in the ledger, initially we just read
the first block. The price can be evaluated directly on this diagonal,
with the extra block as an independent factor. We keep all the final
copies present (in the manuscript's assembly estimate, one keeps just
the extra block). As `y` is a faithful encoding, this just means holding
the two blocks at the final site as well. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)

section label

variable (m n : ℕ)

/- Two blocks of fresh digits. -/
private abbrev Label : Type :=
  (Fin n → ZMod (Q.q ^ m)) × (Fin n → ZMod (Q.q ^ extra m))

variable {n}

private noncomputable def output (i : Fin n) (t : Label Q m n) : 𝓞 K :=
  Q.rep m (t.1 i) + Q.β m * Q.rep (extra m) (t.2 i)

private lemma red_output (t : Label Q m n) (i : Fin n) :
    Q.red m (output Q m i t) = t.1 i := by
  rw [output, map_add, Q.red_rep, map_mul, Q.red_β, zero_mul, add_zero]

private lemma output_injective : Function.Injective
    (fun t : Label Q m n => fun i => output Q m i t) := by
  intro t u h
  have h₀ : t.1 = u.1 := by
    funext i
    rw [← red_output, ← red_output, show output Q m i t = output Q m i u from congrFun h i]
  refine Prod.ext h₀ ?_
  funext i
  have e : output Q m i t = output Q m i u := congrFun h i
  rw [output, output, h₀] at e
  have h₁ := mul_left_cancel₀ (Q.β_ne_zero m) (add_left_cancel e)
  simpa using congrArg (Q.red (extra m)) h₁

private lemma output_width (i : Fin n) (t : Label Q m n) :
    WidthLE (output Q m i t) (outputWidth Q m) := by
  apply (WidthLE.add (Q.width_rep _ _) ((Q.width_β m).mul (Q.width_rep _ _))).mono
  have h := mul_nonneg (Nat.cast_nonneg (extra m)) Q.c_pos.le
  rw [outputWidth, add_le_add_iff_right]
  exact max_le (by linarith [Q.C_pos]) (by linarith)

variable (n)

/- Diagonal product, with a given set of holdings. -/
private def diagonal (a : Finset Plane) : View Plane (Label Q m n) :=
  (View.copies a id).prod (View.copies a id)

private def emptyLows : Empty → Low Q (Label Q m n) := Empty.elim

variable (a : Finset Plane)

private lemma rel_diagonal (u : Plane) (x y : Label Q m n) :
    (diagonal Q m n a).rel u x y ↔ (u ∈ a → x = y) := by
  simp only [diagonal, View.rel_prod, View.rel_copies, id_eq, Prod.ext_iff, imp_and]

private lemma final_diagonal :
    (diagonal Q m n a).withFinal (emptyLows Q m n) (output Q m) =
      diagonal Q m n (insert finalSite a) := by
  refine View.ext fun _ _ _ => ?_
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diagonal,
    IsEmpty.forall_iff, and_true, View.rel_copy, (output_injective Q m).eq_iff,
    Finset.mem_insert, or_imp]
  exact and_comm

private lemma price_diagonal {k : Type} [Field k] (p : ColdPrice k) :
    p.center (diagonal Q m n a) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull a).width * (n * (extra m * log Q.q)) := by
  rw [diagonal, p.center_prod, p.center_copies, p.center_copies, Cell.width_hull,
    log_card_vec, log_card_vec]

private lemma price_read {k : Type} [Field k] (p : ColdPrice k) [FiniteRead] (f : Profile) :
    p.readCost (diagonal Q m n a) (residue Q m (output Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diagonal, p.readCost_prod_fst, p.readCost_diag, log_card_vec]

end label

private lemma span_mass (a : Finset Plane) :
    (Profile.span a).mass = (Cell.hull a).width :=
  (Cell.width_eq_angular _).symm

variable {Q} {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}

/- Initialize with two blocks, held on the same set of anchors. -/
lemma attainable_initial [FiniteRead] (fit : Fits Q D s) (hr : r.Good) :
    Attainable Q s H J D r n s.m := by
  refine ⟨Label Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diagonal Q s.m n r.anchors, emptyLows Q s.m n, output Q s.m, output Q s.m, {
      low := ?_
      has i u hu := fun _ _ h => congrArg _ ((rel_diagonal ..).mp h hu)
      output := output_width Q s.m
      width i e := (output_width Q s.m i e).mono fit.initial
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [final_diagonal, price_diagonal, price_diagonal, price_read, span_mass, charge,
    Fintype.sum_empty, sub_zero]
  -- Initial block: the gain from holding at the final site, plus
  -- the cost of reading afterwards, together collect at least one aperture.
  have block :
      apertureMass ≤
        (r.F ⊔ Profile.span (insert finalSite r.anchors)).mass - (Cell.hull r.anchors).width := by
    rw [← span_mass]
    exact hr.integral.trans <| sub_le_sub (Profile.mass_mono
      (sup_le_sup le_rfl (Profile.span_mono (Finset.subset_insert _ _)))) le_rfl
  -- Extra digits: only the holding gain.
  have extraBlock :
      (Cell.hull r.anchors).width + apertureMass / 100 ≤
        (Cell.hull (insert finalSite r.anchors)).width := by
    rw [Cell.hull_insert, sup_comm]
    exact hr.width
  unfold quota
  have := log_q_pos Q
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * extra s.m * log Q.q * extraBlock + (n : ℝ) * loss

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Successor.lean -/
section

/- # Adding a digit

The main result here is `Attainable.step`. We can update the accumulator by
multiplying in a digit tensor and adding its `z` signal to `w`.

For the ledger estimate we'd like to profit from the `o` signal, the one
with standalone saturation. Peel lets us replace `z` with `o` (scaled by
`β_j`) when estimating the new read cost. Now the short exact sequence
for a digit lets us split off the shallower read, already accounted for
at the previous step. And we can afford the interference of that shallower
read with our new digit, thanks to the triangularity estimate. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {d : Digit s} {r : ReadFrame}

/- Progress due from a digit's saturation. -/
private noncomputable def due (Q : DigitPrime K) (D : ℕ)
    {s : Scale Q.q sa} (d : Digit s) : ℝ :=
  apertureMass * log Q.q - d.τ * (D + log Q.q)

/- We're on schedule if we receive the due amount and pay the birth loss. -/
private lemma on_schedule (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa} (d : Digit s) :
    quota Q s D (d.j + 1) + D / d.R ≤ quota Q s D d.j + due Q D d := by
  have hloss : D / d.R ≤ d.τ * D := by
    rw [div_eq_mul_inv, ← d.τ_sq, mul_comm d.τ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)
  have hcredit := mul_le_mul_of_nonneg_right (credit_step_τ d) (penalty_nonneg Q D)
  unfold penalty at hcredit
  unfold quota penalty due
  push_cast
  linear_combination hcredit + hloss

variable {E F : Type} {n : ℕ}

section read_step

variable [ReadKnowledge] [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}

/- Standalone saturation is enough to collect the due amount,
even after perturbing by a carry generated in a separate context. -/
private lemma collect (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (u : E → Fin n → ZMod Q.q) :
    n * due Q D d ≤
      J.readCost (V.prod W) (fun t => u t.1 + fun i => Q.res (o i t.2)) r.F := by
  have h := readCost_add_lower_bound J V W u (fun t i => Q.res (o i t)) r.F d.τ_pos.le d.τ_le_one
  rw [log_card_fin_fun, Nat.card_zmod] at h
  have hm : r.F.mass ≤ 1 := hr.aperture_profile.integral_le_one r.F.integrable
  have h₁ := le_trans hs h
  rw [div_eq_mul_inv, ← d.τ_sq] at h₁
  unfold due
  have := log_q_pos Q
  apply le_of_mul_le_mul_left _ d.τ_pos
  linear_combination h₁ + n * log Q.q * d.τ ^ 2 * hm

/- Read with Peel already applied: the top digit in this read is just `o`,
up to carry. -/
private lemma collect_layer (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + Q.β d.j * o i t.2)) r.F := by
  -- Exact sequence on vectors
  let f := (Q.layer d.j).compLeft (Fin n)
  let g := (Q.trunc (Nat.le_succ d.j)).toAddMonoidHom.compLeft (Fin n)
  have hf : Function.Injective f := (Q.layer_injective _).comp_left
  have hg : Function.Surjective g := (Q.trunc_surjective (Nat.le_succ d.j)).comp_left
  have hex : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      choose a ha using fun i => (Q.layer_exact d.j (x i)).mp (congrFun hx i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => (Q.layer_exact d.j).apply_apply_eq_zero (a i)
  -- Express the reads in this language.
  let x := residue Q (d.j + 1) w
  let y t i := Q.res (o i t)
  have shallow : residue Q d.j w = g ∘ x :=
    funext fun _ => funext fun _ => (Q.trunc_red (Nat.le_succ d.j) _).symm
  have deep : residue Q (d.j + 1) (fun i (t : E × F) => w i t.1 + Q.β d.j * o i t.2) =
      fun t => x t.1 + f (y t.2) := by
    funext t i
    rw [residue, map_add, ← Q.layer_res]
    rfl
  rw [shallow, deep]
  obtain ⟨u, hu⟩ := exists_carry_readCost_le hf hg hex V W x y r.shares J
  exact le_trans (add_le_add le_rfl (collect hr hs _ u)) hu

/- Lower bound at the next depth. -/
private lemma read_step (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red s.N (z i t - Q.β d.j * o i t)) r.F)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + z i t.2)) r.F := by
  refine (collect_layer hr hs V w).trans (J.readCost_eq_of_sub_valid ?_).ge
  -- Peel projected to our shallower precision and grouped into a vector
  -- certifies knowledge of the difference of these reads' signals.
  apply View.Knows.valid (q := Q.q)
  apply View.Knows.pi
  intro i
  have hi := (hp i).map (Q.trunc (show d.j + 1 ≤ s.N from d.lt)).toAddMonoidHom
  have hprod : W.comap Prod.snd ≤ (V.prod W).center :=
    le_sup_right.trans le_sup_left
  apply (hi.comap_of_le _ hprod).congr
  intro t
  simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    Q.trunc_red, Pi.sub_apply, residue, ← map_sub, add_sub_add_left_eq_sub]

end read_step

section sum

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma charge_sum (a : ι → Low Q E) (b : κ → Low Q E) :
    charge (Sum.elim a b) = charge a + charge b :=
  Fintype.sum_sum_type _

variable {a : ι → Low Q E} {b : κ → Low Q E}

/- Combining two batches, with added budgets. -/
private lemma low_sum {V : View Plane E} {M B M' B' : ℝ}
    (ha : LowOK V n a M B) (hb : LowOK V n b M' B')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    LowOK V n (Sum.elim a b) (M + M') (B + B') := by
  have ha' := ha.mono le_rfl (le_add_of_nonneg_right hB')
  have hb' := hb.mono le_rfl (le_add_of_nonneg_left hB)
  exact {
    holds := Sum.forall.mpr ⟨ha.holds, hb.holds⟩
    budget := by rw [Fintype.sum_sum_type, mul_add]; exact add_le_add ha.budget hb.budget
    card := by rw [Fintype.card_sum, Nat.cast_add, mul_add]; exact add_le_add ha.card hb.card
    v_le := Sum.forall.mpr ⟨ha'.v_le, hb'.v_le⟩
    inv_s_le := Sum.forall.mpr ⟨ha'.inv_s_le, hb'.inv_s_le⟩
    card_S_le := Sum.forall.mpr ⟨ha'.card_S_le, hb'.card_S_le⟩
  }

end sum

/- Multiply in one digit tensor, advancing the ledger. -/
lemma Attainable.step [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : Attainable Q s H J D r n d.j)
    (fit : Fits Q D s) (hr : r.Good)
    (digit : FullDigit Q H J D d r.F W b o z) :
    Attainable Q s H J D r n (d.j + 1) := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, prog⟩ := reach
  let lows : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  refine ⟨E × F, inferInstance, inferInstance, ι ⊕ κ, inferInstance,
    V.prod W, lows, fun i => y i ∘ Prod.fst, fun i t => w i t.1 + z i t.2, {
      low := ?_
      has i u hu := fun _ _ h => prog.has i u hu h.1
      output i t := prog.output i t.1
      width i t := (prog.width i t.1).add_of_le (digit.height i t.2) (fit.step d)
      tag := ?_
      price := ?_
    }⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    exact low_sum (prog.low.pull hfst) (digit.low.pull hsnd) (by positivity) (by positivity)
  · -- Tag on `(w+z)-y` by separate tests on the two factors.
    intro k _ A t ht i P hP hs
    change A.Pass _ (t.eval (w i ∘ Prod.fst + z i ∘ Prod.snd - _)) _
    rw [add_sub_right_comm, map_add]
    apply SpectralAlgebra.Pass.add
    · exact prog.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j, rfl⟩) i P hP hs
    · exact digit.tag (t.project _) (ht.project_of_mem hsnd fun j => ⟨.inr j, rfl⟩) i P hP hs
  · -- The context with all final copies is a product by design.
    have hp :
        (V.prod W).withFinal lows (fun i => y i ∘ Prod.fst) =
        (V.withFinal a y).prod (W.withLows b) := by
      refine View.ext fun _ _ _ => ?_
      constructor
      · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
        exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
      · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
        exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
    rw [hp, J.center_prod, H.center_prod]
    unfold lows
    rw [charge_sum, charge_comap, charge_comap]
    have hrw := read_step hr digit.standalone digit.peel (V.withFinal a y) w
    linear_combination prog.price + digit.birth + hrw + (n : ℝ) * on_schedule Q D d

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Carry.lean -/
section

/- # The carry at full precision

We convert progress all the way to depth `N` into a winning admissible
instance. This is where we actually share the accumulator, thus collecting
the read cost that has been counted hypothetically in the ledger. To also
verify the tag condition, we need to encode the full accumulator, not just
its reduction. So a carry gets sent too. It's cheap to send — this is what
the tight accumulator width schedule was for. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}

noncomputable section

private def carryOverhead (Q : DigitPrime K) : ℝ :=
  2 + 2 * Q.C + log 3 + log 2

/- Log width budget for one carry. -/
private def carryWidth (Q : DigitPrime K) (m : ℕ) : ℝ :=
  slack m + carryOverhead Q

private lemma carryWidth_nonneg (Q : DigitPrime K) (m : ℕ) :
    0 ≤ carryWidth Q m := by
  apply add_nonneg (slack_nonneg m)
  unfold carryOverhead
  have := Q.C_pos
  positivity

/- Labels of the extended tensor. -/
private abbrev Extended (Q : DigitPrime K) (s : Scale Q.q sa) (w : Fin n → E → 𝓞 K) :=
  Shares (Fin 3) (residue Q s.N w)

/- Alphabet for a carry (one lane). -/
private abbrev Box (Q : DigitPrime K) (s : Scale Q.q sa) :=
  WidthBox K (carryWidth Q s.m)

variable {y w : Fin n → E → 𝓞 K}

/- Lift of a share into the number ring, in a given lane. -/
private def liftPart (i : Fin n) (j : Fin 3) (z : Extended Q s w) : 𝓞 K :=
  Q.rep s.N (z.part j i)

private def Decomposition (c : Extended Q s w → Fin n → Box Q s) : Prop :=
  ∀ i, w i ∘ Shares.base =
    (∑ j : Fin 3, liftPart i j) + fun z => Q.β s.N * (c z i).val

/- Actual closing tensor. -/
private def close (V : View Plane E) (r : ReadFrame) (c : Extended Q s w → Fin n → Box Q s) :
    View Plane (Extended Q s w) :=
  V.read (residue Q s.N w) r.shares ⊔ View.copy axis c

/- A carry fits in the box and completes the residue read
into an integer decomposition. -/
private lemma exists_carry (hw : ∀ i t, WidthLE (w i t) (accWidth Q s s.N)) :
    ∃ c : Extended Q s w → Fin n → Box Q s, Decomposition c := by
  suffices hc : ∀ (z : Extended Q s w) (i), ∃ b : Box Q s,
      w i z.base = (∑ j, liftPart i j z) + Q.β s.N * b.val by
    choose c hc using hc
    refine ⟨c, fun i => funext fun z => ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    exact hc z i
  intro z i
  let x := w i z.base - ∑ j, liftPart i j z
  have hd : Q.β s.N ∣ x := by
    rw [← Q.red_eq_zero]
    unfold x
    rw [map_sub, map_sum]
    simp_rw [liftPart, Q.red_rep]
    rw [← Finset.sum_apply, ← finsum_eq_sum_of_fintype, z.sum_part, residue, sub_self]
  have hu : WidthLE (∑ j, liftPart i j z) (s.N * Q.c + Q.C + log 3) := by
    simpa using WidthLE.sum (f := fun j => liftPart i j z) (s := Finset.univ)
      (fun _ _ => Q.width_rep _ _)
  have ht : WidthLE (Q.div s.N x) (carryWidth Q s.m) := by
    apply (Q.width_div s.N ((hw i z.base).sub hu)).mono
    rw [accWidth, credit_end, carryWidth, carryOverhead]
    rcases max_choice (s.N * Q.c + slack s.m + 2)
      (s.N * Q.c + Q.C + log 3) with h | h <;>
      rw [h] <;> linarith [Q.C_pos, slack_nonneg s.m,
        log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  refine ⟨⟨Q.div s.N x, ht⟩, ?_⟩
  change _ = _ + Q.β s.N * Q.div s.N x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm

section
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
variable {c : Extended Q s w → Fin n → Box Q s}

private lemma admissible (prog : Progress s H J D r s.N V a y w)
    (hr : r.Good) (hc : Decomposition c)
    (C : ℕ) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m)) :
    Admissible Q s C (close V r c) (fun i => (a i).comap Shares.base)
      (fun i => y i ∘ Shares.base) := by
  have hclose : V.comap Shares.base ≤ (close V r c).center :=
    (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
  refine ⟨(prog.low.pull hclose).mono ?_ ?_, fun i z => (prog.output i z.base).mono hy, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ D := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  intro k _ A t ht i P hP
  rcases hr.placement P hP with ⟨u, hu, hg⟩ | ⟨x, hx, rfl, hs, hj⟩
  · -- An anchor suffices.
    exact ht.available.pass (View.Has.holds fun _ _ h => prog.has i u hu (hclose h)) hg
  -- Otherwise, combine tag on `w−y` from ledger with availability
  -- of every term in the decomposition of `w`.
  have hdiff : A.Pass s.m (t.eval ((w i - y i) ∘ Shares.base)) (.of x) :=
    prog.tag (t.project _) (ht.project hclose) i x hx hs
  suffices hw : A.Pass s.m (t.eval (w i ∘ Shares.base)) (.of x) by
    have h := hw.sub hdiff
    rw [← map_sub] at h
    convert h using 2
    exact funext fun _ => (sub_sub_cancel ..).symm
  rw [hc i, map_add, map_sum]
  apply SpectralAlgebra.Pass.add
  · refine A.pass_sum fun j _ => ?_
    obtain ⟨u, hu, hg⟩ := hj j
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) hg
    have ez : z.part j = z'.part j := V.has_read_part _ _ j u hu h.1.1
    rw [liftPart, liftPart, ez]
  · have haxis : ((3 / 4 : ℝ) : EReal) < (Momentum.of x).coord axis := by
      rw [Momentum.of_coord, axis_inner, hs, EReal.coe_lt_coe_iff]
      norm_num
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) haxis
    rw [h.1.2 rfl]

private lemma gain_bound [Nonempty E] [NeZero n] [FiniteRead]
    (prog : Progress s H J D r s.N V a y w) (c : Extended Q s w → Fin n → Box Q s) :
    quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) ≤
      gain H J (close V r c) (fun i => (a i).comap Shares.base) (fun i => y i ∘ Shares.base) := by
  -- Bound H, paying to send the carry.
  have hH := (H.center_sup_le (V.read (residue Q s.N w) r.shares) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hread := H.readCost_le V (residue Q s.N w) r.F
  rw [log_card_vec] at hread
  -- Bound J from below by discarding the carry.
  have hJ :
      J.center ((V.withFinal a y).read (residue Q s.N w) r.shares) ≤
        J.center ((close V r c).withFinal (fun i => (a i).comap Shares.base)
          (fun i => y i ∘ Shares.base)) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  -- Both bounds include a read; as planned, their baselines cancel.
  have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
      H.baseline G r.shares = J.baseline G r.shares := by
    intro G _ _
    rw [H.baseline_eq, J.baseline_eq]
  have hp := prog.price
  rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
  rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap, ReadFrame.F]
  unfold close at hJ ⊢
  linear_combination hH + hread + hJ + hp

end

/- Choose geometry so that the quota pays both for the full read
(normalized `H` cost upper bound) and for the carry alphabet,
with an arbitrarily large margin. -/
private lemma eventually_margin (Q : DigitPrime K) (D : ℕ) (R : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      R ≤ quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) := by
  have hq := log_q_pos Q
  have hv : 0 < apertureMass * log Q.q / 100 := by
    have := apertureMass_pos
    positivity
  filter_upwards [Scale.tendsto_m.eventually (eventually_extra_dominates
    (R + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3))
    (Module.finrank ℚ K) hv)] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  -- The mass outside the aperture can be made negligible.
  obtain ⟨r, hr, h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r, hr, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hcard : log (Nat.card (Box Q s)) ≤
      Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [quota, credit_end]
  linear_combination hs + log Q.q * h + hcard

/- Convert a ledger that reached depth `N` into a winning construction. -/
lemma unboundedGain_of_full_precision [FiniteRead] (D : ℕ)
    (h : ∀ᶠ s in Scale.large Q.q sa, ∀ r : ReadFrame, r.Good →
      ∃ (n : ℕ) (_ : NeZero n), Attainable Q s H J D r n s.N) :
    UnboundedGain Q sa H J := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max Q.c (D + 3 : ℝ))
  rw [max_lt_iff] at hC
  refine ⟨C, fun R => ?_⟩
  filter_upwards [h, eventually_margin Q D R,
    Scale.tendsto_m.eventually (eventually_outputWidth_le Q hC.1)]
    with s hs ⟨r, hr, hm⟩ hy
  obtain ⟨n, _, E, _, _, ι, _, V, a, y, w, prog⟩ := hs r hr
  obtain ⟨c, hc⟩ := exists_carry prog.width
  exact ⟨_, inferInstance, inferInstance, ι, inferInstance, n, inferInstance,
    close V r c, _, _, admissible prog hr hc C (by exact_mod_cast hC.2.le) hy,
    hm.trans (gain_bound prog c)⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/UnboundedGain.lean -/
section

/- # The geometric construction from the digit theorem

Choose a common lane count and induct on the precision. The terms for the
hypothetical read at successive depths telescope. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Filter Primes

/- Assemble digit circuits to achieve arbitrarily large gain. -/
theorem unboundedGain_of_digitCircuits [ReadKnowledge]
    {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    (hdigit : HasDigitCircuits Q sa H J) :
    UnboundedGain Q sa H J := by
  obtain ⟨D, hd⟩ := hdigit
  apply unboundedGain_of_full_precision D
  filter_upwards [hd, eventually_fits Q D] with s hs fit r hr
  -- Common lane count; there are finitely many digits.
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  refine ⟨n, ⟨hn.ne'⟩, ?_⟩
  suffices ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j from this _ s.m_le_N le_rfl
  intro j hlo
  induction j, hlo using Nat.le_induction with
  | base => exact fun _ => attainable_initial fit hr
  | succ j hlo ih =>
    intro hj
    obtain ⟨_, _, _, _, _, _, _, _, _, digit⟩ := h ⟨j, hlo, hj⟩
    exact (ih (Nat.le_of_lt hj)).step fit hr digit

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

end

import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionMirror2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangent2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockUpgradeSizing
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockGeometry

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean (part 2) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open NumberField Primes Real
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

set_option maxRecDepth 10000 in
private lemma margin_ok (c : ℝ) (C : ℕ) :
    ∀ᶠ m : ℝ in Filter.atTop, ∀ R : ℝ, (1 + log m) ^ 20 ≤ R →
      c + (log R) ^ C + log 2 ≤ (log R) ^ (D C) := by
  exact (let aux0_0 := @Internal.Event.empty ℝ Filter.atTop;
      let aux0_1 := @Internal.Event.merge ℝ Filter.atTop aux0_0 aux0_0;
      let aux0_2 := @Internal.Event.merge ℝ Filter.atTop aux0_1 aux0_1;
      @Internal.enter ℝ Filter.atTop (fun premise1 => ∀ (R : ℝ), (1 + log premise1) ^ 20 ≤ R → c + log R ^ C + log 2 ≤ log R ^
          (100 * (C + 1))) (@Internal.Event.merge ℝ Filter.atTop aux0_0 (@Internal.Event.merge ℝ Filter.atTop
          (@Internal.Event.merge ℝ Filter.atTop (@Internal.Event.merge ℝ Filter.atTop (@Internal.Event.merge ℝ Filter.atTop
          (@Internal.Event.mk ℝ Filter.atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.envelope
          (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (((Nat.cast (100 * (C + 1)) : ℝ) : ℝ)))) (@Asym.envelope
          (@Asym.costOf 1048576 (((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ))) (@Asym.costOf 1048576 c))) 3 premise1)
          (@Asym.realTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 (((Nat.cast (100 * (C + 1)) : ℝ) : ℝ)))) (@Asym.envelope
          (@Asym.costOf 1048576 (((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ)))
          (@Asym.costOf 1048576 c))) 3 ℝ Filter.atTop (fun premise1 => premise1)
          (@Asym.idTendsto ℝ Filter.atTop))) aux0_0) aux0_1) aux0_2) (@Internal.Event.merge ℝ Filter.atTop aux0_2 aux0_2)))
          (fun premise1 => fun premise2 => fun premise3 => fun premise4 => Classical.byContradiction
          (fun premise5 => let aux5_0 := @Rules.log_two_false;
      let aux5_1 : ℝ := @Asym.costOf 1048576 1;
      let aux5_2 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) : ℝ);
      let aux5_3 : ℝ := @Asym.costOf 1048576 aux5_2;
      let aux5_4 : ℝ := @Asym.envelope aux5_1 aux5_3;
      let aux5_5 : ℝ := ((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ);
      let aux5_6 : ℝ := @Asym.costOf 1048576 aux5_5;
      let aux5_7 : ℝ := @Asym.costOf 1048576 c;
      let aux5_8 : ℝ := @Asym.envelope aux5_6 aux5_7;
      let aux5_9 : ℝ := @Asym.envelope aux5_4 aux5_8;
      let aux5_10 : ℝ := @Rules.L false premise1;
      let aux5_11 : ℝ := @Rules.L false aux5_10;
      let aux5_12 : ℝ := @Rules.L false aux5_11;
      let aux5_13 := @Asym.wideTail false aux5_9 2 premise1 (@Internal.here ℝ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (((Nat.cast (100 * (C + 1)) : ℝ) : ℝ))))
          (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ) : ℝ)))
          (@Asym.costOf 1048576 c))) 3 premise6) (@Asym.realTop false aux5_9 3 ℝ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℝ Filter.atTop)) premise1 premise2.1.2.1.1.1.1);
      let aux5_14 := @Asym.wideTail false aux5_9 1 aux5_10 aux5_13;
      let aux5_15 := @Asym.wideHead false aux5_9 0 aux5_12 (@Asym.wideTail false aux5_9 0 aux5_11 aux5_14);
      let aux5_16 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log premise3) : ℝ);
      let aux5_17 : ℝ := log premise3 ^ (100 * (C + 1));
      let aux5_18 : ℝ := @Rules.L false aux5_17;
      let aux5_19 := @Rules.pow_rules false (log premise3) (100 * (C + 1));
      let aux5_20 := @Rules.nat_mul 100 (C + 1);
      let aux5_21 : ℝ := ((Nat.cast (C + 1) : ℝ) : ℝ);
      let aux5_22 := @Rules.Scale.linear aux5_5 aux5_21 false 100 0 (@Rules.Scale.left
          (((Nat.cast 100 : ℝ) : ℝ)) aux5_21 false 100 1 (@Rules.Scale.nat 100));
      let aux5_23 : ℝ := @Rules.L false (log premise3 ^ C);
      let aux5_24 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (log premise3) : ℝ);
      let aux5_25 := (@Rules.nat_rules C).1;
      let aux5_26 := @Rules.Scale.linear (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
      let aux5_27 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false premise3) *
          ((Nat.cast 100 : ℝ) * (Nat.cast (C + 1) : ℝ)) : ℝ);
      let aux5_28 : ℝ := @Rules.L false premise3;
      let aux5_29 : ℝ := @Rules.L false aux5_28;
      let aux5_30 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * (Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false premise3) * 1) : ℝ);
      let aux5_31 : ℝ := Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false premise3) * 1;
      let aux5_32 : ℝ := ((Nat.cast (100 * (C + 1)) : ℝ) * 1 : ℝ);
      let aux5_33 := @Monomial.Proof.single aux5_29;
      let aux5_34 := @Monomial.Proof.single aux5_2;
      let aux5_35 := @Monomial.Proof.right aux5_31;
      let aux5_36 := @Monomial.Proof.rfl' aux5_27;
      let aux5_37 := @Monomial.Proof.dist aux5_29 aux5_2 aux5_5 aux5_16 aux5_27
          (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false premise3) *
          (Nat.cast (100 * (C + 1)) : ℝ) : ℝ)) aux5_16 aux5_30 (@Monomial.Proof.merge aux5_29 aux5_2 aux5_31 aux5_32 aux5_30
          aux5_33 aux5_34 (@Monomial.Proof.takeR aux5_2 aux5_31 1 aux5_31 aux5_35))
          (@Monomial.Proof.merge aux5_2 aux5_29 aux5_32 aux5_31 aux5_30 aux5_34 aux5_33
          (@Monomial.Proof.takeL aux5_2 1 aux5_31 aux5_31 (@Monomial.Proof.left aux5_31)))) aux5_36 aux5_20;
      let aux5_38 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false premise3) * (Nat.cast
          (C + 1) : ℝ) : ℝ);
      let aux5_39 := @Monomial.Proof.rfl' aux5_38;
      let aux5_40 := @Monomial.Proof.dist aux5_29 aux5_5 (100 * aux5_21) aux5_27 (100 * aux5_38) aux5_36
          (@Monomial.Proof.scale aux5_29 100 aux5_21 aux5_38 aux5_39) aux5_22;
      let aux5_41 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false premise3) *
          (Nat.cast 1 : ℝ) : ℝ);
      let aux5_42 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false premise3) * ((↑C : ℝ) * 1) : ℝ);
      let aux5_43 := @Monomial.Proof.single (((↑C : ℝ) : ℝ));
      let aux5_44 := @Monomial.Proof.rfl' aux5_41;
      let aux5_45 := @Monomial.Proof.dist aux5_29 aux5_21 ((((↑C : ℝ) : ℝ)) + (((Nat.cast 1 : ℝ) : ℝ))) aux5_38
          (aux5_24 + aux5_41) aux5_39 (@Monomial.Proof.add aux5_29 (((↑C : ℝ) : ℝ)) (((Nat.cast 1 : ℝ) : ℝ)) aux5_24 aux5_41
          (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false premise3) *
          (↑C : ℝ) : ℝ)) aux5_24 aux5_42 (@Monomial.Proof.merge aux5_29 (((↑C : ℝ) : ℝ)) aux5_31
          (((↑C : ℝ) * 1 : ℝ)) aux5_42 aux5_33 aux5_43 (@Monomial.Proof.takeL aux5_29 1 (((↑C : ℝ) * 1 : ℝ)) (((↑C : ℝ) * 1 : ℝ))
          (@Monomial.Proof.left (((↑C : ℝ) * 1 : ℝ))))) (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux5_29
          (((↑C : ℝ) * 1 : ℝ)) aux5_31 aux5_42 aux5_43 aux5_33 (@Monomial.Proof.takeR aux5_29 (((↑C : ℝ) * 1 : ℝ)) 1
          (((↑C : ℝ) * 1 : ℝ)) (@Monomial.Proof.right (((↑C : ℝ) * 1 : ℝ)))))) aux5_44) (@Rules.nat_add C 1);
      let aux5_46 := @Monomial.Proof.dist aux5_29 (((Nat.cast 1 : ℝ) : ℝ)) 1 aux5_41 aux5_29 aux5_44
          (@Monomial.Proof.join aux5_31 aux5_29 aux5_31 (@Monomial.Proof.merge aux5_29 1 aux5_31 1 aux5_31 aux5_33
          (@Monomial.Proof.rfl' 1) aux5_35) aux5_33) aux5_26;
      let aux5_47 := @Asym.envelopeLeft aux5_9 aux5_4 aux5_8 (@RealTerm.reflex aux5_9);
      let aux5_48 := (@Asym.costSpecs aux5_9 1048576 aux5_2 (@Asym.envelopeRight aux5_9 aux5_1 aux5_3 aux5_47)).1;
      let aux5_49 := @Rules.log_one_rule false;
      let aux5_50 : ℝ := (1 + log premise1) ^ 20;
      let aux5_51 : ℝ := @Rules.L false aux5_50;
      let aux5_52 : ℝ := @Rules.L false (1 + log premise1);
      let aux5_53 := @Asym.wideHead false aux5_9 1 aux5_11 aux5_14;
      let aux5_54 := @chainWS ((0 : ℝ)) aux5_9 aux5_11 (@RealTerm.weaken ((0 : ℝ)) aux5_9
          (show (((0 : ℝ)) : ℝ) < aux5_9 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_9 from (@Asym.costSpecs aux5_9 1048576 1
          (@Asym.envelopeLeft aux5_9 aux5_1 aux5_3 aux5_47)).1)])) aux5_53;
      let aux5_55 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_0.2)];
      let aux5_56 := @Asym.envelopeRight aux5_9 aux5_4 aux5_8 (@RealTerm.reflex aux5_9);
      let aux5_57 := @chainWS (104857600 * 1) aux5_9 aux5_12 (show ((104857600 * 1) : ℝ) ≤ aux5_9 from by linarith only [
          (show ((100 * 1) : ℝ) ≤ aux5_5 from by linarith only [(show (1 : ℝ) ≤ aux5_21 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ (((↑C : ℝ) : ℝ)) from aux5_25), (show (1 : ℝ) ≤ (((Nat.cast 1 : ℝ) : ℝ))
          from @RealTerm.eqGe (((Nat.cast 1 : ℝ) : ℝ)) 1 aux5_26), (show (aux5_21 : ℝ) = ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 1 : ℝ) : ℝ))) from @Rules.nat_add C 1)]), (show (aux5_5 : ℝ) = (100 * aux5_21) from aux5_22)]),
          (show ((1048576 * aux5_5) : ℝ) ≤ aux5_9 from (@Asym.costSpecs aux5_9 1048576 aux5_5
          (@Asym.envelopeLeft aux5_9 aux5_6 aux5_7 aux5_56)).1)]) aux5_15;
      let aux5_58 := @chainWS ((0 : ℝ)) aux5_9 aux5_10 (@RealTerm.weaken ((0 : ℝ)) aux5_9
          (show (((0 : ℝ)) : ℝ) < aux5_9 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_9 from (@Asym.costSpecs aux5_9 1048576 1
          (@Asym.envelopeLeft aux5_9 aux5_1 aux5_3 aux5_47)).1)])) (@Asym.wideHead false aux5_9 2 aux5_10 aux5_13);
      let aux5_59 := @Rules.add_rule 1 (log premise1);
      let aux5_60 := @Rules.compareLe false false false 0 0 aux5_10 (1 + log premise1) aux5_58
          (show (aux5_10 : ℝ) ≤ (1 + log premise1) from by linarith only [(show ((1 + log premise1) : ℝ) = (1 + aux5_10)
          from aux5_59), (show ((-1) : ℝ) ≤ ((0 : ℝ)) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]);
      let aux5_61 := (@Rules.npowLit false (1 + log premise1) 20 rfl).2;
      let aux5_62 := @liftLe false aux5_50 premise3 premise4 (aux5_61.1 (show (((0 : ℝ)) : ℝ) < (1 + log premise1)
          from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_10 from @RealTerm.weaken ((0 : ℝ)) aux5_10 aux5_58),
          (show ((1 + log premise1) : ℝ) = (1 + aux5_10) from aux5_59)]));
      let aux5_63 := @Rules.compareLt false false false 64 0 1 aux5_28 @Rules.one_rule
          (show ((18446744073709551616 * 1) : ℝ) < aux5_28 from by linarith only [
          (show ((368934881474191032320 * 1) : ℝ) < aux5_28 from @chainSW (368934881474191032320 * 1) aux5_51 aux5_28
          (show ((368934881474191032320 * 1) : ℝ) < aux5_51 from by linarith only [
          (show ((18446744073709551616 * 1) : ℝ) < aux5_52 from @chainSW (18446744073709551616 * 1) aux5_11 aux5_52
          (@RealTerm.notLe aux5_11 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux5_11 (18446744073709551616 * 1)) aux5_12
          ((@Rules.L false 1) + (64 * (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux5_11 1 aux5_54)
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux5_12 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux5_49),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_55), (show ((104857600 * 1) : ℝ) < aux5_12 from aux5_57),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))) aux5_60), (show (aux5_51 : ℝ) = (20 * aux5_52)
          from aux5_61.2.1)]) aux5_62), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]);
      let aux5_64 := (((((@Rules.mul_rules false (((↑C : ℝ) : ℝ)) (@Rules.L false (log premise3))).2).2).2).2).1 aux5_25
          (@RealTerm.weaken ((0 : ℝ)) aux5_29 (show (((0 : ℝ)) : ℝ) < aux5_29 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux5_49),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 2) from @RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2)
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
          from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_0.1)])),
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux5_29 from aux5_63)]));
      let aux5_65 : ℝ := @Rules.L false aux5_52;
      let aux5_66 := show (((0 : ℝ)) : ℝ) < aux5_52 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤
          (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux5_49),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 2) from @RealTerm.weaken ((0 : ℝ)) (@Rules.L false 2)
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
          from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_0.1)])),
          (show (((@Rules.L false 1) + (58 * (@Rules.L false 2))) : ℝ) < aux5_52
          from @Rules.compareLt false false false 58 0 1 (1 + log premise1) @Rules.one_rule
          (show ((288230376151711744 * 1) : ℝ) < (1 + log premise1) from by linarith only [
          (show ((450359894016524289 * 1) : ℝ) < (1 + log premise1) from by linarith only [
          (show ((450359894016524288 * 1) : ℝ) < aux5_10 from by linarith only [(show ((6871946625024 * 1) : ℝ) < aux5_11
          from by linarith only [(show ((104857600 * 1) : ℝ) < aux5_12 from aux5_57),
          (show ((65536 * aux5_12) : ℝ) < (aux5_11 + (1048576 * 1)) from ((@Rules.log_rules false aux5_11).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_11 aux5_54))]), (show ((65536 * aux5_11) : ℝ) < (aux5_10 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_10).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_10 aux5_58))]),
          (show ((1 + log premise1) : ℝ) = (1 + aux5_10) from aux5_59)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))];
      let aux5_67 := @Rules.compareLe false false false 4 0 aux5_52 aux5_28 aux5_66
          (show ((16 * aux5_52) : ℝ) ≤ aux5_28 from by linarith only [(show (aux5_9 : ℝ) < aux5_11 from aux5_53),
          (show (aux5_51 : ℝ) = (20 * aux5_52) from aux5_61.2.1), (show (((0 : ℝ)) : ℝ) ≤ aux5_2 from
          (@Rules.nat_rules (100 * (C + 1))).1), (show ((1048576 * aux5_2) : ℝ) ≤ aux5_9 from aux5_48),
          (show (aux5_51 : ℝ) ≤ aux5_28 from aux5_62), (show (aux5_11 : ℝ) ≤ aux5_52 from aux5_60)]);
      let aux5_68 := @liftLt false aux5_11 aux5_52 (@Rules.compareLt false false false 0 0 aux5_10 (1 + log premise1) aux5_58
          (show (aux5_10 : ℝ) < (1 + log premise1) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1 + log premise1) : ℝ) = (1 + aux5_10) from aux5_59)])) aux5_54;
      let aux5_69 := @chainSW ((0 : ℝ)) aux5_51 aux5_28 (show (((0 : ℝ)) : ℝ) < aux5_51 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux5_52 from aux5_66), (show (aux5_51 : ℝ) = (20 * aux5_52) from aux5_61.2.1)]) aux5_62;
      let aux5_70 := aux5_19.2.1 aux5_69;
      let aux5_71 : ℝ := c + log premise3 ^ C + log 2;
      let aux5_72 := @Asym.realNLe aux5_71 aux5_17 premise5;
      let aux5_73 : ℝ := c + log premise3 ^ C;
      let aux5_74 := @Rules.add_rule aux5_73 (log 2);
      let aux5_75 := aux5_19.1 (@RealTerm.weaken ((0 : ℝ)) aux5_28 aux5_69);
      let aux5_76 := ((@Rules.log_rules false aux5_17).2).1 aux5_75;
      let aux5_77 : ℝ := @Rules.L false aux5_73;
      let aux5_78 := @chainSW (4416 * 1) aux5_16 aux5_18 (@chainSW (4416 * 1) aux5_27 aux5_16
          (show ((4416 * 1) : ℝ) < aux5_27 from by linarith only [(show ((1104 * 1) : ℝ) < (25 * aux5_38) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux5_24 from aux5_64), (show ((1104 * 1) : ℝ) < (25 * aux5_41) from by linarith only [
          (show ((1104 * 1) : ℝ) < (25 * aux5_29) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤
          (@Rules.L false 1) from @RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux5_49),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_0.1),
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux5_29 from aux5_63)]),
          (show (aux5_41 : ℝ) = aux5_29 from aux5_46)]), (show (aux5_38 : ℝ) = (aux5_24 + aux5_41) from aux5_45)]),
          (show (aux5_27 : ℝ) = (100 * aux5_38) from aux5_40)]) (@RealTerm.eqGe aux5_16 aux5_27 aux5_37))
          (@RealTerm.eqGe aux5_18 aux5_16 aux5_19.2.2.1);
      let aux5_79 := show ((2883583993 * 1) : ℝ) < (10 * aux5_73) from by linarith only [
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_55), (show ((288358400 * 1) : ℝ) < aux5_71
          from @chainSW (288358400 * 1) aux5_17 aux5_71 (show ((288358400 * 1) : ℝ) < aux5_17 from by linarith only [
          (show ((4416 * 1) : ℝ) < aux5_18 from aux5_78), (show ((65536 * aux5_18) : ℝ) < (aux5_17 + (1048576 * 1))
          from aux5_76)]) (@RealTerm.weaken aux5_17 aux5_71 aux5_72)), (show (aux5_71 : ℝ) = (aux5_73 +
          (@Rules.L false 2)) from aux5_74)];
      let aux5_80 : ℝ := @Rules.L false aux5_71;
      show False from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_0.1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux5_9 : ℝ) < aux5_12 from aux5_15),
          (show (aux5_18 : ℝ) = aux5_16 from aux5_19.2.2.1), (show (aux5_2 : ℝ) = aux5_5 from aux5_20),
          (show (aux5_5 : ℝ) = (100 * aux5_21) from aux5_22), (show (aux5_23 : ℝ) = aux5_24
          from (((@Rules.pow_rules false (log premise3) C).2).2).1), (show (aux5_21 : ℝ) = ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 1 : ℝ) : ℝ))) from @Rules.nat_add C 1), (show (((0 : ℝ)) : ℝ) ≤ (((↑C : ℝ) : ℝ)) from aux5_25),
          (show ((((Nat.cast 1 : ℝ) : ℝ)) : ℝ) = 1 from aux5_26), (show (aux5_16 : ℝ) = aux5_27 from aux5_37),
          (show (aux5_27 : ℝ) = (100 * aux5_38) from aux5_40), (show (aux5_38 : ℝ) = (aux5_24 + aux5_41) from aux5_45),
          (show (aux5_41 : ℝ) = aux5_29 from aux5_46), (show ((1048576 * aux5_2) : ℝ) ≤ aux5_9 from aux5_48),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_24 from aux5_64), (show ((aux5_65 + (4 * (@Rules.L false 2))) : ℝ) ≤ aux5_29 from aux5_67),
          (show (aux5_12 : ℝ) < aux5_65 from aux5_68), (show (aux5_18 : ℝ) ≤ (aux5_23 + (2 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux5_17 (log premise3 ^ C) aux5_70
          (show (aux5_17 : ℝ) ≤ (4 * (log premise3 ^ C)) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_0.2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_17 : ℝ) < aux5_71 from aux5_72), (show (aux5_9 : ℝ) < aux5_12 from aux5_15),
          (show (aux5_18 : ℝ) = aux5_16 from aux5_19.2.2.1), (show (aux5_71 : ℝ) = (aux5_73 + (@Rules.L false 2)) from aux5_74),
          (show (aux5_73 : ℝ) = (c + (log premise3 ^ C)) from @Rules.add_rule c (log premise3 ^ C)),
          (show (aux5_16 : ℝ) = aux5_27 from aux5_37), (show (aux5_27 : ℝ) = (100 * aux5_38) from aux5_40),
          (show (aux5_38 : ℝ) = (aux5_24 + aux5_41) from aux5_45), (show (aux5_41 : ℝ) = aux5_29 from aux5_46),
          (show ((1048576 * c) : ℝ) ≤ aux5_9 from (@Asym.costSpecs aux5_9 1048576 c
          (@Asym.envelopeRight aux5_9 aux5_6 aux5_7 aux5_56)).1), (show ((65536 * aux5_18) : ℝ) < (aux5_17 + (1048576 * 1))
          from aux5_76), (show (((0 : ℝ)) : ℝ) ≤ aux5_24 from aux5_64), (show ((18446744073709551616 * 1) : ℝ) < aux5_73
          from @RealTerm.notLe aux5_73 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux5_73
          (18446744073709551616 * 1)) aux5_77 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux5_73 1 (show (((0 : ℝ)) : ℝ) < aux5_73 from by linarith only [
          (show ((2883583993 * 1) : ℝ) < (10 * aux5_73) from aux5_79), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux5_77 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux5_49),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_55), (show ((44153 * 1) : ℝ) < (10 * aux5_77) from by
          have normalize0 := (show (aux5_80 : ℝ) ≤ (aux5_77 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux5_71 aux5_73
              (@chainWS ((0 : ℝ)) aux5_17 aux5_71 aux5_75 aux5_72) (show (aux5_71 : ℝ) ≤ (2 * aux5_73) from by linarith only [
              (show (aux5_71 : ℝ) = (aux5_73 + (@Rules.L false 2)) from aux5_74),
              (show ((@Rules.L false 2) : ℝ) ≤ aux5_73 from by linarith only [(show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_55), (show ((2883583993 * 1) : ℝ) < (10 * aux5_73) from aux5_79),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_55),
              (show ((4416 * 1) : ℝ) < aux5_80 from @chainSW (4416 * 1) aux5_18 aux5_80 aux5_78 (@RealTerm.weaken aux5_18 aux5_80
              (@liftLt false aux5_17 aux5_71 aux5_72 aux5_70))), normalize0]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((aux5_65 + (4 *
              (@Rules.L false 2))) : ℝ) ≤ aux5_29 from aux5_67), (show (aux5_12 : ℝ) < aux5_65 from aux5_68)]))])))

lemma eventually_size (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C B₀ : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ sz : Size Q s C, B₀ ≤ sz.B := by
  filter_upwards [Scale.tendsto_b.eventually (slack_ok Q sa C B₀),
    Scale.tendsto_m_real.eventually (margin_ok Q.C C)] with s h mar
  obtain ⟨hle, hq', hb, hm, hp, hw, hC, hc⟩ := h s.m s.m_eq
  exact ⟨⟨slack C s.m, hq, hq', hb, hm, hp, hw, hC, hc,
    fun d => mar d.R d.R_lower⟩, hle⟩

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

/- Instantiate clock parameters for any seed scale `M` within bounds. -/
def params : Params where
  q := Q.q
  m := s.m
  M := M
  B := sz.B
  q_lower := sz.q_large
  B_lower := sz.q_le
  m_lower := sz.B_small.trans s.b_le_m
  M_lower := lo
  m_upper := sz.m_le
  M_upper := hi.trans sz.poly_le

/- All denominators can be cleared by β at the digit index. -/
set_option maxRecDepth 10000 in
lemma depth_le (d : Digit s) (hd : ¬ d.low) :
    ((sz.params lo hi)).r * ((sz.params lo hi)).d ≤ d.j := by
  have hj : s.N ≤ 2 * d.j := le_of_not_gt hd
  have h : 2 * (((sz.params lo hi)).r * ((sz.params lo hi)).d) ≤ s.m * s.b ^ 2 := by
    dsimp only [Params.d, Params.r, params]
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (s.m * s.b ^ 2) : ℝ) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := ((Nat.cast (2 * (sz.B ^ 400 * (2 * s.m * sz.B))) : ℝ) : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 := (@Asym.natNLe (2 * (sz.B ^ 400 * (2 * s.m * sz.B))) (s.m * s.b ^ 2) premise1).1;
        let aux1_5 : ℝ := ((↑s.m : ℝ) * (Nat.cast (s.b ^ 2) : ℝ) : ℝ);
        let aux1_6 : ℝ := ((Nat.cast (s.b ^ 2) : ℝ) : ℝ);
        let aux1_7 : ℝ := ((↑sz.B : ℝ) * (↑sz.B : ℝ) ^ 400 * (↑s.m : ℝ) : ℝ);
        let aux1_8 : ℝ := ((↑sz.B : ℝ) * (↑sz.B : ℝ) ^ 400 : ℝ);
        let aux1_9 : ℝ := ((↑sz.B : ℝ) ^ 400 : ℝ);
        let aux1_10 := ((((@Rules.mul_rules true (((↑sz.B : ℝ) : ℝ)) aux1_9).2).2).2).2;
        let aux1_11 : ℝ := ((↑sz.B : ℝ) * (↑sz.B : ℝ) ^ 400 * ((Nat.cast 2 : ℝ) * (↑s.m : ℝ)) : ℝ);
        let aux1_12 : ℝ := ((↑sz.B : ℝ) ^ 400 * ((Nat.cast (2 * s.m) : ℝ) * (↑sz.B : ℝ)) : ℝ);
        let aux1_13 : ℝ := ((Nat.cast (2 * s.m * sz.B) : ℝ) * (↑sz.B : ℝ) ^ 400 : ℝ);
        let aux1_14 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) * (Nat.cast (2 * s.m * sz.B) : ℝ) : ℝ);
        let aux1_15 : ℝ := ((Nat.cast (sz.B ^ 400 * (2 * s.m * sz.B)) : ℝ) : ℝ);
        let aux1_16 : ℝ := ((Nat.cast 2 : ℝ) * (Nat.cast (sz.B ^ 400 * (2 * s.m * sz.B)) : ℝ) : ℝ);
        let aux1_17 := @Rules.nat_mul 2 (sz.B ^ 400 * (2 * s.m * sz.B));
        let aux1_18 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) aux1_15 false 2 1 (@Rules.Scale.nat 2);
        let aux1_19 := show (((0 : ℝ)) : ℝ) < aux1_15 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_16
            from @chainSW ((0 : ℝ)) aux1_2 aux1_16 (@chainWS ((0 : ℝ)) aux1_0 aux1_2 ((@Rules.nat_rules
            (s.m * s.b ^ 2)).1) aux1_4) (@RealTerm.eqLe aux1_2 aux1_16 aux1_17)),
            (show (aux1_16 : ℝ) = (2 * aux1_15) from @Rules.Scale.linear aux1_16 aux1_15 false 2 0 aux1_18)];
        let aux1_20 := @Rules.nat_mul (sz.B ^ 400) (2 * s.m * sz.B);
        let aux1_21 : ℝ := ((Nat.cast (2 * s.m * sz.B) : ℝ) : ℝ);
        let aux1_22 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) : ℝ);
        let aux1_23 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) * ((Nat.cast (2 * s.m * sz.B) : ℝ) * 1) : ℝ);
        let aux1_24 : ℝ := ((Nat.cast (2 * s.m * sz.B) : ℝ) * 1 : ℝ);
        let aux1_25 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) * 1 : ℝ);
        let aux1_26 := @Monomial.Proof.single aux1_21;
        let aux1_27 := @Monomial.Proof.single aux1_22;
        let aux1_28 := @Monomial.Proof.dist aux1_21 aux1_22 aux1_9 aux1_14 aux1_13
            (@Monomial.Proof.join (((Nat.cast (2 * s.m * sz.B) : ℝ) * (Nat.cast (sz.B ^ 400) : ℝ) : ℝ)) aux1_14 aux1_23
            (@Monomial.Proof.merge aux1_21 aux1_22 aux1_24 aux1_25 aux1_23 aux1_26 aux1_27
            (@Monomial.Proof.takeR aux1_22 aux1_24 1 aux1_24 (@Monomial.Proof.right aux1_24)))
            (@Monomial.Proof.merge aux1_22 aux1_21 aux1_25 aux1_24 aux1_23 aux1_27 aux1_26
            (@Monomial.Proof.takeL aux1_22 1 aux1_24 aux1_24 (@Monomial.Proof.left aux1_24)))) (@Monomial.Proof.rfl' aux1_13)
            (@Rules.nat_pow sz.B 400);
        let aux1_29 : ℝ := ((Nat.cast (2 * s.m) : ℝ) * (↑sz.B : ℝ) : ℝ);
        let aux1_30 : ℝ := ((Nat.cast (2 * s.m * sz.B) : ℝ) * ((↑sz.B : ℝ) ^ 400 * 1) : ℝ);
        let aux1_31 : ℝ := ((↑sz.B : ℝ) ^ 400 * 1 : ℝ);
        let aux1_32 := @Monomial.Proof.single aux1_9;
        let aux1_33 := @Monomial.Proof.left aux1_31;
        let aux1_34 := @Monomial.Proof.dist aux1_9 aux1_21 aux1_29 aux1_13 aux1_12
            (@Monomial.Proof.join (((↑sz.B : ℝ) ^ 400 * (Nat.cast (2 * s.m * sz.B) : ℝ) : ℝ)) aux1_13 aux1_30
            (@Monomial.Proof.merge aux1_9 aux1_21 aux1_31 aux1_24 aux1_30 aux1_32 aux1_26
            (@Monomial.Proof.takeR aux1_21 aux1_31 1 aux1_31 (@Monomial.Proof.right aux1_31)))
            (@Monomial.Proof.merge aux1_21 aux1_9 aux1_24 aux1_31 aux1_30 aux1_26 aux1_32
            (@Monomial.Proof.takeL aux1_21 1 aux1_31 aux1_31 aux1_33))) (@Monomial.Proof.rfl' aux1_12)
            (@Rules.nat_mul (2 * s.m) sz.B);
        let aux1_35 : ℝ := ((Nat.cast (2 * s.m) : ℝ) : ℝ);
        let aux1_36 : ℝ := ((Nat.cast 2 : ℝ) * (↑s.m : ℝ) : ℝ);
        let aux1_37 : ℝ := ((↑sz.B : ℝ) * ((↑sz.B : ℝ) ^ 400 * ((Nat.cast (2 * s.m) : ℝ) * 1)) : ℝ);
        let aux1_38 : ℝ := ((↑sz.B : ℝ) * ((↑sz.B : ℝ) ^ 400 * 1) : ℝ);
        let aux1_39 : ℝ := ((Nat.cast (2 * s.m) : ℝ) * 1 : ℝ);
        let aux1_40 : ℝ := ((↑sz.B : ℝ) * 1 : ℝ);
        let aux1_41 := @Monomial.Proof.single (((↑sz.B : ℝ) : ℝ));
        let aux1_42 := @Monomial.Proof.single aux1_35;
        let aux1_43 : ℝ := ((↑sz.B : ℝ) ^ 400 * ((Nat.cast (2 * s.m) : ℝ) * 1) : ℝ);
        let aux1_44 := @Monomial.Proof.takeL aux1_9 1 aux1_39 aux1_39 (@Monomial.Proof.left aux1_39);
        let aux1_45 : ℝ := ((↑sz.B : ℝ) * ((Nat.cast (2 * s.m) : ℝ) * 1) : ℝ);
        let aux1_46 := @Monomial.Proof.rfl' aux1_11;
        let aux1_47 := @Rules.nat_mul 2 s.m;
        let aux1_48 := @Monomial.Proof.dist aux1_8 aux1_35 aux1_36 aux1_12 aux1_11
            (@Monomial.Proof.join (((↑sz.B : ℝ) * (↑sz.B : ℝ) ^ 400 * (Nat.cast (2 * s.m) : ℝ) : ℝ)) aux1_12 aux1_37
            (@Monomial.Proof.merge aux1_8 aux1_35 aux1_38 aux1_39 aux1_37 (@Monomial.Proof.merge
            (((↑sz.B : ℝ) : ℝ)) aux1_9 aux1_40 aux1_31 aux1_38 aux1_41 aux1_32
            (@Monomial.Proof.takeL (((↑sz.B : ℝ) : ℝ)) 1 aux1_31 aux1_31 aux1_33)) aux1_42
            (@Monomial.Proof.takeL (((↑sz.B : ℝ) : ℝ)) aux1_31 aux1_39 aux1_43 aux1_44))
            (@Monomial.Proof.merge aux1_9 aux1_29 aux1_31 aux1_45 aux1_37 aux1_32
            (@Monomial.Proof.merge aux1_35 (((↑sz.B : ℝ) : ℝ)) aux1_39 aux1_40 aux1_45 aux1_42 aux1_41
            (@Monomial.Proof.takeR (((↑sz.B : ℝ) : ℝ)) aux1_39 1 aux1_39 (@Monomial.Proof.right aux1_39)))
            (@Monomial.Proof.takeR (((↑sz.B : ℝ) : ℝ)) aux1_31 aux1_39 aux1_43 aux1_44))) aux1_46 aux1_47;
        let aux1_49 := @chainSW ((0 : ℝ)) aux1_12 aux1_11 (@chainSW ((0 : ℝ)) aux1_13 aux1_12 (@chainSW ((0 : ℝ)) aux1_14 aux1_13
            (@chainSW ((0 : ℝ)) aux1_15 aux1_14 aux1_19 (@RealTerm.eqLe aux1_15 aux1_14 aux1_20))
            (@RealTerm.eqLe aux1_14 aux1_13 aux1_28)) (@RealTerm.eqLe aux1_13 aux1_12 aux1_34))
            (@RealTerm.eqLe aux1_12 aux1_11 aux1_48);
        let aux1_50 := @Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ)) (((↑s.m : ℝ) : ℝ)) false 2 1 (@Rules.Scale.nat 2);
        let aux1_51 : ℝ := ((↑s.b : ℝ) ^ 2 : ℝ);
        let aux1_52 := (@Rules.npowLit true (((↑s.b : ℝ) : ℝ)) 2 rfl).2;
        let aux1_53 : ℝ := ((Nat.cast (sz.B ^ 500) : ℝ) : ℝ);
        let aux1_54 : ℝ := ((↑sz.B : ℝ) ^ 500 : ℝ);
        let aux1_55 := (@Rules.npowLit true (((↑sz.B : ℝ) : ℝ)) 500 rfl).2;
        let aux1_56 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_57 := @Rules.Scale.nat 1000000;
        let aux1_58 := show (((0 : ℝ)) : ℝ) < aux1_56 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_56 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_56 1 false 1000000 0 aux1_57)];
        let aux1_59 := @Asym.natLe 1000000 Q.q sz.q_large;
        let aux1_60 := @chainSW ((0 : ℝ)) aux1_56 (((↑Q.q : ℝ) : ℝ)) aux1_58 aux1_59;
        let aux1_61 := @Asym.natLe Q.q sz.B sz.q_le;
        let aux1_62 := @Rules.nat_pow sz.B 500;
        let aux1_63 := @chainSW ((0 : ℝ)) aux1_54 aux1_53 (aux1_55.1 (@chainSW ((0 : ℝ)) (((↑Q.q : ℝ) : ℝ))
            (((↑sz.B : ℝ) : ℝ)) aux1_60 aux1_61)) (@RealTerm.eqGe aux1_53 aux1_54 aux1_62);
        let aux1_64 := @Asym.natLe (sz.B ^ 500) s.b sz.B_small;
        let aux1_65 := aux1_52.1 (@chainSW ((0 : ℝ)) aux1_53 (((↑s.b : ℝ) : ℝ)) aux1_63 aux1_64);
        let aux1_66 := @Rules.nat_pow s.b 2;
        let aux1_67 := @Rules.nat_mul s.m (s.b ^ 2);
        let aux1_68 : ℝ := @Rules.L true aux1_54;
        let aux1_69 : ℝ := @Rules.L true aux1_53;
        let aux1_70 : ℝ := @Rules.L true aux1_5;
        let aux1_71 : ℝ := @Rules.L true aux1_16;
        let aux1_72 : ℝ := @Rules.L true (((↑sz.B : ℝ) : ℝ));
        let aux1_73 : ℝ := @Rules.L true aux1_15;
        let aux1_74 : ℝ := @Rules.L true aux1_14;
        let aux1_75 : ℝ := @Rules.L true (((↑s.b : ℝ) : ℝ));
        let aux1_76 : ℝ := @Rules.L true aux1_51;
        let aux1_77 : ℝ := @Rules.L true aux1_9;
        let aux1_78 : ℝ := ((↑s.m : ℝ) * (↑s.b : ℝ) ^ 2 : ℝ);
        let aux1_79 : ℝ := @Rules.L true aux1_78;
        let aux1_80 : ℝ := @Rules.L true aux1_11;
        let aux1_81 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_82 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux1_83 : ℝ := @Rules.L true aux1_56;
        let aux1_84 : ℝ := @Rules.Scale.K true 15625 1;
        let aux1_85 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_86 : ℝ := @Rules.L true (((↑Q.q : ℝ) : ℝ));
        let aux1_87 : ℝ := @Rules.L true aux1_8;
        let aux1_88 : ℝ := @Rules.L true aux1_36;
        let aux1_89 := ((((((@Rules.mul_rules true aux1_8 aux1_36).2).2).2).2).2).2;
        let aux1_90 : ℝ := @Rules.L true (((↑s.m : ℝ) : ℝ));
        let aux1_91 := @Rules.mul_rules true (((↑s.m : ℝ) : ℝ)) aux1_51;
        show False from by linarith only [(show (aux1_1 : ℝ) < aux1_3 from @liftLt true aux1_0 aux1_2 aux1_4
            (@chainSW ((0 : ℝ)) aux1_5 aux1_0 ((@Rules.mul_rules true (((↑s.m : ℝ) : ℝ)) aux1_6).1
            (@RealTerm.notLe (((↑s.m : ℝ) : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le (((↑s.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_7 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_8 (((↑s.m : ℝ) : ℝ))).2).2).2).2).2).1 (aux1_10.1 ((@Rules.nat_rules sz.B).1)
            ((@Rules.powEvenRules (((↑sz.B : ℝ) : ℝ)) 400 (@Rules.powEven 200)).1)))
            (show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_11 from aux1_49),
            (show (aux1_11 : ℝ) = (2 * aux1_7) from @Monomial.Proof.dist aux1_8 aux1_36 (2 * (((↑s.m : ℝ) : ℝ))) aux1_11
            (2 * aux1_7) aux1_46 (@Monomial.Proof.scale aux1_8 2 (((↑s.m : ℝ) : ℝ)) aux1_7 (@Monomial.Proof.rfl' aux1_7))
            (@Rules.Scale.linear aux1_36 (((↑s.m : ℝ) : ℝ)) false 2 0 aux1_50))]))) (@chainSW ((0 : ℝ)) aux1_51 aux1_6 aux1_65
            (@RealTerm.eqGe aux1_6 aux1_51 aux1_66))) (@RealTerm.eqGe aux1_0 aux1_5 aux1_67))),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
            (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_69 : ℝ) = aux1_68
            from @Rules.compareEq true aux1_53 aux1_54 aux1_62), (show (aux1_1 : ℝ) = aux1_70
            from @Rules.compareEq true aux1_0 aux1_5 aux1_67), (show (aux1_3 : ℝ) = aux1_71
            from @Rules.compareEq true aux1_2 aux1_16 aux1_17), (show (aux1_68 : ℝ) = (500 * aux1_72) from aux1_55.2.1),
            (show (aux1_73 : ℝ) = aux1_74 from @Rules.compareEq true aux1_15 aux1_14 aux1_20),
            (show (aux1_76 : ℝ) = (2 * aux1_75) from aux1_52.2.1), (show (aux1_77 : ℝ) = (400 * aux1_72)
            from (((@Rules.npowLit true (((↑sz.B : ℝ) : ℝ)) 400 rfl).2).2).1),
            (show (aux1_70 : ℝ) = aux1_79 from @Rules.compareEq true aux1_5 aux1_78
            (@Monomial.Proof.dist (((↑s.m : ℝ) : ℝ)) aux1_6 aux1_51 aux1_5 aux1_78 (@Monomial.Proof.rfl' aux1_5)
            (@Monomial.Proof.rfl' aux1_78) aux1_66)), (show (aux1_74 : ℝ) = aux1_80 from @Rules.compareEq true aux1_14 aux1_11
            (@eqComp aux1_14 aux1_12 aux1_11 (@eqFlip aux1_12 aux1_14 (@eqFlip aux1_14 aux1_12 (@eqComp aux1_14 aux1_13 aux1_12
            (@eqFlip aux1_13 aux1_14 (@eqFlip aux1_14 aux1_13 aux1_28)) aux1_34))) aux1_48)),
            (show (aux1_81 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
            (show (aux1_83 : ℝ) = aux1_82 from @Rules.Scale.liftUnit true aux1_56 false 1000000 1 aux1_57),
            (show (aux1_82 : ℝ) = ((6 * aux1_81) + aux1_84) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
            (show (aux1_84 : ℝ) = (6 * aux1_85) from @Rules.Scale.Kpower true 15625 6 5 rfl),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_85) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
            (show (aux1_83 : ℝ) ≤ aux1_86 from @liftLe true aux1_56 (((↑Q.q : ℝ) : ℝ)) aux1_59 aux1_58),
            (show (aux1_86 : ℝ) ≤ aux1_72 from @liftLe true (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux1_61 aux1_60),
            (show (aux1_80 : ℝ) = (aux1_87 + aux1_88) from aux1_89.2.2.2.2.1 aux1_49),
            (show (aux1_87 : ℝ) = (aux1_72 + aux1_77) from aux1_10.2.2.2.2.2.2.1 (@RealTerm.notLe aux1_8 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_11 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_8 ((0 : ℝ)))
            (@RealTerm.le ((0 : ℝ)) aux1_36) (@RealTerm.le aux1_11 ((0 : ℝ))) aux1_89.1
            (@chainWW ((0 : ℝ)) aux1_35 aux1_36 ((@Rules.nat_rules (2 * s.m)).1)
            (@RealTerm.eqLe aux1_35 aux1_36 aux1_47))) aux1_49))), (show (aux1_71 : ℝ) = (aux1_73 + aux1_81) from
            (@Rules.Scale.lift true aux1_16 aux1_15 false 2 1 aux1_18 rfl).1 aux1_19),
            (show (aux1_88 : ℝ) = (aux1_90 + aux1_81) from (@Rules.Scale.lift true aux1_36
            (((↑s.m : ℝ) : ℝ)) false 2 1 aux1_50 rfl).1 (@RealTerm.notLe (((↑s.m : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
            (@RealTerm.le (((↑s.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_7 ((0 : ℝ)) (((((((@Rules.mul_rules true aux1_8
            (((↑s.m : ℝ) : ℝ))).2).2).2).2).2).1 (aux1_10.1 ((@Rules.nat_rules sz.B).1) ((@Rules.powEvenRules
            (((↑sz.B : ℝ) : ℝ)) 400 (@Rules.powEven 200)).1))) (show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < aux1_11 from aux1_49), (show (aux1_11 : ℝ) = (2 * aux1_7)
            from @Monomial.Proof.dist aux1_8 aux1_36 (2 * (((↑s.m : ℝ) : ℝ))) aux1_11 (2 * aux1_7) aux1_46
            (@Monomial.Proof.scale aux1_8 2 (((↑s.m : ℝ) : ℝ)) aux1_7 (@Monomial.Proof.rfl' aux1_7))
            (@Rules.Scale.linear aux1_36 (((↑s.m : ℝ) : ℝ)) false 2 0 aux1_50))])))),
            (show (aux1_69 : ℝ) ≤ aux1_75 from @liftLe true aux1_53 (((↑s.b : ℝ) : ℝ)) aux1_64 aux1_63),
            (show (aux1_79 : ℝ) = (aux1_90 + aux1_76) from aux1_91.2.2.2.2.2.2.2.2.2.2.1 (aux1_91.1
            (@RealTerm.notLe (((↑s.m : ℝ) : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le (((↑s.m : ℝ) : ℝ)) ((0 : ℝ))) aux1_7 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_8 (((↑s.m : ℝ) : ℝ))).2).2).2).2).2).1 (aux1_10.1 ((@Rules.nat_rules sz.B).1)
            ((@Rules.powEvenRules (((↑sz.B : ℝ) : ℝ)) 400 (@Rules.powEven 200)).1)))
            (show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_11 from aux1_49),
            (show (aux1_11 : ℝ) = (2 * aux1_7) from @Monomial.Proof.dist aux1_8 aux1_36 (2 * (((↑s.m : ℝ) : ℝ))) aux1_11
            (2 * aux1_7) aux1_46 (@Monomial.Proof.scale aux1_8 2 (((↑s.m : ℝ) : ℝ)) aux1_7 (@Monomial.Proof.rfl' aux1_7))
            (@Rules.Scale.linear aux1_36 (((↑s.m : ℝ) : ℝ)) false 2 0 aux1_50))]))) aux1_65))]))
  exact Nat.le_of_mul_le_mul_left (h.trans hj) (by decide)

set_option maxRecDepth 10000 in
lemma total_error (d : Digit s) (n nw nb : ℕ)
    (hw : nw ≤ s.m ^ C) (hb : nb ≤ ((sz.params lo hi)).B ^ 3) :
    nw * (n * (nb * ((sz.params lo hi)).tol)) ≤ n * (1 / d.R) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  dsimp only [Params.tol, params] at hb ⊢
  exact (Classical.byContradiction (fun premise1 => @splitGuard (((↑sz.B : ℝ) ^ 40 : ℝ)) (4 *
      (@Rules.L false d.R)) (fun premise2 => let aux2_0 : ℝ := @Rules.L false (((↑s.m : ℝ) : ℝ));
      let aux2_1 : ℝ := @Rules.L false aux2_0;
      let aux2_2 : ℝ := (rexp (↑sz.B : ℝ) : ℝ);
      let aux2_3 : ℝ := @Rules.L false aux2_2;
      let aux2_4 : ℝ := @Rules.L false aux2_3;
      let aux2_5 : ℝ := ((↑s.m : ℝ) ^ 100 : ℝ);
      let aux2_6 := ((@Rules.npowLit false (((↑s.m : ℝ) : ℝ)) 100 rfl).2).2;
      let aux2_7 := @Rules.nat_rules s.m;
      let aux2_8 := @Rules.log_one_rule false;
      let aux2_9 : ℝ := @Rules.L false (((↑sz.B : ℝ) : ℝ));
      let aux2_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_11 := @Rules.Scale.nat 1000000;
      let aux2_12 := show (((0 : ℝ)) : ℝ) < aux2_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_10 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_10 1 false 1000000 0 aux2_11)];
      let aux2_13 := @Asym.natLe 1000000 Q.q sz.q_large;
      let aux2_14 := @chainSW ((0 : ℝ)) aux2_10 (((↑Q.q : ℝ) : ℝ)) aux2_12 aux2_13;
      let aux2_15 := @Asym.natLe Q.q sz.B sz.q_le;
      let aux2_16 := @chainSW ((0 : ℝ)) (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_14 aux2_15;
      let aux2_17 := @Rules.compareEq false aux2_3 (((↑sz.B : ℝ) : ℝ)) ((@Rules.exp_false (((↑sz.B : ℝ) : ℝ))).2);
      let aux2_18 := @Rules.log_two_false;
      let aux2_19 : ℝ := ((↑sz.B : ℝ) ^ 40 : ℝ);
      let aux2_20 : ℝ := @Rules.L false aux2_19;
      let aux2_21 := (@Rules.npowLit false (((↑sz.B : ℝ) : ℝ)) 40 rfl).2;
      let aux2_22 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_23 : ℝ := @Rules.L false aux2_10;
      let aux2_24 := @Rules.Scale.liftUnit false aux2_10 false 1000000 1 aux2_11;
      let aux2_25 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_26 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_27 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux2_28 := @Rules.Scale.K2 false;
      let aux2_29 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_30 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux2_31 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux2_32 : ℝ := @Rules.L false (((↑Q.q : ℝ) : ℝ));
      let aux2_33 := @liftLe false aux2_10 (((↑Q.q : ℝ) : ℝ)) aux2_13 aux2_12;
      let aux2_34 := @liftLe false (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_15 aux2_14;
      let aux2_35 : ℝ := @Rules.L false (@Rules.L false d.R);
      let aux2_36 := @Rules.compareLe false false false 0 2 aux2_19 (@Rules.L false d.R) (aux2_21.1 aux2_16) premise2;
      let aux2_37 := show (((0 : ℝ)) : ℝ) < (@Rules.L false d.R) from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux2_19 from aux2_21.1 aux2_16), (show (aux2_19 : ℝ) ≤ (4 * (@Rules.L false d.R)) from premise2)];
      let aux2_38 : ℝ := @Rules.L false aux2_5;
      let aux2_39 := @liftLe false d.R aux2_5 (Digit.R_upper d) (Digit.R_pos d);
      let aux2_40 : ℝ := @Rules.L false aux2_38;
      let aux2_41 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_18.2)];
      show False from by linarith only [(show (aux2_1 : ℝ) ≤ aux2_4 from @Rules.weak_le false aux2_0 aux2_3
          (@liftLe false (((↑s.m : ℝ) : ℝ)) aux2_2 sz.m_le (@RealTerm.notLe (((↑s.m : ℝ) : ℝ)) ((0 : ℝ)) (@revEq
          (@RealTerm.le (((↑s.m : ℝ) : ℝ)) ((0 : ℝ))) aux2_5 ((0 : ℝ)) (aux2_6.2 aux2_7.1)
          (@chainSW ((0 : ℝ)) d.R aux2_5 (Digit.R_pos d) (Digit.R_upper d))))) (@chainWW ((0 : ℝ)) (@Rules.L false 1) aux2_0
          (@RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux2_8) (@liftLe false 1 (((↑s.m : ℝ) : ℝ)) (aux2_7.2
          (@RealTerm.notLe (((↑s.m : ℝ) : ℝ)) ((0 : ℝ)) (@revEq (@RealTerm.le (((↑s.m : ℝ) : ℝ)) ((0 : ℝ))) aux2_5 ((0 : ℝ))
          (aux2_6.2 aux2_7.1) (@chainSW ((0 : ℝ)) d.R aux2_5 (Digit.R_pos d) (Digit.R_upper d))))) @Rules.one_rule))
          (@chainWW ((0 : ℝ)) aux2_9 aux2_4 (@chainWW ((0 : ℝ)) (@Rules.L false 1) aux2_9 (@RealTerm.eqGe
          (@Rules.L false 1) ((0 : ℝ)) aux2_8) (@liftLe false 1 (((↑sz.B : ℝ) : ℝ))
          ((@Rules.nat_rules sz.B).2 aux2_16) @Rules.one_rule)) (@RealTerm.eqGe aux2_4 aux2_9 aux2_17))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_18.1),
          (show (aux2_4 : ℝ) = aux2_9 from aux2_17), (show (aux2_20 : ℝ) = (40 * aux2_9) from aux2_21.2.1),
          (show (aux2_23 : ℝ) = aux2_22 from aux2_24), (show (aux2_22 : ℝ) = ((6 * aux2_25) + aux2_26) from aux2_27),
          (show (aux2_25 : ℝ) = (@Rules.L false 2) from aux2_28), (show (aux2_26 : ℝ) = (6 * aux2_29) from aux2_30),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_29) from aux2_31), (show (aux2_23 : ℝ) ≤ aux2_32 from aux2_33),
          (show (aux2_32 : ℝ) ≤ aux2_9 from aux2_34), (show (aux2_20 : ℝ) ≤ (aux2_35 + (2 * (@Rules.L false 2))) from aux2_36),
          (show (aux2_35 : ℝ) ≤ (aux2_1 + (7 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 7
          (@Rules.L false d.R) aux2_0 aux2_37 (show ((@Rules.L false d.R) : ℝ) ≤ (128 * aux2_0) from by linarith only [
          (show ((@Rules.L false d.R) : ℝ) ≤ aux2_38 from aux2_39), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_38 : ℝ) = (100 * aux2_0) from aux2_6.1), (show ((18446744073709551616 * 1) : ℝ) < aux2_38
          from @RealTerm.notLe aux2_38 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux2_38
          (18446744073709551616 * 1)) aux2_40 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux2_38 1 (@chainSW ((0 : ℝ))
          (@Rules.L false d.R) aux2_38 aux2_37 aux2_39)) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux2_40 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux2_8), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux2_41),
          (show ((87751 * 1) : ℝ) < (160 * aux2_40) from by linarith only [(show ((87751 * 1) : ℝ) < (160 * aux2_35)
          from by linarith only [(show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux2_41),
          (show ((17595 * 1) : ℝ) < (32 * aux2_20) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_9)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_32) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_23) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_22)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux2_25) from by linarith only [
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_18.1),
          (show (aux2_25 : ℝ) = (@Rules.L false 2) from aux2_28)]), (show ((61479 * 1) : ℝ) < (6400 * aux2_26)
          from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux2_29) from by linarith only [
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_18.1),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_29) from aux2_31)]),
          (show (aux2_26 : ℝ) = (6 * aux2_29) from aux2_30)]), (show (aux2_22 : ℝ) = ((6 * aux2_25) + aux2_26) from aux2_27)]),
          (show (aux2_23 : ℝ) = aux2_22 from aux2_24)]), (show (aux2_23 : ℝ) ≤ aux2_32 from aux2_33)]),
          (show (aux2_32 : ℝ) ≤ aux2_9 from aux2_34)]), (show (aux2_20 : ℝ) = (40 * aux2_9) from aux2_21.2.1)]),
          (show (aux2_20 : ℝ) ≤ (aux2_35 + (2 * (@Rules.L false 2))) from aux2_36)]),
          (show (aux2_35 : ℝ) ≤ aux2_40 from @liftLe false (@Rules.L false d.R) aux2_38 aux2_39 aux2_37)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]))]) (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux2_2 := @Rules.log_two_false;
      let aux2_3 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑s.m : ℝ) : ℝ);
      let aux2_4 : ℝ := @Rules.L false aux2_3;
      let aux2_5 : ℝ := ((↑s.m : ℝ) ^ C : ℝ);
      let aux2_6 : ℝ := @Rules.L false aux2_5;
      let aux2_7 : ℝ := @Rules.L false aux2_6;
      let aux2_8 := (@Rules.pow_rules false (((↑s.m : ℝ) : ℝ)) C).2;
      let aux2_9 : ℝ := (rexp (↑sz.B : ℝ) : ℝ);
      let aux2_10 : ℝ := @Rules.L false aux2_9;
      let aux2_11 : ℝ := @Rules.L false aux2_10;
      let aux2_12 : ℝ := @Rules.L false (((↑sz.B : ℝ) : ℝ));
      let aux2_13 := @Rules.compareEq false aux2_10 (((↑sz.B : ℝ) : ℝ)) ((@Rules.exp_false (((↑sz.B : ℝ) : ℝ))).2);
      let aux2_14 : ℝ := ((Nat.cast (s.m ^ C) : ℝ) : ℝ);
      let aux2_15 : ℝ := @Rules.L false aux2_14;
      let aux2_16 : ℝ := @Rules.L false aux2_15;
      let aux2_17 : ℝ := ((↑sz.B : ℝ) ^ 40 : ℝ);
      let aux2_18 : ℝ := @Rules.L false aux2_17;
      let aux2_19 := (@Rules.npowLit false (((↑sz.B : ℝ) : ℝ)) 40 rfl).2;
      let aux2_20 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_21 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_22 : ℝ := @Rules.L false aux2_21;
      let aux2_23 := @Rules.Scale.nat 1000000;
      let aux2_24 := @Rules.Scale.liftUnit false aux2_21 false 1000000 1 aux2_23;
      let aux2_25 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_26 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_27 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux2_28 := @Rules.Scale.K2 false;
      let aux2_29 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux2_30 : ℝ := @Rules.L false (((↑Q.q : ℝ) : ℝ));
      let aux2_31 := @Asym.natLe 1000000 Q.q sz.q_large;
      let aux2_32 := show (((0 : ℝ)) : ℝ) < aux2_21 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_21 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_21 1 false 1000000 0 aux2_23)];
      let aux2_33 := @liftLe false aux2_21 (((↑Q.q : ℝ) : ℝ)) aux2_31 aux2_32;
      let aux2_34 := @Asym.natLe Q.q sz.B sz.q_le;
      let aux2_35 := @chainSW ((0 : ℝ)) aux2_21 (((↑Q.q : ℝ) : ℝ)) aux2_32 aux2_31;
      let aux2_36 := @liftLe false (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_34 aux2_35;
      let aux2_37 : ℝ := ((↑s.m : ℝ) ^ 100 : ℝ);
      let aux2_38 := @Rules.nat_rules s.m;
      let aux2_39 : ℝ := @Rules.L false (((↑s.m : ℝ) : ℝ));
      let aux2_40 := @Rules.log_one_rule false;
      let aux2_41 := @chainSW ((0 : ℝ)) (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_35 aux2_34;
      let aux2_42 : ℝ := @Rules.L false (((↑nw : ℝ) : ℝ));
      let aux2_43 : ℝ := @Rules.L false aux2_42;
      let aux2_44 : ℝ := @Rules.L false (((↑nb : ℝ) : ℝ));
      let aux2_45 : ℝ := ((Nat.cast (sz.B ^ 3) : ℝ) : ℝ);
      let aux2_46 : ℝ := @Rules.L false aux2_45;
      let aux2_47 : ℝ := ((↑nb : ℝ) * rexp (-(↑sz.B : ℝ) ^ 40) : ℝ);
      let aux2_48 : ℝ := (rexp (-(↑sz.B : ℝ) ^ 40) : ℝ);
      let aux2_49 := ((((@Rules.mul_rules false (((↑nb : ℝ) : ℝ)) aux2_48).2).2).2).2;
      let aux2_50 : ℝ := (-(↑sz.B : ℝ) ^ 40 : ℝ);
      let aux2_51 := @Rules.exp_false aux2_50;
      let aux2_52 : ℝ := ((↑nw : ℝ) * ((↑nb : ℝ) * rexp (-(↑sz.B : ℝ) ^ 40)) : ℝ);
      let aux2_53 := (((((@Rules.mul_rules false (((↑nw : ℝ) : ℝ)) aux2_47).2).2).2).2).2;
      let aux2_54 := @Rules.nat_rules nw;
      let aux2_55 := @Rules.inv_rules false d.R;
      let aux2_56 := @Rules.Scale.linear (1 * d.R⁻¹) d.R⁻¹ false 1 0 (@Rules.Scale.left 1 d.R⁻¹ false 1 1 @Rules.Scale.one);
      let aux2_57 := @chainSW ((0 : ℝ)) d.R⁻¹ (1 * d.R⁻¹) (aux2_55.2.1 (Digit.R_pos d)) (@RealTerm.eqGe (1 * d.R⁻¹) d.R⁻¹ aux2_56);
      let aux2_58 := @Asym.realNLe aux2_52 (1 / d.R) premise1;
      let aux2_59 := @chainWS ((0 : ℝ)) (1 * d.R⁻¹) aux2_52 (@RealTerm.weaken ((0 : ℝ)) (1 * d.R⁻¹) aux2_57) aux2_58;
      let aux2_60 : ℝ := ((↑sz.B : ℝ) ^ 3 : ℝ);
      let aux2_61 : ℝ := @Rules.L false aux2_60;
      let aux2_62 : ℝ := @Rules.L false d.R⁻¹;
      let aux2_63 : ℝ := @Rules.L false (1 * d.R⁻¹);
      let aux2_64 : ℝ := @Rules.L false aux2_48;
      let aux2_65 := @Rules.neg_rule aux2_17;
      let aux2_66 := ((@Rules.log_rules false aux2_17).2).1 ((@Rules.powEvenRules (((↑sz.B : ℝ) : ℝ)) 40 (@Rules.powEven 20)).1);
      let aux2_67 : ℝ := @Rules.L false aux2_52;
      let aux2_68 : ℝ := @Rules.L false aux2_47;
      let aux2_69 : ℝ := @Rules.L false aux2_50;
      let aux2_70 := show ((17595 * 1) : ℝ) < (32 * aux2_18) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_12) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_30)
          from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_22) from by linarith only [
          (show ((3519 * 1) : ℝ) < (256 * aux2_20) from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux2_25)
          from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show (aux2_25 : ℝ) = (@Rules.L false 2) from aux2_28)]), (show ((61479 * 1) : ℝ) < (6400 * aux2_26)
          from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux2_0) from by linarith only [
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1)]),
          (show (aux2_26 : ℝ) = (6 * aux2_0) from aux2_29)]), (show (aux2_20 : ℝ) = ((6 * aux2_25) + aux2_26) from aux2_27)]),
          (show (aux2_22 : ℝ) = aux2_20 from aux2_24)]), (show (aux2_22 : ℝ) ≤ aux2_30 from aux2_33)]),
          (show (aux2_30 : ℝ) ≤ aux2_12 from aux2_36)]), (show (aux2_18 : ℝ) = (40 * aux2_12) from aux2_19.2.1)];
      let aux2_71 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2)];
      let aux2_72 := @Rules.compareLe false false false 0 2 aux2_17 aux2_42 (aux2_19.1 aux2_41)
          (show (aux2_17 : ℝ) ≤ (4 * aux2_42) from by linarith only [(show (aux2_44 : ℝ) ≤ aux2_46
          from @liftLe false (((↑nb : ℝ) : ℝ)) aux2_45 (@Asym.natLe nb (sz.B ^ 3) hb)
          (@RealTerm.notLe (((↑nb : ℝ) : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le (((↑nb : ℝ) : ℝ)) ((0 : ℝ))) aux2_47 ((0 : ℝ))
          (@skipGuard (@RealTerm.le (((↑nb : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux2_48)
          (@RealTerm.le aux2_47 ((0 : ℝ))) aux2_49.2.2.1 (@RealTerm.weaken ((0 : ℝ)) aux2_48 aux2_51.1))
          (@RealTerm.notLe aux2_47 ((0 : ℝ)) (@revLe (@RealTerm.le aux2_47 ((0 : ℝ))) aux2_52 ((0 : ℝ))
          (aux2_53.1 aux2_54.1) aux2_59))))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_46 : ℝ) = aux2_61 from @Rules.compareEq false aux2_45 aux2_60 (@Rules.nat_pow sz.B 3)),
          (show (aux2_63 : ℝ) = aux2_62 from @Rules.compareEq false (1 * d.R⁻¹) d.R⁻¹ aux2_56),
          (show (aux2_61 : ℝ) = (3 * aux2_12) from (((@Rules.npowLit false (((↑sz.B : ℝ) : ℝ)) 3 rfl).2).2).1),
          (show (aux2_62 : ℝ) = (-(@Rules.L false d.R)) from aux2_55.1), (show (aux2_64 : ℝ) = aux2_50 from aux2_51.2),
          (show (aux2_50 : ℝ) = (-aux2_17) from aux2_65), (show (aux2_18 : ℝ) = (40 * aux2_12) from aux2_19.2.1),
          (show ((65536 * aux2_18) : ℝ) < (aux2_17 + (1048576 * 1)) from aux2_66),
          (show (aux2_63 : ℝ) < aux2_67 from @liftLt false (1 * d.R⁻¹) aux2_52 aux2_58 aux2_57),
          (show (aux2_67 : ℝ) = (aux2_42 + aux2_68) from aux2_53.2.2.2.2.2.1 aux2_59),
          (show (aux2_68 : ℝ) = (aux2_44 + aux2_64) from aux2_49.2.2.2.2.2.2.1 (@RealTerm.notLe aux2_47 ((0 : ℝ)) (@revLe
          (@RealTerm.le aux2_47 ((0 : ℝ))) aux2_52 ((0 : ℝ)) (aux2_53.1 aux2_54.1) aux2_59))),
          (show ((18446744073709551616 * 1) : ℝ) < (-aux2_50) from @RealTerm.notLe (-aux2_50) (18446744073709551616 * 1) (@revLe
          (@RealTerm.le (-aux2_50) (18446744073709551616 * 1)) aux2_69 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false true false 0 64 aux2_50 1 (show (((0 : ℝ)) : ℝ) < (-aux2_50) from by linarith only [
          (show (aux2_50 : ℝ) < (-(34985984 * 1)) from by linarith only [(show ((34985984 * 1) : ℝ) < aux2_17
          from by linarith only [(show ((17595 * 1) : ℝ) < (32 * aux2_18) from aux2_70),
          (show ((65536 * aux2_18) : ℝ) < (aux2_17 + (1048576 * 1)) from aux2_66)]),
          (show (aux2_50 : ℝ) = (-aux2_17) from aux2_65)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))
          (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux2_69 from by linarith only [
          (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux2_40),
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux2_71), (show ((17595 * 1) : ℝ) < (32 * aux2_69)
          from by linarith only [(show ((17595 * 1) : ℝ) < (32 * aux2_18) from aux2_70),
          (show (aux2_69 : ℝ) = aux2_18 from @Rules.L_neg false aux2_17)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
          (show ((4 * (@Rules.L false d.R)) : ℝ) < aux2_17 from premise2)]);
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show (aux2_7 : ℝ) = aux2_4 from @Rules.compareEq false aux2_6 aux2_3 aux2_8.2.1),
          (show (aux2_11 : ℝ) = aux2_12 from aux2_13), (show (aux2_16 : ℝ) = aux2_4 from @Rules.compareEq false aux2_15 aux2_3
          (@eqComp aux2_15 aux2_6 aux2_3 (@Rules.compareEq false aux2_14 aux2_5 (@Rules.nat_pow s.m C)) aux2_8.2.1)),
          (show (aux2_18 : ℝ) = (40 * aux2_12) from aux2_19.2.1), (show (aux2_22 : ℝ) = aux2_20 from aux2_24),
          (show (aux2_20 : ℝ) = ((6 * aux2_25) + aux2_26) from aux2_27), (show (aux2_25 : ℝ) = (@Rules.L false 2) from aux2_28),
          (show (aux2_26 : ℝ) = (6 * aux2_0) from aux2_29), (show (aux2_22 : ℝ) ≤ aux2_30 from aux2_33),
          (show (aux2_30 : ℝ) ≤ aux2_12 from aux2_36), (show (aux2_7 : ℝ) ≤ aux2_11 from @Rules.weak_le false aux2_6 aux2_10
          (@liftLe false aux2_5 aux2_9 sz.poly_le (aux2_8.1 (@RealTerm.notLe (((↑s.m : ℝ) : ℝ)) ((0 : ℝ)) (@revEq
          (@RealTerm.le (((↑s.m : ℝ) : ℝ)) ((0 : ℝ))) aux2_37 ((0 : ℝ)) ((((@Rules.npowLit false
          (((↑s.m : ℝ) : ℝ)) 100 rfl).2).2).2 aux2_38.1) (@chainSW ((0 : ℝ)) d.R aux2_37 (Digit.R_pos d) (Digit.R_upper d))))))
          (@chainWW ((0 : ℝ)) aux2_3 aux2_6 ((((((@Rules.mul_rules false (((↑C : ℝ) : ℝ)) aux2_39).2).2).2).2).1
          ((@Rules.nat_rules C).1) (@chainWW ((0 : ℝ)) (@Rules.L false 1) aux2_39 (@RealTerm.eqGe
          (@Rules.L false 1) ((0 : ℝ)) aux2_40) (@liftLe false 1 (((↑s.m : ℝ) : ℝ)) (aux2_38.2
          (@RealTerm.notLe (((↑s.m : ℝ) : ℝ)) ((0 : ℝ)) (@revEq (@RealTerm.le (((↑s.m : ℝ) : ℝ)) ((0 : ℝ))) aux2_37 ((0 : ℝ))
          ((((@Rules.npowLit false (((↑s.m : ℝ) : ℝ)) 100 rfl).2).2).2 aux2_38.1)
          (@chainSW ((0 : ℝ)) d.R aux2_37 (Digit.R_pos d) (Digit.R_upper d))))) @Rules.one_rule)))
          (@RealTerm.eqGe aux2_6 aux2_3 aux2_8.2.1)) (@chainWW ((0 : ℝ)) aux2_12 aux2_11 (@chainWW ((0 : ℝ))
          (@Rules.L false 1) aux2_12 (@RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux2_40)
          (@liftLe false 1 (((↑sz.B : ℝ) : ℝ)) ((@Rules.nat_rules sz.B).2 aux2_41) @Rules.one_rule))
          (@RealTerm.eqGe aux2_11 aux2_12 aux2_13))), (show (aux2_18 : ℝ) ≤ (aux2_43 + (2 * (@Rules.L false 2))) from aux2_72),
          (show (aux2_43 : ℝ) ≤ aux2_16 from @liftLe false aux2_42 aux2_15 (@liftLe false (((↑nw : ℝ) : ℝ)) aux2_14
          (@Asym.natLe nw (s.m ^ C) hw) (@RealTerm.notLe (((↑nw : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
          (@RealTerm.le (((↑nw : ℝ) : ℝ)) ((0 : ℝ))) aux2_52 ((0 : ℝ)) (@skipGuard (@RealTerm.le (((↑nw : ℝ) : ℝ)) ((0 : ℝ)))
          (@RealTerm.le ((0 : ℝ)) aux2_47) (@RealTerm.le aux2_52 ((0 : ℝ))) aux2_53.2.1 (aux2_49.1 ((@Rules.nat_rules nb).1)
          (@RealTerm.weaken ((0 : ℝ)) aux2_48 aux2_51.1))) aux2_59))) (@RealTerm.notLe aux2_42 ((0 : ℝ)) (@revEq
          (@RealTerm.le aux2_42 ((0 : ℝ))) aux2_43 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux2_42 ((0 : ℝ)))
          (@RealTerm.le ((0 : ℝ)) aux2_42) (@RealTerm.eq aux2_43 ((0 : ℝ))) ((@Rules.log_rules false aux2_42).1)
          (@chainWW ((0 : ℝ)) (@Rules.L false 1) aux2_42 (@RealTerm.eqGe (@Rules.L false 1) ((0 : ℝ)) aux2_40)
          (@liftLe false 1 (((↑nw : ℝ) : ℝ)) (aux2_54.2 (@RealTerm.notLe (((↑nw : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
          (@RealTerm.le (((↑nw : ℝ) : ℝ)) ((0 : ℝ))) aux2_52 ((0 : ℝ)) (@skipGuard (@RealTerm.le (((↑nw : ℝ) : ℝ)) ((0 : ℝ)))
          (@RealTerm.le ((0 : ℝ)) aux2_47) (@RealTerm.le aux2_52 ((0 : ℝ))) aux2_53.2.1 (aux2_49.1 ((@Rules.nat_rules nb).1)
          (@RealTerm.weaken ((0 : ℝ)) aux2_48 aux2_51.1))) aux2_59))) @Rules.one_rule)))
          (show (((0 : ℝ)) : ℝ) < aux2_43 from by linarith only [(show ((87751 * 1) : ℝ) < (160 * aux2_43) from by linarith only [
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux2_71), (show ((17595 * 1) : ℝ) < (32 * aux2_18) from aux2_70),
          (show (aux2_18 : ℝ) ≤ (aux2_43 + (2 * (@Rules.L false 2))) from aux2_72)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))))])))

/- Width after summing over bits and scaling (exp B allowance for the number of bits). -/
set_option maxRecDepth 10000 in
lemma width_packet (j : ℕ) :
    j * Q.c - ((sz.params lo hi)).d * (((sz.params lo hi)).r * Q.c) + (((sz.params lo hi)).d + 1) * Q.C +
      (((((sz.params lo hi)).B : ℝ) ^ 2 + Job.widthGoal (sz.params lo hi) (((sz.params lo hi)).r * Q.c)) + ((sz.params lo hi)).B) ≤
    j * Q.c - sz.B := by
  change _ ≤ _ - (((sz.params lo hi)).B : ℝ)
  have h :
      (((sz.params lo hi)).d + 1) * Q.C + (((sz.params lo hi)).B : ℝ) ^ 2 + 2 * (((sz.params lo hi)).B : ℝ) +
          ((sz.params lo hi)).m * (((sz.params lo hi)).B : ℝ) ^ 200 ≤ ((sz.params lo hi)).m * (((sz.params lo hi)).r * Q.c) := by
    dsimp only [Params.d, Params.r, params]
    exact (Classical.byContradiction (fun premise1 => @splitGuard ((Q.c * (↑s.m : ℝ) * (↑sz.B : ℝ) ^ 400 : ℝ)) (16 *
        (((↑sz.B : ℝ) * Q.C * (↑s.m : ℝ) : ℝ))) (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K true 5 1;
        let aux2_1 : ℝ := ((↑sz.B : ℝ)⁻¹ : ℝ);
        let aux2_2 : ℝ := @Rules.L true aux2_1;
        let aux2_3 : ℝ := (1 * (↑sz.B : ℝ)⁻¹ : ℝ);
        let aux2_4 : ℝ := @Rules.L true aux2_3;
        let aux2_5 := @Rules.Scale.linear aux2_3 aux2_1 false 1 0 (@Rules.Scale.left 1 aux2_1 false 1 1 @Rules.Scale.one);
        let aux2_6 : ℝ := @Rules.L true (((↑sz.B : ℝ) : ℝ));
        let aux2_7 := @Rules.inv_rules true (((↑sz.B : ℝ) : ℝ));
        let aux2_8 : ℝ := ((↑sz.B : ℝ) ^ 400 : ℝ);
        let aux2_9 : ℝ := @Rules.L true aux2_8;
        let aux2_10 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) : ℝ);
        let aux2_11 : ℝ := @Rules.L true aux2_10;
        let aux2_12 := @Rules.nat_pow sz.B 400;
        let aux2_13 := (@Rules.npowLit true (((↑sz.B : ℝ) : ℝ)) 400 rfl).2;
        let aux2_14 : ℝ := ((↑s.m : ℝ) * ((Nat.cast (sz.B ^ 400) : ℝ) * Q.c) : ℝ);
        let aux2_15 : ℝ := @Rules.L true aux2_14;
        let aux2_16 : ℝ := (Q.c * (↑s.m : ℝ) * (↑sz.B : ℝ) ^ 400 : ℝ);
        let aux2_17 : ℝ := @Rules.L true aux2_16;
        let aux2_18 : ℝ := (Q.c * (↑s.m : ℝ) : ℝ);
        let aux2_19 : ℝ := (Q.c * ((↑s.m : ℝ) * ((Nat.cast (sz.B ^ 400) : ℝ) * 1)) : ℝ);
        let aux2_20 : ℝ := (Q.c * ((↑s.m : ℝ) * 1) : ℝ);
        let aux2_21 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) * 1 : ℝ);
        let aux2_22 : ℝ := ((↑s.m : ℝ) * 1 : ℝ);
        let aux2_23 := @Monomial.Proof.single Q.c;
        let aux2_24 := @Monomial.Proof.single (((↑s.m : ℝ) : ℝ));
        let aux2_25 := @Monomial.Proof.single aux2_10;
        let aux2_26 : ℝ := ((↑s.m : ℝ) * ((Nat.cast (sz.B ^ 400) : ℝ) * 1) : ℝ);
        let aux2_27 := @Monomial.Proof.takeL (((↑s.m : ℝ) : ℝ)) 1 aux2_21 aux2_21 (@Monomial.Proof.left aux2_21);
        let aux2_28 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) * Q.c : ℝ);
        let aux2_29 : ℝ := (Q.c * ((Nat.cast (sz.B ^ 400) : ℝ) * 1) : ℝ);
        let aux2_30 : ℝ := @Rules.Scale.K true 2 1;
        let aux2_31 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux2_32 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux2_33 : ℝ := @Rules.L true aux2_32;
        let aux2_34 := @Rules.Scale.nat 1000000;
        let aux2_35 : ℝ := @Rules.Scale.K true 15625 1;
        let aux2_36 : ℝ := @Rules.L true (((↑Q.q : ℝ) : ℝ));
        let aux2_37 := @Asym.natLe 1000000 Q.q sz.q_large;
        let aux2_38 := show (((0 : ℝ)) : ℝ) < aux2_32 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux2_32 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_32 1 false 1000000 0 aux2_34)];
        let aux2_39 := @Asym.natLe Q.q sz.B sz.q_le;
        let aux2_40 := @chainSW ((0 : ℝ)) aux2_32 (((↑Q.q : ℝ) : ℝ)) aux2_38 aux2_37;
        let aux2_41 := @chainSW ((0 : ℝ)) (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_40 aux2_39;
        let aux2_42 := @chainSW ((0 : ℝ)) aux2_1 aux2_3 (aux2_7.2.1 aux2_41) (@RealTerm.eqGe aux2_3 aux2_1 aux2_5);
        let aux2_43 : ℝ := @Rules.L true aux2_28;
        let aux2_44 := @Rules.mul_rules true aux2_10 Q.c;
        let aux2_45 := @chainSW ((0 : ℝ)) aux2_3 Q.c aux2_42 sz.c_lower;
        let aux2_46 := aux2_44.1 (@chainSW ((0 : ℝ)) aux2_8 aux2_10 (aux2_13.1 aux2_41)
            (@RealTerm.eqGe aux2_10 aux2_8 aux2_12)) aux2_45;
        let aux2_47 : ℝ := @Rules.L true (((↑s.m : ℝ) : ℝ));
        let aux2_48 := @Rules.mul_rules true (((↑s.m : ℝ) : ℝ)) aux2_28;
        let aux2_49 := @chainSW ((0 : ℝ)) 2 (((↑s.m : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
            (@Rules.Scale.nat 2))]) (@Asym.natLe 2 s.m (Scale.m_ge s));
        let aux2_50 : ℝ := ((↑sz.B : ℝ) * Q.C : ℝ);
        let aux2_51 : ℝ := @Rules.L true aux2_50;
        let aux2_52 := @Rules.nat_rules sz.B;
        let aux2_53 : ℝ := ((↑sz.B : ℝ) * Q.C * (↑s.m : ℝ) : ℝ);
        let aux2_54 : ℝ := @Rules.L true aux2_53;
        let aux2_55 := ((((((@Rules.mul_rules true aux2_50 (((↑s.m : ℝ) : ℝ))).2).2).2).2).2).2;
        let aux2_56 := (@Rules.mul_rules true aux2_18 aux2_8).1 ((@Rules.mul_rules true Q.c (((↑s.m : ℝ) : ℝ))).1 aux2_45 aux2_49)
            (aux2_13.1 aux2_41);
        let aux2_57 := show (((0 : ℝ)) : ℝ) < aux2_53 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux2_16 from aux2_56),
            (show (aux2_16 : ℝ) ≤ (16 * aux2_53) from premise2)];
        show False from by linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_0) from
            (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
            (show (aux2_4 : ℝ) = aux2_2 from @Rules.compareEq true aux2_3 aux2_1 aux2_5),
            (show (aux2_2 : ℝ) = (-aux2_6) from aux2_7.1), (show (aux2_11 : ℝ) = aux2_9
            from @Rules.compareEq true aux2_10 aux2_8 aux2_12), (show (aux2_9 : ℝ) = (400 * aux2_6) from aux2_13.2.1),
            (show (aux2_15 : ℝ) = aux2_17 from @Rules.compareEq true aux2_14 aux2_16
            (@Monomial.Proof.dist aux2_18 aux2_10 aux2_8 aux2_14 aux2_16 (@Monomial.Proof.join ((Q.c * (↑s.m : ℝ) * (Nat.cast
            (sz.B ^ 400) : ℝ) : ℝ)) aux2_14 aux2_19 (@Monomial.Proof.merge aux2_18 aux2_10 aux2_20 aux2_21 aux2_19
            (@Monomial.Proof.merge Q.c (((↑s.m : ℝ) : ℝ)) (Q.c * 1) aux2_22 aux2_20 aux2_23 aux2_24
            (@Monomial.Proof.takeL Q.c 1 aux2_22 aux2_22 (@Monomial.Proof.left aux2_22))) aux2_25
            (@Monomial.Proof.takeL Q.c aux2_22 aux2_21 aux2_26 aux2_27)) (@Monomial.Proof.merge
            (((↑s.m : ℝ) : ℝ)) aux2_28 aux2_22 aux2_29 aux2_19 aux2_24 (@Monomial.Proof.merge aux2_10 Q.c aux2_21
            (Q.c * 1) aux2_29 aux2_25 aux2_23 (@Monomial.Proof.takeR Q.c aux2_21 1 aux2_21 (@Monomial.Proof.right aux2_21)))
            (@Monomial.Proof.takeR Q.c aux2_22 aux2_21 aux2_26 aux2_27))) (@Monomial.Proof.rfl' aux2_16) aux2_12)),
            (show (aux2_30 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
            (show (aux2_33 : ℝ) = aux2_31 from @Rules.Scale.liftUnit true aux2_32 false 1000000 1 aux2_34),
            (show (aux2_31 : ℝ) = ((6 * aux2_30) + aux2_35) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
            (show (aux2_35 : ℝ) = (6 * aux2_0) from @Rules.Scale.Kpower true 15625 6 5 rfl),
            (show (aux2_33 : ℝ) ≤ aux2_36 from @liftLe true aux2_32 (((↑Q.q : ℝ) : ℝ)) aux2_37 aux2_38),
            (show (aux2_36 : ℝ) ≤ aux2_6 from @liftLe true (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_39 aux2_40),
            (show (aux2_4 : ℝ) ≤ (@Rules.L true Q.c) from @liftLe true aux2_3 Q.c sz.c_lower aux2_42),
            (show (aux2_43 : ℝ) = (aux2_11 + (@Rules.L true Q.c)) from aux2_44.2.2.2.2.2.2.2.2.2.2.1 aux2_46),
            (show (aux2_15 : ℝ) = (aux2_47 + aux2_43) from aux2_48.2.2.2.2.2.2.2.2.2.2.1 (aux2_48.1 aux2_49 aux2_46)),
            (show (aux2_51 : ℝ) ≤ (aux2_6 + (@Rules.L true Q.C)) from (@Rules.weak_mul_rules true (((↑sz.B : ℝ) : ℝ)) Q.C).2
            (aux2_52.2 aux2_41)), (show (aux2_54 : ℝ) = (aux2_51 + aux2_47) from aux2_55.2.2.2.2.1 aux2_57),
            (show (aux2_17 : ℝ) ≤ (aux2_54 + (4 * (@Rules.L true 2))) from @Rules.compareLe true false false 0 4 aux2_16 aux2_53
            aux2_56 premise2), (show ((@Rules.L true Q.C) : ℝ) ≤ aux2_6 from @liftLe true Q.C (((↑sz.B : ℝ) : ℝ)) sz.C_le
            (@RealTerm.notLe Q.C ((0 : ℝ)) (@revLe (@RealTerm.le Q.C ((0 : ℝ))) aux2_50 ((0 : ℝ)) (((((((@Rules.mul_rules true
            (((↑sz.B : ℝ) : ℝ)) Q.C).2).2).2).2).2).1 aux2_52.1) (@RealTerm.notLe aux2_50 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux2_50 ((0 : ℝ))) aux2_53 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux2_50 ((0 : ℝ)))
            (@RealTerm.le ((0 : ℝ)) (((↑s.m : ℝ) : ℝ))) (@RealTerm.le aux2_53 ((0 : ℝ))) aux2_55.1
            ((@Rules.nat_rules s.m).1)) aux2_57)))))]) (fun premise2 => let aux2_0 : ℝ := (1 * (↑sz.B : ℝ)⁻¹ : ℝ);
        let aux2_1 : ℝ := @Rules.L true aux2_0;
        let aux2_2 : ℝ := ((↑sz.B : ℝ)⁻¹ : ℝ);
        let aux2_3 := @Rules.inv_rules true (((↑sz.B : ℝ) : ℝ));
        let aux2_4 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux2_5 := @Rules.Scale.nat 1000000;
        let aux2_6 := show (((0 : ℝ)) : ℝ) < aux2_4 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux2_4 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_4 1 false 1000000 0 aux2_5)];
        let aux2_7 := @Asym.natLe 1000000 Q.q sz.q_large;
        let aux2_8 := @chainSW ((0 : ℝ)) aux2_4 (((↑Q.q : ℝ) : ℝ)) aux2_6 aux2_7;
        let aux2_9 := @Asym.natLe Q.q sz.B sz.q_le;
        let aux2_10 := @chainSW ((0 : ℝ)) (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_8 aux2_9;
        let aux2_11 := @Rules.Scale.linear aux2_0 aux2_2 false 1 0 (@Rules.Scale.left 1 aux2_2 false 1 1 @Rules.Scale.one);
        let aux2_12 := @chainSW ((0 : ℝ)) aux2_2 aux2_0 (aux2_3.2.1 aux2_10) (@RealTerm.eqGe aux2_0 aux2_2 aux2_11);
        let aux2_13 := @liftLe true aux2_0 Q.c sz.c_lower aux2_12;
        let aux2_14 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
        let aux2_15 : ℝ := @Rules.L true aux2_2;
        let aux2_16 := @Rules.compareEq true aux2_0 aux2_2 aux2_11;
        let aux2_17 : ℝ := @Rules.L true (((↑sz.B : ℝ) : ℝ));
        let aux2_18 : ℝ := ((↑sz.B : ℝ) ^ 400 : ℝ);
        let aux2_19 : ℝ := @Rules.L true aux2_18;
        let aux2_20 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) : ℝ);
        let aux2_21 : ℝ := @Rules.L true aux2_20;
        let aux2_22 := @Rules.nat_pow sz.B 400;
        let aux2_23 := @Rules.compareEq true aux2_20 aux2_18 aux2_22;
        let aux2_24 := (@Rules.npowLit true (((↑sz.B : ℝ) : ℝ)) 400 rfl).2;
        let aux2_25 : ℝ := ((↑s.m : ℝ) * ((Nat.cast (sz.B ^ 400) : ℝ) * Q.c) : ℝ);
        let aux2_26 : ℝ := @Rules.L true aux2_25;
        let aux2_27 : ℝ := (Q.c * (↑s.m : ℝ) * (↑sz.B : ℝ) ^ 400 : ℝ);
        let aux2_28 : ℝ := @Rules.L true aux2_27;
        let aux2_29 : ℝ := (Q.c * (↑s.m : ℝ) : ℝ);
        let aux2_30 : ℝ := (Q.c * ((↑s.m : ℝ) * ((Nat.cast (sz.B ^ 400) : ℝ) * 1)) : ℝ);
        let aux2_31 : ℝ := (Q.c * ((↑s.m : ℝ) * 1) : ℝ);
        let aux2_32 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) * 1 : ℝ);
        let aux2_33 : ℝ := ((↑s.m : ℝ) * 1 : ℝ);
        let aux2_34 := @Monomial.Proof.single Q.c;
        let aux2_35 := @Monomial.Proof.single (((↑s.m : ℝ) : ℝ));
        let aux2_36 := @Monomial.Proof.single aux2_20;
        let aux2_37 : ℝ := ((↑s.m : ℝ) * ((Nat.cast (sz.B ^ 400) : ℝ) * 1) : ℝ);
        let aux2_38 := @Monomial.Proof.takeL (((↑s.m : ℝ) : ℝ)) 1 aux2_32 aux2_32 (@Monomial.Proof.left aux2_32);
        let aux2_39 : ℝ := ((Nat.cast (sz.B ^ 400) : ℝ) * Q.c : ℝ);
        let aux2_40 : ℝ := (Q.c * ((Nat.cast (sz.B ^ 400) : ℝ) * 1) : ℝ);
        let aux2_41 := @Monomial.Proof.dist aux2_29 aux2_20 aux2_18 aux2_25 aux2_27
            (@Monomial.Proof.join ((Q.c * (↑s.m : ℝ) * (Nat.cast (sz.B ^ 400) : ℝ) : ℝ)) aux2_25 aux2_30
            (@Monomial.Proof.merge aux2_29 aux2_20 aux2_31 aux2_32 aux2_30 (@Monomial.Proof.merge Q.c (((↑s.m : ℝ) : ℝ))
            (Q.c * 1) aux2_33 aux2_31 aux2_34 aux2_35 (@Monomial.Proof.takeL Q.c 1 aux2_33 aux2_33
            (@Monomial.Proof.left aux2_33))) aux2_36 (@Monomial.Proof.takeL Q.c aux2_33 aux2_32 aux2_37 aux2_38))
            (@Monomial.Proof.merge (((↑s.m : ℝ) : ℝ)) aux2_39 aux2_33 aux2_40 aux2_30 aux2_35
            (@Monomial.Proof.merge aux2_20 Q.c aux2_32 (Q.c * 1) aux2_40 aux2_36 aux2_34
            (@Monomial.Proof.takeR Q.c aux2_32 1 aux2_32 (@Monomial.Proof.right aux2_32)))
            (@Monomial.Proof.takeR Q.c aux2_33 aux2_32 aux2_37 aux2_38))) (@Monomial.Proof.rfl' aux2_27) aux2_22;
        let aux2_42 := @Rules.compareEq true aux2_25 aux2_27 aux2_41;
        let aux2_43 : ℝ := @Rules.Scale.K true 2 1;
        let aux2_44 := @Rules.Scale.K2 true;
        let aux2_45 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux2_46 : ℝ := @Rules.L true aux2_4;
        let aux2_47 := @Rules.Scale.liftUnit true aux2_4 false 1000000 1 aux2_5;
        let aux2_48 : ℝ := @Rules.Scale.K true 15625 1;
        let aux2_49 := @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl;
        let aux2_50 : ℝ := @Rules.Scale.K true 5 1;
        let aux2_51 := @Rules.Scale.Kpower true 15625 6 5 rfl;
        let aux2_52 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
        let aux2_53 : ℝ := @Rules.L true (((↑Q.q : ℝ) : ℝ));
        let aux2_54 := @liftLe true aux2_4 (((↑Q.q : ℝ) : ℝ)) aux2_7 aux2_6;
        let aux2_55 : ℝ := @Rules.L true (((↑s.m : ℝ) : ℝ));
        let aux2_56 := @Asym.natLe 2 s.m (Scale.m_ge s);
        let aux2_57 := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
        let aux2_58 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (2 : ℝ) = (2 * 1) from aux2_57)];
        let aux2_59 := @liftLe true 2 (((↑s.m : ℝ) : ℝ)) aux2_56 aux2_58;
        let aux2_60 := @liftLe true (((↑Q.q : ℝ) : ℝ)) (((↑sz.B : ℝ) : ℝ)) aux2_9 aux2_8;
        let aux2_61 : ℝ := @Rules.L true aux2_39;
        let aux2_62 := @Rules.mul_rules true aux2_20 Q.c;
        let aux2_63 := @chainSW ((0 : ℝ)) aux2_0 Q.c aux2_12 sz.c_lower;
        let aux2_64 := aux2_62.1 (@chainSW ((0 : ℝ)) aux2_18 aux2_20 (aux2_24.1 aux2_10)
            (@RealTerm.eqGe aux2_20 aux2_18 aux2_22)) aux2_63;
        let aux2_65 := aux2_62.2.2.2.2.2.2.2.2.2.2.1 aux2_64;
        let aux2_66 := @Rules.mul_rules true (((↑s.m : ℝ) : ℝ)) aux2_39;
        let aux2_67 := @chainSW ((0 : ℝ)) 2 (((↑s.m : ℝ) : ℝ)) aux2_58 aux2_56;
        let aux2_68 := aux2_66.2.2.2.2.2.2.2.2.2.2.1 (aux2_66.1 aux2_67 aux2_64);
        let aux2_69 := (@Rules.mul_rules true aux2_29 aux2_18).1 ((@Rules.mul_rules true Q.c
            (((↑s.m : ℝ) : ℝ))).1 aux2_63 aux2_67) (aux2_24.1 aux2_10);
        let aux2_70 : ℝ := (((Nat.cast (2 * s.m * sz.B) : ℝ) + 1) * Q.C + (↑sz.B : ℝ) ^ 2 + 2 * (↑sz.B : ℝ) + (↑s.m : ℝ) *
            (↑sz.B : ℝ) ^ 200 : ℝ);
        let aux2_71 : ℝ := (((Nat.cast (2 * s.m * sz.B) : ℝ) + 1) * Q.C + (↑sz.B : ℝ) ^ 2 + 2 * (↑sz.B : ℝ) : ℝ);
        let aux2_72 : ℝ := ((↑s.m : ℝ) * (↑sz.B : ℝ) ^ 200 : ℝ);
        let aux2_73 : ℝ := (((Nat.cast (2 * s.m * sz.B) : ℝ) + 1) * Q.C + (↑sz.B : ℝ) ^ 2 : ℝ);
        let aux2_74 : ℝ := (2 * (↑sz.B : ℝ) : ℝ);
        let aux2_75 : ℝ := (((Nat.cast (2 * s.m * sz.B) : ℝ) + 1) * Q.C : ℝ);
        let aux2_76 : ℝ := ((↑sz.B : ℝ) ^ 2 : ℝ);
        let aux2_77 : ℝ := (Q.C * (Nat.cast (2 * s.m * sz.B) : ℝ) : ℝ);
        let aux2_78 : ℝ := ((Nat.cast (2 * s.m * sz.B) : ℝ) + 1 : ℝ);
        let aux2_79 : ℝ := ((Nat.cast (2 * s.m * sz.B) : ℝ) : ℝ);
        let aux2_80 : ℝ := (Q.C * (((Nat.cast (2 * s.m * sz.B) : ℝ) + 1) * 1) : ℝ);
        let aux2_81 : ℝ := (((Nat.cast (2 * s.m * sz.B) : ℝ) + 1) * 1 : ℝ);
        let aux2_82 := @Monomial.Proof.single Q.C;
        let aux2_83 := @Monomial.Proof.single aux2_78;
        let aux2_84 := @Monomial.Proof.rfl' aux2_77;
        let aux2_85 := @Monomial.Proof.rfl' 1;
        let aux2_86 : ℝ := (Q.C * ((Nat.cast (2 * s.m) : ℝ) * (↑sz.B : ℝ)) : ℝ);
        let aux2_87 : ℝ := ((Nat.cast (2 * s.m) : ℝ) * (↑sz.B : ℝ) : ℝ);
        let aux2_88 : ℝ := ((↑sz.B : ℝ) * Q.C * ((Nat.cast 2 : ℝ) * (↑s.m : ℝ)) : ℝ);
        let aux2_89 : ℝ := ((↑sz.B : ℝ) * Q.C : ℝ);
        let aux2_90 : ℝ := ((Nat.cast (2 * s.m) : ℝ) : ℝ);
        let aux2_91 : ℝ := ((Nat.cast 2 : ℝ) * (↑s.m : ℝ) : ℝ);
        let aux2_92 : ℝ := ((↑sz.B : ℝ) * (Q.C * ((Nat.cast (2 * s.m) : ℝ) * 1)) : ℝ);
        let aux2_93 : ℝ := ((↑sz.B : ℝ) * (Q.C * 1) : ℝ);
        let aux2_94 : ℝ := ((Nat.cast (2 * s.m) : ℝ) * 1 : ℝ);
        let aux2_95 : ℝ := ((↑sz.B : ℝ) * 1 : ℝ);
        let aux2_96 := @Monomial.Proof.single (((↑sz.B : ℝ) : ℝ));
        let aux2_97 := @Monomial.Proof.single aux2_90;
        let aux2_98 : ℝ := (Q.C * ((Nat.cast (2 * s.m) : ℝ) * 1) : ℝ);
        let aux2_99 := @Monomial.Proof.takeL Q.C 1 aux2_94 aux2_94 (@Monomial.Proof.left aux2_94);
        let aux2_100 : ℝ := ((↑sz.B : ℝ) * ((Nat.cast (2 * s.m) : ℝ) * 1) : ℝ);
        let aux2_101 := @Monomial.Proof.rfl' aux2_88;
        let aux2_102 : ℝ := ((↑sz.B : ℝ) * Q.C * (↑s.m : ℝ) : ℝ);
        let aux2_103 : ℝ := ((↑sz.B : ℝ) ^ 200 : ℝ);
        let aux2_104 : ℝ := @Rules.L true aux2_103;
        let aux2_105 := (@Rules.npowLit true (((↑sz.B : ℝ) : ℝ)) 200 rfl).2;
        let aux2_106 : ℝ := ((↑sz.B : ℝ) ^ 200 * 1 : ℝ);
        let aux2_107 := @Monomial.Proof.single aux2_103;
        let aux2_108 := @Monomial.Proof.right aux2_106;
        let aux2_109 : ℝ := ((↑s.m : ℝ) * ((↑sz.B : ℝ) ^ 200 * 1) : ℝ);
        let aux2_110 : ℝ := @Rules.L true aux2_72;
        let aux2_111 := @Rules.mul_rules true (((↑s.m : ℝ) : ℝ)) aux2_103;
        let aux2_112 := aux2_111.1 aux2_67 (aux2_105.1 aux2_10);
        let aux2_113 := aux2_111.2.2.2.2.2.2.2.2.2.2.1 aux2_112;
        let aux2_114 : ℝ := @Rules.L true aux2_76;
        show False from by linarith only [(show (aux2_1 : ℝ) ≤ (@Rules.L true Q.c) from aux2_13),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux2_14),
            (show (aux2_1 : ℝ) = aux2_15 from aux2_16), (show (aux2_15 : ℝ) = (-aux2_17) from aux2_3.1),
            (show (aux2_21 : ℝ) = aux2_19 from aux2_23), (show (aux2_19 : ℝ) = (400 * aux2_17) from aux2_24.2.1),
            (show (aux2_26 : ℝ) = aux2_28 from aux2_42), (show (aux2_43 : ℝ) = (@Rules.L true 2) from aux2_44),
            (show (aux2_46 : ℝ) = aux2_45 from aux2_47), (show (aux2_45 : ℝ) = ((6 * aux2_43) + aux2_48) from aux2_49),
            (show (aux2_48 : ℝ) = (6 * aux2_50) from aux2_51), (show ((594 *
            (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_50) from aux2_52), (show (aux2_46 : ℝ) ≤ aux2_53 from aux2_54),
            (show ((@Rules.L true 2) : ℝ) ≤ aux2_55 from aux2_59), (show (aux2_53 : ℝ) ≤ aux2_17 from aux2_60),
            (show (aux2_61 : ℝ) = (aux2_21 + (@Rules.L true Q.c)) from aux2_65),
            (show (aux2_26 : ℝ) = (aux2_55 + aux2_61) from aux2_68), (show (aux2_28 : ℝ) ≤ (aux2_17 + (4 *
            (@Rules.L true 2))) from @Rules.compareLe true false false 0 4 aux2_27 (((↑sz.B : ℝ) : ℝ)) aux2_69
            (show (aux2_27 : ℝ) ≤ (16 * (((↑sz.B : ℝ) : ℝ))) from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (Q.C : ℝ) ≤ (((↑sz.B : ℝ) : ℝ)) from sz.C_le),
            (show (aux2_25 : ℝ) < aux2_70 from @Asym.realNLe aux2_70 aux2_25 premise1),
            (show (aux2_70 : ℝ) = (aux2_71 + aux2_72) from @Rules.add_rule aux2_71 aux2_72),
            (show (aux2_71 : ℝ) = (aux2_73 + aux2_74) from @Rules.add_rule aux2_73 aux2_74),
            (show (aux2_73 : ℝ) = (aux2_75 + aux2_76) from @Rules.add_rule aux2_75 aux2_76),
            (show (aux2_74 : ℝ) = (2 * (((↑sz.B : ℝ) : ℝ))) from @Rules.Scale.linear aux2_74 (((↑sz.B : ℝ) : ℝ)) false 2 0
            (@Rules.Scale.left 2 (((↑sz.B : ℝ) : ℝ)) false 2 1 (@Rules.Scale.nat 2))),
            (show (aux2_25 : ℝ) = aux2_27 from aux2_41), (show (aux2_75 : ℝ) = (aux2_77 + Q.C)
            from @Monomial.Proof.dist Q.C aux2_78 (aux2_79 + 1) aux2_75 (aux2_77 + Q.C)
            (@Monomial.Proof.join ((Q.C * ((Nat.cast (2 * s.m * sz.B) : ℝ) + 1) : ℝ)) aux2_75 aux2_80
            (@Monomial.Proof.merge Q.C aux2_78 (Q.C * 1) aux2_81 aux2_80 aux2_82 aux2_83
            (@Monomial.Proof.takeL Q.C 1 aux2_81 aux2_81 (@Monomial.Proof.left aux2_81)))
            (@Monomial.Proof.merge aux2_78 Q.C aux2_81 (Q.C * 1) aux2_80 aux2_83 aux2_82
            (@Monomial.Proof.takeR Q.C aux2_81 1 aux2_81 (@Monomial.Proof.right aux2_81))))
            (@Monomial.Proof.add Q.C aux2_79 1 aux2_77 Q.C aux2_84 (@Monomial.Proof.join (Q.C * 1) Q.C (Q.C * 1)
            (@Monomial.Proof.merge Q.C 1 (Q.C * 1) 1 (Q.C * 1) aux2_82 aux2_85 (@Monomial.Proof.right (Q.C * 1))) aux2_82))
            (@Rules.add_rule aux2_79 1)), (show (aux2_77 : ℝ) = aux2_86 from @Monomial.Proof.dist Q.C aux2_79 aux2_87 aux2_77
            aux2_86 aux2_84 (@Monomial.Proof.rfl' aux2_86) (@Rules.nat_mul (2 * s.m) sz.B)),
            (show (aux2_86 : ℝ) = aux2_88 from @Monomial.Proof.dist aux2_89 aux2_90 aux2_91 aux2_86 aux2_88
            (@Monomial.Proof.join (((↑sz.B : ℝ) * Q.C * (Nat.cast (2 * s.m) : ℝ) : ℝ)) aux2_86 aux2_92
            (@Monomial.Proof.merge aux2_89 aux2_90 aux2_93 aux2_94 aux2_92 (@Monomial.Proof.merge (((↑sz.B : ℝ) : ℝ)) Q.C aux2_95
            (Q.C * 1) aux2_93 aux2_96 aux2_82 (@Monomial.Proof.takeL (((↑sz.B : ℝ) : ℝ)) 1 (Q.C * 1) (Q.C * 1)
            (@Monomial.Proof.left (Q.C * 1)))) aux2_97 (@Monomial.Proof.takeL (((↑sz.B : ℝ) : ℝ))
            (Q.C * 1) aux2_94 aux2_98 aux2_99)) (@Monomial.Proof.merge Q.C aux2_87 (Q.C * 1) aux2_100 aux2_92 aux2_82
            (@Monomial.Proof.merge aux2_90 (((↑sz.B : ℝ) : ℝ)) aux2_94 aux2_95 aux2_100 aux2_97 aux2_96
            (@Monomial.Proof.takeR (((↑sz.B : ℝ) : ℝ)) aux2_94 1 aux2_94 (@Monomial.Proof.right aux2_94)))
            (@Monomial.Proof.takeR (((↑sz.B : ℝ) : ℝ)) (Q.C * 1) aux2_94 aux2_98 aux2_99))) aux2_101 (@Rules.nat_mul 2 s.m)),
            (show (aux2_88 : ℝ) = (2 * aux2_102) from @Monomial.Proof.dist aux2_89 aux2_91 (2 * (((↑s.m : ℝ) : ℝ))) aux2_88
            (2 * aux2_102) aux2_101 (@Monomial.Proof.scale aux2_89 2 (((↑s.m : ℝ) : ℝ)) aux2_102 (@Monomial.Proof.rfl' aux2_102))
            (@Rules.Scale.linear aux2_91 (((↑s.m : ℝ) : ℝ)) false 2 0 (@Rules.Scale.left (((Nat.cast 2 : ℝ) : ℝ))
            (((↑s.m : ℝ) : ℝ)) false 2 1 (@Rules.Scale.nat 2)))), (show ((18446744073709551616 * 1) : ℝ) < aux2_103
            from @RealTerm.notLe aux2_103 (18446744073709551616 * 1) (@revLe
            (@RealTerm.le aux2_103 (18446744073709551616 * 1)) aux2_104 ((@Rules.L true 1) + (64 * (@Rules.L true 2)))
            (@Rules.compareLe true false false 0 64 aux2_103 1 (aux2_105.1 aux2_10))
            (show (((@Rules.L true 1) + (64 * (@Rules.L true 2))) : ℝ) < aux2_104 from by linarith only [
            (show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)),
            (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux2_14),
            (show ((31875 * 1) : ℝ) ≤ (8 * aux2_104) from by linarith only [(show ((1275 * 1) : ℝ) ≤ (64 * aux2_17)
            from by linarith only [(show ((1275 * 1) : ℝ) ≤ (64 * aux2_53) from by linarith only [
            (show ((1275 * 1) : ℝ) ≤ (64 * aux2_46) from by linarith only [(show ((1275 * 1) : ℝ) ≤ (64 * aux2_45)
            from by linarith only [(show (1 : ℝ) ≤ aux2_43 from @chainWW 1 (@Rules.L true 2) aux2_43 (@RealTerm.eqGe
            (@Rules.L true 2) 1 aux2_14) (@RealTerm.eqGe aux2_43 (@Rules.L true 2) aux2_44)),
            (show ((891 * 1) : ℝ) ≤ (64 * aux2_48) from by linarith only [(show ((297 * 1) : ℝ) ≤ (128 * aux2_50)
            from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux2_14),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_50) from aux2_52)]),
            (show (aux2_48 : ℝ) = (6 * aux2_50) from aux2_51)]), (show (aux2_45 : ℝ) = ((6 * aux2_43) + aux2_48) from aux2_49)]),
            (show (aux2_46 : ℝ) = aux2_45 from aux2_47)]), (show (aux2_46 : ℝ) ≤ aux2_53 from aux2_54)]),
            (show (aux2_53 : ℝ) ≤ aux2_17 from aux2_60)]), (show (aux2_104 : ℝ) = (200 * aux2_17) from aux2_105.2.1)]),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((2 * aux2_103) : ℝ) ≤ aux2_72
            from @Project.posLe aux2_103 (2 * 1) (((↑s.m : ℝ) : ℝ)) (2 * aux2_103) aux2_72
            (@Monomial.Proof.scale aux2_103 2 1 aux2_103 (@Monomial.Proof.join aux2_106 aux2_103 aux2_106
            (@Monomial.Proof.merge aux2_103 1 aux2_106 1 aux2_106 aux2_107 aux2_85 aux2_108) aux2_107))
            (@Monomial.Proof.join (((↑sz.B : ℝ) ^ 200 * (↑s.m : ℝ) : ℝ)) aux2_72 aux2_109
            (@Monomial.Proof.merge aux2_103 (((↑s.m : ℝ) : ℝ)) aux2_106 aux2_33 aux2_109 aux2_107 aux2_35
            (@Monomial.Proof.takeR (((↑s.m : ℝ) : ℝ)) aux2_106 1 aux2_106 aux2_108))
            (@Monomial.Proof.merge (((↑s.m : ℝ) : ℝ)) aux2_103 aux2_33 aux2_106 aux2_109 aux2_35 aux2_107
            (@Monomial.Proof.takeL (((↑s.m : ℝ) : ℝ)) 1 aux2_106 aux2_106 (@Monomial.Proof.left aux2_106)))) (aux2_105.1 aux2_10)
            (@chainWW (2 * 1) 2 (((↑s.m : ℝ) : ℝ)) (@RealTerm.eqGe 2 (2 * 1) aux2_57) aux2_56)),
            (show ((8 * aux2_72) : ℝ) < aux2_27 from @RealTerm.notLe aux2_27 (8 * aux2_72) (@revLe
            (@RealTerm.le aux2_27 (8 * aux2_72)) aux2_28 (aux2_110 + (3 * (@Rules.L true 2)))
            (@Rules.compareLe true false false 0 3 aux2_27 aux2_72 aux2_69)
            (show ((aux2_110 + (3 * (@Rules.L true 2))) : ℝ) < aux2_28 from by linarith only [
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_50) from aux2_52),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux2_14),
            (show (aux2_1 : ℝ) = aux2_15 from aux2_16), (show (aux2_15 : ℝ) = (-aux2_17) from aux2_3.1),
            (show (aux2_21 : ℝ) = aux2_19 from aux2_23), (show (aux2_104 : ℝ) = (200 * aux2_17) from aux2_105.2.1),
            (show (aux2_19 : ℝ) = (400 * aux2_17) from aux2_24.2.1), (show (aux2_26 : ℝ) = aux2_28 from aux2_42),
            (show (aux2_43 : ℝ) = (@Rules.L true 2) from aux2_44), (show (aux2_46 : ℝ) = aux2_45 from aux2_47),
            (show (aux2_45 : ℝ) = ((6 * aux2_43) + aux2_48) from aux2_49), (show (aux2_48 : ℝ) = (6 * aux2_50) from aux2_51),
            (show (aux2_46 : ℝ) ≤ aux2_53 from aux2_54), (show (aux2_53 : ℝ) ≤ aux2_17 from aux2_60),
            (show (aux2_1 : ℝ) ≤ (@Rules.L true Q.c) from aux2_13), (show (aux2_110 : ℝ) = (aux2_55 + aux2_104) from aux2_113),
            (show (aux2_61 : ℝ) = (aux2_21 + (@Rules.L true Q.c)) from aux2_65),
            (show (aux2_26 : ℝ) = (aux2_55 + aux2_61) from aux2_68)]))), (show ((16 * aux2_102) : ℝ) < aux2_27 from premise2),
            (show (aux2_76 : ℝ) < aux2_72 from @RealTerm.notLe aux2_72 aux2_76 (@revLe
            (@RealTerm.le aux2_72 aux2_76) aux2_110 aux2_114 (@Rules.compareLe true false false 0 0 aux2_72 aux2_76 aux2_112)
            (show (aux2_114 : ℝ) < aux2_110 from by linarith only [(show ((@Rules.L true 2) : ℝ) ≤ aux2_55 from aux2_59),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux2_14),
            (show (aux2_104 : ℝ) = (200 * aux2_17) from aux2_105.2.1), (show (aux2_114 : ℝ) = (2 * aux2_17)
            from (((@Rules.npowLit true (((↑sz.B : ℝ) : ℝ)) 2 rfl).2).2).1),
            (show (aux2_43 : ℝ) = (@Rules.L true 2) from aux2_44), (show (aux2_46 : ℝ) = aux2_45 from aux2_47),
            (show (aux2_45 : ℝ) = ((6 * aux2_43) + aux2_48) from aux2_49), (show (aux2_48 : ℝ) = (6 * aux2_50) from aux2_51),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_50) from aux2_52), (show (aux2_46 : ℝ) ≤ aux2_53 from aux2_54),
            (show (aux2_53 : ℝ) ≤ aux2_17 from aux2_60), (show (aux2_110 : ℝ) = (aux2_55 + aux2_104) from aux2_113)])))]))])))
  unfold Job.widthGoal
  linear_combination h

end

lemma bits_le_exp : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L false (((↑sz.B : ℝ) : ℝ));
      let aux1_1 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_2 : ℝ := (rexp (↑sz.B : ℝ) : ℝ);
      let aux1_3 : ℝ := @Rules.L false aux1_2;
      let aux1_4 := @Rules.exp_false (((↑sz.B : ℝ) : ℝ));
      let aux1_5 : ℝ := ((↑sz.B : ℝ) ^ 3 : ℝ);
      let aux1_6 : ℝ := @Rules.L false aux1_5;
      show False from by linarith only [(show ((65536 * aux1_0) : ℝ) < ((((↑sz.B : ℝ) : ℝ)) + (1048576 * 1))
          from ((@Rules.log_rules false (((↑sz.B : ℝ) : ℝ))).2).1 ((@Rules.nat_rules sz.B).1)),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_1 : ℝ) ≤ (((↑Q.q : ℝ) : ℝ))
          from @Asym.natLe 1000000 Q.q sz.q_large), (show ((((↑Q.q : ℝ) : ℝ)) : ℝ) ≤ (((↑sz.B : ℝ) : ℝ))
          from @Asym.natLe Q.q sz.B sz.q_le), (show (aux1_1 : ℝ) = (1000000 * 1)
          from @Rules.Scale.linear aux1_1 1 false 1000000 0 (@Rules.Scale.nat 1000000)),
          (show (aux1_3 : ℝ) = (((↑sz.B : ℝ) : ℝ)) from aux1_4.2), (show (aux1_6 : ℝ) = (3 * aux1_0)
          from (((@Rules.npowLit false (((↑sz.B : ℝ) : ℝ)) 3 rfl).2).2).1),
          (show (aux1_3 : ℝ) < aux1_6 from @liftLt false aux1_2 aux1_5 (@Asym.realNLe aux1_5 aux1_2 premise1) aux1_4.1)]))

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Packet.lean -/
section

/- # Applying job results to seed packets

After bit decomposition and pad preparation, we have the inputs to all the jobs.
We explain, for one packet and one lane, how to use job results (one job per bit).
Scaling and summing over bits gives a packet correction with a tag-test guarantee
that **subtracting it zeroes out** the scaled packet in a neighborhood of horizontal
momentum 1. This uses not only job correctness, but also the bank property (a packet
vanishes outside its output sector and within the sector agrees with a product).

Job results will be obtained at some *later* state, so we allow for that already in
this file. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/- Packet correction contract. Here `w` is the original packet signal (in one lane)
and `z` the correction. -/
structure Correct (Q : DigitPrime K) {s : Scale Q.q sa} (d : Digit s) (B : ℕ)
    {E : Type} (V : View Plane E) {ι : Type} [Finite ι]
    (lows : ι → Low Q E) (w z : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (z e) (d.j * Q.c - B)
  peel : (V.withLows lows).Knows Q.q (Q.red s.N ∘ z) (fun P => max (P 0) 0)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (P : Momentum) (h : P.ClockHoriz) :
    A.Pass s.m (t.eval (Q.β d.j • w - z)) P

/- Inputs for a batch of jobs. -/
structure Batch (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) where
  sz : Size Q s C
  base : State
  bank : SeedBank K n base.E
  o : Sig n base.E (𝓞 K)
  valid : bank.Valid Q.q s.m C base.view o
  bits : Bits Q (sz.params valid.M_lower valid.M_upper) C s.b base.view n bank.x bank.Ux

lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  rw [Momentum.s, show axis = EuclideanSpace.single 0 1 by ext i; fin_cases i <;> simp]

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}

private lemma beta_tag_ne {k E : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E)
    (r : ℕ) : t.red (Q.β r) ≠ 0 := by
  apply ne_zero_of_dvd_ne_zero (pow_ne_zero r t.q_ne)
  rw [← Nat.cast_pow, ← map_natCast t.red]
  exact map_dvd _ (Q.red_eq_zero.mp (by rw [map_natCast, ZMod.natCast_self]))

namespace Batch

variable (b : Batch Q s C n)

/- Clock parameters. -/
abbrev p : Params := b.sz.params b.valid.M_lower b.valid.M_upper

/- Starting state for all the jobs. -/
abbrev start : State where
  E := b.base.E × b.bits.Fresh
  view := b.base.view.prod b.bits.fresh

/- Log width allowance for the scale of low letters. -/
abbrev η : ℝ := b.p.r * Q.c

/- One job. -/
def job (a : b.bank.W) (j : Fin n) (k : b.bits.Bit) :
    Job b.p (Q.β b.p.r) b.start.E where
  Ix := b.bank.Ix (b.bank.key a)
  Iy := b.bank.Iy a
  Iw := b.bank.Iw a
  triple := b.valid.sectors a
  Ux := b.bank.Ux (b.bank.key a)
  Uy := b.bank.Uy a
  wx := b.valid.x_wall _
  wy := b.valid.y_wall _
  y := b.bank.y a j ∘ Prod.fst
  bit := b.bits.bit (b.bank.key a) j k
  pad := b.bits.pad (b.bank.key a) j k
  bit_idem e := by
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> simp [h]

section
variable (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)

private lemma job_low (i : Fin b.p.B) :
    (b.job a j k).low i = (b.bits.low (b.bank.key a, j, k, i)).x :=
  funext fun _ => (b.bits.low_x ..).symm

lemma held : (b.job a j k).Held b.start.view := by
  refine ⟨(b.valid.holds_y a j).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1), ?_⟩
  have hb := b.bits.bit_held (b.bank.key a) j k
  have hp := b.bits.pad_held (b.bank.key a) j k
  intro l
  cases l with
  | bit => exact hb
  | pad i => exact hp i
  | low i => exact hb.map₂ (hp i) (fun x y => _ * x + y)

lemma small : (b.job a j k).Small b.η := by
  have le : (b.p.B : ℝ) ^ 2 ≤ (b.p.B : ℝ) ^ 3 := by
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast (le_trans (by decide) b.p.q_lower).trans b.p.B_lower
  refine ⟨fun e => (b.valid.width_y a j _).mono b.sz.width_le, fun l e => ?_⟩
  cases l with
  | bit =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    change WidthLE (b.bits.bit (b.bank.key a) j k e) _
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> rw [h]
    · exact .zero
    · exact WidthLE.one.mono (by positivity)
  | pad i =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    exact (b.bits.pad_width (b.bank.key a) j k i e).mono le
  | low i =>
    simp only [Job.letter, Letter.cost, Nat.cast_one, one_mul]
    rw [job_low]
    exact (b.bits.low_width _ _).mono (add_le_add le le_rfl)

end

variable {T : State}

/- Low signals pulled to a later stage. -/
abbrev lows (f : Hom b.start T) (k : Bits.Idx b.bank.X n b.bits.Bit b.p) : Low Q T.E :=
  (b.bits.low k).comap f

/- Passing back to initial labels. -/
def back (f : Hom b.start T) : T.E → b.base.E :=
  Prod.fst ∘ f

lemma base_le (f : Hom b.start T) : b.base.view.comap (b.back f) ≤ T.center :=
  fun _ _ _ h => (f.map h).1.1

/- Chunk supplying the tag-one condition on a low letter. -/
private lemma chunk (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T)
    {k' : Type} [Field k'] {A : SpectralAlgebra k' s.m}
    (t : TagTest Q s A T.E) (ht : t.Good T.view (b.lows f)) :
    ∃ i : Fin b.p.B, ∀ P : Momentum,
      ↑(b.p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * b.p.b : ℝ) →
      A.Pass 1 (t.eval (((b.job a j k).comap f).low i)) P := by
  have hl := s.regL.subset (s.regL.core_subset t.mem)
  obtain ⟨i, hi⟩ := b.bits.cover t.l hl.1 hl.2
  refine ⟨i, fun P h₁ h₂ => ?_⟩
  have eq : (P.s.toReal : EReal) = P.s := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) h₂)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁)
  have h₄ : 4 * b.p.b ≤ 8 * b.p.b :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold Params.b; positivity)
  rw [← eq, EReal.coe_le_coe_iff] at h₁ h₂
  obtain ⟨mem, gap⟩ := hi _ h₁ (h₂.trans h₄)
  change A.Pass 1 (t.eval ((b.job a j k).low i ∘ f)) P
  rw [job_low]
  apply ht.low (b.bank.key a, j, k, i) eq.symm (interior_subset (mem _ _ _))
  rw [Low.dest, lows, Low.v_comap, b.bits.low_v,
    Momentum.coord_smul, coord_axis, ← eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  exact lt_trans (by norm_num) gap

/- Peel input: pads are available after reading lows. -/
private lemma pads (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T) (i : Fin b.p.B) :
    (T.view.withLows (b.lows f)).center.Holds
      !₂[b.p.V, 0] (((b.job a j k).comap f).pad i) := by
  have at_pad := b.bits.pad_at (b.bank.key a) j k i
  rw [← b.bits.withLows_eq] at at_pad
  rw [show !₂[b.p.V, 0] = b.p.V • axis by ext i; fin_cases i <;> simp]
  exact at_pad.holds.pull (f := f) (by
    simp only [View.center_withLows, View.comap_withLows]
    exact View.withLows_mono _ f.map)

/- Multiplier that clears the γ denominator (and applies the digit-index scaling). -/
abbrev u (d : Digit s) : 𝓞 K := Q.quotPow d.j b.p.r b.p.d

/- Take the job results `r`, linearly combine and scale by `u`. -/
def combine (d : Digit s) (r : b.bits.Bit → 𝓞 K) : 𝓞 K :=
  b.u d * ∑ k, b.bits.c k * r k

/- Endpoint cancellation: write scaled packet minus correction as a linear combination
of errors, one for agreement in the seed bank and one per job. -/
private lemma endpoint_identity
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K) :
    Q.β d.j • (b.bank.w a j ∘ b.back f) - (b.combine d ∘ r) =
      Q.β d.j •
        ((b.bank.w a j - b.bank.x (b.bank.key a) j * b.bank.y a j) ∘ b.back f) +
      b.u d • ∑ k, b.bits.c k •
        (fun e => Q.β b.p.r ^ b.p.d *
          ((b.job a j k).bit (f e) * b.bank.y a j (b.back f e)) - r e k) := by
  have hu : b.u d * Q.β b.p.r ^ b.p.d = Q.β d.j :=
    Q.quotPow_mul (b.sz.depth_le _ _ d hd)
  funext e
  have rep : (∑ k, b.bits.c k * (b.job a j k).bit (f e)) =
      b.bank.x (b.bank.key a) j (b.back f e) :=
    b.bits.rep _ _ _
  simp only [combine, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
  have rearr (c g x y z : 𝓞 K) : c * (g * (x * y) - z) = g * ((c * x) * y) - c * z := by
    ring
  simp_rw [rearr]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, rep, ← hu]
  ring

/- Packet correctness in a later state. -/
lemma correct
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K)
    (hr : ∀ k, ((b.job a j k).comap f).Success T.view b.η (fun e => r e k)) :
    Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) (b.combine d ∘ r) where
  width e := by
    refine WidthLE.mono ?_ (b.sz.width_packet b.valid.M_lower b.valid.M_upper d.j)
    refine (Q.width_quotPow _ _ _).mul (WidthLE.sum_of_card ?_ ?_)
    · exact fun k _ => (b.bits.c_width k).mul ((hr k).width e)
    · rw [Finset.card_univ]
      refine le_trans ?_ b.sz.bits_le_exp
      exact_mod_cast b.bits.card_le
  peel := by
    have each (k : b.bits.Bit) :
        (T.view.withLows (b.lows f)).Knows Q.q (fun e => Q.red s.N (r e k))
          (fun P => max (P 0) 0) := by
      let : Fact (Nat.Prime b.p.q) := ⟨Q.prime_q⟩
      exact (hr k).peel s.N (Q.red s.N) _
        (View.center_mono (View.le_withLows ..)) (b.pads a j k f)
    have := View.Knows.sum_apply (s := Finset.univ) (fun k _ =>
      (each k).const_mul (Q.red s.N (b.bits.c k)))
    exact (this.const_mul (Q.red s.N (b.u d))).congr fun e => by simp [combine]
  tag {k'} _ {A} t ht P h := by
    have avail := ht.available.project (b.base_le f)
    choose i hi using (fun k => b.chunk a j k f t ht)
    have jobPass := fun k => (hr k).tag k' A t.toCoreTest ht.available
      (beta_tag_ne t _) (i k) (hi k)
    by_cases hp : (b.bank.Iw a).Endpoint P
    · -- Inside: scaled packet and correction agree.
      rw [b.endpoint_identity d hd]
      simp only [map_add, CoreTest.eval_smul, map_sum]
      exact ((b.valid.agree _ avail a j P hp).smul _).add
        ((A.pass_sum fun k _ => ((jobPass k).1 P hp).smul _).smul _)
    · -- Outside: scaled packet and correction both zero.
      rw [show b.combine d ∘ r = b.u d • ∑ k, b.bits.c k • (fun e => r e k)
          from funext fun e => by simp [combine]]
      simp only [map_sub, CoreTest.eval_smul, map_sum]
      exact ((b.valid.localize _ avail a j P h hp).smul _).sub
        ((A.pass_sum fun k _ => ((jobPass k).2 P h hp).smul _).smul _)

end Batch

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Job.lean -/
section

/- # A clock correction job in a tag test

Job tag verification: transport the integral trace through the test map and
apply `Clock.Tag.Speed.trace_tag`. -/

section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Tag
open Fan (Bin)

variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}

/- The tag postcondition holds for any trace, assuming holdings,
geometry bounds and correction formula conditions. -/
theorem Job.tag (j : Job p γ E)
    {n : ℕ} {fan : Fan n} {time : Bin n → ℝ} {ends : Finset (Bin n)} {walls : Bin n → Cell}
    {f : Expr (Bin n) (Letter p.B)} {T : View Plane E} {r : E → 𝓞 K}
    (w : Speed p (j.toPitch.scene fan time ends walls))
    (hf : IsCorrection p time f) (held : j.Held T)
    (trace : Trace (fun i ↦ T.center.HoldsOn (walls i)) j.letter j.y f ends r) :
    j.Tag T r := by
  intro k _ A t havail hγ i hlow
  let s := j.toPitch.scene fan time ends walls
  obtain ⟨proj, hsum, hspec⟩ := fan.decompose A
  let D : Cuts A s.cone := ⟨proj, hsum, hspec⟩
  have h : LetterConditions p s (t.red γ) (fun l ↦ t.eval (j.letter l)) := {
    letter_spec := fun l _ hp ↦ havail.eventually_support_le (held.2 l) hp
    bit_mul := by
      change t.eval j.bit * t.eval j.bit = t.eval j.bit
      rw [← map_mul, show j.bit * j.bit = j.bit from funext j.bit_idem]
    low_sub_pad := fun c ↦ by
      change t.eval (γ • j.bit + j.pad c) - t.eval (j.pad c) = t.red γ • t.eval j.bit
      rw [map_add, add_sub_cancel_right, t.eval_smul]
    low_pass := ⟨i, hlow⟩
  }
  have hy : A.spec p.m (t.eval j.y) ⊆ s.anchor :=
    fun _ hp ↦ havail.eventually_support_le held.1 hp
  obtain ⟨hagrees, hrest⟩ := w.trace_tag D hγ h hy hf
    (trace.map t.eval fun _ _ hx _ hp ↦ havail.eventually_support_le hx hp)
  constructor
  · intro P hP
    change A.Pass p.m (t.eval (γ ^ p.d • (j.bit * j.y) - r)) P
    rw [map_sub, t.eval_smul, map_pow, map_mul]
    exact fun hp ↦ hagrees hp hP
  · exact fun _ hh he hp ↦ hrest hp ⟨hh, he⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

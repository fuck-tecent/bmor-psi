import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceConstructPulse

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Localize.lean (part 2) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint
noncomputable section

/- ## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open Filter

/- For large `m`, one can choose the parameter `B` for all the re-splits so as to have
small enough error after summing (`m ^ C` calls per lane), strong enough new walls, and
width bounds still polylogarithmic. -/
set_option maxRecDepth 10000 in
theorem eventually_settings (C : ℕ) (threshold : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ 1 ≤ Real.log m ∧
      ∃ B : ℝ,
        1 ≤ B ∧ threshold ≤ B ∧
        ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B ∧
        Real.log m ^ C ≤ B ∧
        Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5) ∧
        (m : ℝ) ^ C * (1 / B) ≤ 1 / (m : ℝ) ^ 100 := by
  exact (let aux0_0 := @Internal.Event.empty ℕ atTop;
      let aux0_1 : ℝ := @Asym.costOf 1048576 2;
      let aux0_2 := @Asym.idTendsto ℕ atTop;
      let aux0_3 : ℝ := @Asym.costOf 1048576 1;
      let aux0_4 : ℝ := @Asym.envelope aux0_3 aux0_1;
      let aux0_5 := @Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop true aux0_4 3 ℕ atTop
          (fun premise1 => premise1) aux0_2);
      let aux0_6 := @Internal.Event.merge ℕ atTop aux0_0 aux0_0;
      let aux0_7 := @Internal.Event.merge ℕ atTop aux0_6 aux0_6;
      let aux0_8 := @Internal.Event.merge ℕ atTop aux0_7 aux0_7;
      let aux0_9 := @Internal.Event.merge ℕ atTop aux0_8 aux0_8;
      @Internal.enter ℕ atTop (fun premise1 => 1 ≤ premise1 ∧ 1 ≤ Real.log (↑premise1 : ℝ) ∧ ∃ B, 1 ≤ B ∧ threshold ≤ B ∧
          ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 ≤ B ∧ Real.log (↑premise1 : ℝ) ^ C ≤ B ∧ Real.log
          (↑premise1 : ℝ) ^ C + 10000 * Real.log B ^ 2 ≤ Real.log (↑premise1 : ℝ) ^ (C + 5) ∧ (↑premise1 : ℝ) ^ C * (1 / B) ≤ 1 /
          (↑premise1 : ℝ) ^ 100) (@Internal.Event.merge ℕ atTop aux0_0 (@Internal.Event.merge ℕ atTop
          (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop
          (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop (@Internal.Event.mk ℕ atTop
          (fun premise1 => @Asym.Wide true (@Asym.costOf 1048576 2) 3 (((↑premise1 : ℝ) : ℝ)))
          (@Asym.natTop true aux0_1 3 ℕ atTop (fun premise1 => premise1) aux0_2))
          (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide false (@Asym.costOf 1048576 1) 3 (((↑premise1 : ℝ) : ℝ)))
          (@Asym.natTop false aux0_3 3 ℕ atTop (fun premise1 => premise1) aux0_2))) (@Internal.Event.merge ℕ atTop aux0_5
          (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope
          (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 threshold))) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop true
          (@Asym.envelope aux0_3 (@Asym.envelope aux0_1 (@Asym.costOf 1048576 threshold))) 3 ℕ atTop
          (fun premise1 => premise1) aux0_2)))) (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop aux0_5
          (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false aux0_4 3 ℕ atTop
          (fun premise1 => premise1) aux0_2))) (@Internal.Event.merge ℕ atTop
          (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope
          (@Asym.costOf 1048576 (@Rules.L false (((↑C : ℝ) : ℝ)))) (@Asym.costOf 1048576
          (@Rules.Scale.K false 10000 1)))) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false (@Asym.envelope aux0_3 (@Asym.envelope
          (@Asym.costOf 1048576 (@Rules.L false (((↑C : ℝ) : ℝ)))) (@Asym.costOf 1048576
          (@Rules.Scale.K false 10000 1)))) 3 ℕ atTop (fun premise1 => premise1) aux0_2)) aux0_5))) aux0_8) aux0_9)
          (@Internal.Event.merge ℕ atTop aux0_9 aux0_9))) (fun premise1 => fun premise2 => ⟨Classical.byContradiction
          (fun premise3 => let aux3_0 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux3_1 : ℝ := @Asym.costOf 1048576 2;
      show False from by linarith only [(show (aux3_0 : ℝ) ≤ ((0 : ℝ)) from by linarith only [
          (show ((((Nat.cast 1 : ℝ) : ℝ)) : ℝ) ≤ 1 from @RealTerm.eqLe (((Nat.cast 1 : ℝ) : ℝ)) 1
          (@Rules.Scale.linear (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1))),
          (show ((aux3_0 + 1) : ℝ) ≤ (((Nat.cast 1 : ℝ) : ℝ)) from (@Asym.natNLe 1 premise1 premise3).2)]),
          (show ((2097152 * 1) : ℝ) ≤ aux3_1 from by linarith only [(show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1)
          (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))), (show ((1048576 * 2) : ℝ) ≤ aux3_1 from
          (@Asym.costSpecs aux3_1 1048576 2 (@RealTerm.reflex aux3_1)).1)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_1 : ℝ) < aux3_0 from @Asym.wideHead true aux3_1 3 aux3_0
          (@Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.costOf 1048576 2) 3 (((↑premise4 : ℝ) : ℝ)))
          (@Asym.natTop true aux3_1 3 ℕ atTop (fun premise4 => premise4) (@Asym.idTendsto ℕ atTop)) premise1
          premise2.1.2.1.1.1.1.1.1))]), ⟨Classical.byContradiction (fun premise3 => let aux3_0 : ℝ := @Asym.costOf 1048576 1;
      let aux3_1 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux3_2 : ℝ := @Rules.L false aux3_1;
      show False from by linarith only [(show (aux3_0 : ℝ) < 1 from @chainSW aux3_0 aux3_2 1
          (@Asym.wideHead false aux3_0 2 aux3_2 (@Asym.wideTail false aux3_0 2 aux3_1
          (@Internal.here ℕ atTop (fun premise4 => @Asym.Wide false (@Asym.costOf 1048576 1) 3 (((↑premise4 : ℝ) : ℝ)))
          (@Asym.natTop false aux3_0 3 ℕ atTop (fun premise4 => premise4) (@Asym.idTendsto ℕ atTop)) premise1
          premise2.1.2.1.1.1.1.1.2))) (@RealTerm.weaken aux3_2 1 (@Asym.realNLe 1 ((Real.log (↑premise1 : ℝ) : ℝ)) premise3))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_0 from
          (@Asym.costSpecs aux3_0 1048576 1 (@RealTerm.reflex aux3_0)).1)]), ⟨((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) *
          (↑premise1 : ℝ) ^ C) ^ 60 : ℝ), ⟨Classical.byContradiction (fun premise3 => let aux3_0 : ℝ := ((↑premise1 : ℝ) ^ 100 : ℝ);
      let aux3_1 : ℝ := @Rules.L true aux3_0;
      let aux3_2 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux3_3 : ℝ := @Rules.L true aux3_2;
      let aux3_4 : ℝ := @Rules.L true aux3_3;
      let aux3_5 : ℝ := @Rules.L true aux3_4;
      let aux3_6 : ℝ := @Asym.costOf 1048576 1;
      let aux3_7 : ℝ := @Asym.costOf 1048576 2;
      let aux3_8 : ℝ := @Asym.envelope aux3_6 aux3_7;
      let aux3_9 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) 3 (((↑premise4 : ℝ) : ℝ))) (@Asym.natTop true aux3_8 3 ℕ atTop (fun premise4 => premise4)
          (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.1.2.1;
      let aux3_10 := @Asym.wideTail true aux3_8 2 aux3_2 aux3_9;
      let aux3_11 := @Asym.wideTail true aux3_8 1 aux3_3 aux3_10;
      let aux3_12 := show ((9007130534215680 * 1) : ℝ) < aux3_3 from by linarith only [
          (show ((137437904896 * 1) : ℝ) < aux3_4 from by linarith only [(show ((2097152 * 1) : ℝ) < aux3_5
          from @chainWS (2097152 * 1) aux3_8 aux3_5 (show ((2097152 * 1) : ℝ) ≤ aux3_8 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
          (show ((1048576 * 2) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 2 (@Asym.envelopeRight aux3_8 aux3_6 aux3_7
          (@RealTerm.reflex aux3_8))).1)]) (@Asym.wideHead true aux3_8 0 aux3_5 (@Asym.wideTail true aux3_8 0 aux3_4 aux3_11))),
          (show ((65536 * aux3_5) : ℝ) < (aux3_4 + (1048576 * 1)) from ((@Rules.log_rules true aux3_4).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_4 (@chainWS ((0 : ℝ)) aux3_8 aux3_4 (@RealTerm.weaken ((0 : ℝ)) aux3_8
          (show (((0 : ℝ)) : ℝ) < aux3_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 1 (@Asym.envelopeLeft aux3_8 aux3_6 aux3_7
          (@RealTerm.reflex aux3_8))).1)])) (@Asym.wideHead true aux3_8 1 aux3_4 aux3_11))))]),
          (show ((65536 * aux3_4) : ℝ) < (aux3_3 + (1048576 * 1)) from ((@Rules.log_rules true aux3_3).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_3 (@chainWS ((0 : ℝ)) aux3_8 aux3_3 (@RealTerm.weaken ((0 : ℝ)) aux3_8
          (show (((0 : ℝ)) : ℝ) < aux3_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 1 (@Asym.envelopeLeft aux3_8 aux3_6 aux3_7
          (@RealTerm.reflex aux3_8))).1)])) (@Asym.wideHead true aux3_8 2 aux3_3 aux3_10))))];
      let aux3_13 := (@Rules.npowLit true aux3_2 100 rfl).2;
      let aux3_14 : ℝ := (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_15 : ℝ := @Rules.L true aux3_14;
      let aux3_16 : ℝ := ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C : ℝ);
      let aux3_17 : ℝ := @Rules.L true aux3_16;
      let aux3_18 : ℝ := ((↑premise1 : ℝ) ^ C : ℝ);
      let aux3_19 : ℝ := @Rules.L true aux3_18;
      let aux3_20 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑premise1 : ℝ) : ℝ);
      let aux3_21 := (@Rules.pow_rules true aux3_2 C).2;
      let aux3_22 := @Rules.mul_rules true aux3_2 aux3_18;
      let aux3_23 := @chainWS ((0 : ℝ)) aux3_8 aux3_2 (@RealTerm.weaken ((0 : ℝ)) aux3_8
          (show (((0 : ℝ)) : ℝ) < aux3_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 1 (@Asym.envelopeLeft aux3_8 aux3_6 aux3_7
          (@RealTerm.reflex aux3_8))).1)])) (@Asym.wideHead true aux3_8 3 aux3_2 aux3_9);
      let aux3_24 := aux3_22.1 aux3_23 (aux3_21.1 aux3_23);
      let aux3_25 := (@Rules.npowLit true aux3_16 60 rfl).2;
      let aux3_26 : ℝ := ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_27 : ℝ := @Rules.L true aux3_26;
      let aux3_28 := @Rules.mul_rules true aux3_0 aux3_14;
      show False from by linarith only [(show ((900713053421568000 * 1) : ℝ) < aux3_1 from by linarith only [
          (show ((9007130534215680 * 1) : ℝ) < aux3_3 from aux3_12), (show (aux3_1 : ℝ) = (100 * aux3_3) from aux3_13.2.1)]),
          (show ((540427832052940800 * 1) : ℝ) < aux3_15 from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_17
          from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_3 from aux3_12),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_19 from @chainWW ((0 : ℝ)) aux3_20 aux3_19 ((((((@Rules.mul_rules true
          (((↑C : ℝ) : ℝ)) aux3_3).2).2).2).2).1 ((@Rules.nat_rules C).1) (@RealTerm.weaken ((0 : ℝ)) aux3_3
          (@chainWS ((0 : ℝ)) aux3_8 aux3_3 (@RealTerm.weaken ((0 : ℝ)) aux3_8
          (show (((0 : ℝ)) : ℝ) < aux3_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_8 from (@Asym.costSpecs aux3_8 1048576 1 (@Asym.envelopeLeft aux3_8 aux3_6 aux3_7
          (@RealTerm.reflex aux3_8))).1)])) (@Asym.wideHead true aux3_8 2 aux3_3 aux3_10))))
          (@RealTerm.eqGe aux3_19 aux3_20 aux3_21.2.1)), (show (aux3_17 : ℝ) = (aux3_3 + aux3_19)
          from aux3_22.2.2.2.2.2.2.2.2.2.2.1 aux3_24)]), (show (aux3_15 : ℝ) = (60 * aux3_17) from aux3_25.2.1)]),
          (show ((65536 * aux3_27) : ℝ) < (1048577 * 1) from by linarith only [(show (aux3_26 : ℝ) < 1
          from @Asym.realNLe 1 aux3_26 premise3), (show ((65536 * aux3_27) : ℝ) < (aux3_26 + (1048576 * 1))
          from ((@Rules.log_rules true aux3_26).2).1 (aux3_28.2.2.2.2.1 ((@Rules.powEvenRules aux3_2 100
          (@Rules.powEven 50)).1) ((@Rules.powEvenRules aux3_16 60 (@Rules.powEven 30)).1)))]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux3_27 : ℝ) = (aux3_1 + aux3_15)
          from aux3_28.2.2.2.2.2.2.2.2.2.2.1 (aux3_28.1 (aux3_13.1 aux3_23) (aux3_25.1 aux3_24)))]), ⟨Classical.byContradiction
          (fun premise3 => let aux3_0 : ℝ := @Asym.costOf 1048576 1;
      let aux3_1 : ℝ := @Asym.costOf 1048576 2;
      let aux3_2 : ℝ := @Asym.costOf 1048576 threshold;
      let aux3_3 : ℝ := @Asym.envelope aux3_1 aux3_2;
      let aux3_4 : ℝ := @Asym.envelope aux3_0 aux3_3;
      let aux3_5 := @Asym.envelopeRight aux3_4 aux3_0 aux3_3 (@RealTerm.reflex aux3_4);
      let aux3_6 : ℝ := ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_7 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux3_8 : ℝ := @Rules.L true aux3_7;
      let aux3_9 : ℝ := @Rules.L true aux3_8;
      let aux3_10 : ℝ := @Rules.L true aux3_9;
      let aux3_11 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 threshold))) 3 (((↑premise4 : ℝ) : ℝ)))
          (@Asym.natTop true aux3_4 3 ℕ atTop (fun premise4 => premise4) (@Asym.idTendsto ℕ atTop)) premise1
          premise2.1.2.1.1.1.1.2.2;
      let aux3_12 := @Asym.wideTail true aux3_4 2 aux3_7 aux3_11;
      let aux3_13 := @Asym.wideTail true aux3_4 1 aux3_8 aux3_12;
      let aux3_14 : ℝ := ((↑premise1 : ℝ) ^ 100 : ℝ);
      let aux3_15 : ℝ := @Rules.L true aux3_14;
      let aux3_16 := (@Rules.npowLit true aux3_7 100 rfl).2;
      let aux3_17 : ℝ := ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C : ℝ);
      let aux3_18 : ℝ := @Rules.L true aux3_17;
      let aux3_19 : ℝ := (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_20 : ℝ := @Rules.L true aux3_19;
      let aux3_21 := (@Rules.npowLit true aux3_17 60 rfl).2;
      let aux3_22 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑premise1 : ℝ) : ℝ);
      let aux3_23 : ℝ := ((↑premise1 : ℝ) ^ C : ℝ);
      let aux3_24 : ℝ := @Rules.L true aux3_23;
      let aux3_25 := (@Rules.pow_rules true aux3_7 C).2;
      let aux3_26 : ℝ := @Rules.L true aux3_6;
      let aux3_27 := @Rules.mul_rules true aux3_14 aux3_19;
      let aux3_28 := @Rules.mul_rules true aux3_7 aux3_23;
      let aux3_29 := @chainWS ((0 : ℝ)) aux3_4 aux3_7 (@RealTerm.weaken ((0 : ℝ)) aux3_4
          (show (((0 : ℝ)) : ℝ) < aux3_4 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_4 from (@Asym.costSpecs aux3_4 1048576 1 (@Asym.envelopeLeft aux3_4 aux3_0 aux3_3
          (@RealTerm.reflex aux3_4))).1)])) (@Asym.wideHead true aux3_4 3 aux3_7 aux3_11);
      let aux3_30 := aux3_28.1 aux3_29 (aux3_25.1 aux3_29);
      show False from by linarith only [(show ((1048576 * threshold) : ℝ) ≤ aux3_4 from (@Asym.costSpecs aux3_4 1048576 threshold
          (@Asym.envelopeRight aux3_4 aux3_1 aux3_2 aux3_5)).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux3_6 : ℝ) < threshold from @Asym.realNLe threshold aux3_6 premise3),
          (show (aux3_4 : ℝ) < aux3_10 from @Asym.wideHead true aux3_4 0 aux3_10 (@Asym.wideTail true aux3_4 0 aux3_9 aux3_13)),
          (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)),
          (show (aux3_15 : ℝ) = (100 * aux3_8) from aux3_16.2.1), (show (aux3_20 : ℝ) = (60 * aux3_18) from aux3_21.2.1),
          (show (aux3_24 : ℝ) = aux3_22 from aux3_25.2.1), (show ((1048576 * 2) : ℝ) ≤ aux3_4 from
          (@Asym.costSpecs aux3_4 1048576 2 (@Asym.envelopeLeft aux3_4 aux3_1 aux3_2 aux3_5)).1),
          (show ((65536 * aux3_9) : ℝ) < (aux3_8 + (1048576 * 1)) from ((@Rules.log_rules true aux3_8).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_8 (@chainWS ((0 : ℝ)) aux3_4 aux3_8 (@RealTerm.weaken ((0 : ℝ)) aux3_4
          (show (((0 : ℝ)) : ℝ) < aux3_4 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_4 from (@Asym.costSpecs aux3_4 1048576 1 (@Asym.envelopeLeft aux3_4 aux3_0 aux3_3
          (@RealTerm.reflex aux3_4))).1)])) (@Asym.wideHead true aux3_4 2 aux3_8 aux3_12)))),
          (show ((65536 * aux3_10) : ℝ) < (aux3_9 + (1048576 * 1)) from ((@Rules.log_rules true aux3_9).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_9 (@chainWS ((0 : ℝ)) aux3_4 aux3_9 (@RealTerm.weaken ((0 : ℝ)) aux3_4
          (show (((0 : ℝ)) : ℝ) < aux3_4 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_4 from (@Asym.costSpecs aux3_4 1048576 1 (@Asym.envelopeLeft aux3_4 aux3_0 aux3_3
          (@RealTerm.reflex aux3_4))).1)])) (@Asym.wideHead true aux3_4 1 aux3_9 aux3_13)))),
          (show ((65536 * aux3_26) : ℝ) < (aux3_6 + (1048576 * 1)) from ((@Rules.log_rules true aux3_6).2).1 (aux3_27.2.2.2.2.1
          ((@Rules.powEvenRules aux3_7 100 (@Rules.powEven 50)).1) ((@Rules.powEvenRules aux3_17 60 (@Rules.powEven 30)).1))),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_22 from (((((@Rules.mul_rules true (((↑C : ℝ) : ℝ)) aux3_8).2).2).2).2).1
          ((@Rules.nat_rules C).1) (@RealTerm.weaken ((0 : ℝ)) aux3_8 (@chainWS ((0 : ℝ)) aux3_4 aux3_8
          (@RealTerm.weaken ((0 : ℝ)) aux3_4 (show (((0 : ℝ)) : ℝ) < aux3_4 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_4 from
          (@Asym.costSpecs aux3_4 1048576 1 (@Asym.envelopeLeft aux3_4 aux3_0 aux3_3 (@RealTerm.reflex aux3_4))).1)]))
          (@Asym.wideHead true aux3_4 2 aux3_8 aux3_12)))), (show (aux3_18 : ℝ) = (aux3_8 + aux3_24)
          from aux3_28.2.2.2.2.2.2.2.2.2.2.1 aux3_30), (show (aux3_26 : ℝ) = (aux3_15 + aux3_20)
          from aux3_27.2.2.2.2.2.2.2.2.2.2.1 (aux3_27.1 (aux3_16.1 aux3_29) (aux3_21.1 aux3_30)))]), ⟨Classical.byContradiction
          (fun premise3 => let aux3_0 : ℝ := ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_1 : ℝ := @Rules.L true aux3_0;
      let aux3_2 : ℝ := (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_3 : ℝ := @Rules.L true aux3_2;
      let aux3_4 := @Asym.realNLe aux3_2 aux3_0 premise3;
      let aux3_5 : ℝ := ((↑premise1 : ℝ) ^ 100 : ℝ);
      let aux3_6 := @Rules.mul_rules true aux3_5 aux3_2;
      let aux3_7 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux3_8 := (@Rules.npowLit true aux3_7 100 rfl).2;
      let aux3_9 : ℝ := @Asym.costOf 1048576 1;
      let aux3_10 : ℝ := @Asym.costOf 1048576 2;
      let aux3_11 : ℝ := @Asym.envelope aux3_9 aux3_10;
      let aux3_12 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) 3 (((↑premise4 : ℝ) : ℝ))) (@Asym.natTop true aux3_11 3 ℕ atTop (fun premise4 => premise4)
          (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.2.1.1;
      let aux3_13 := aux3_6.1 (aux3_8.1 (@chainWS ((0 : ℝ)) aux3_11 aux3_7 (@RealTerm.weaken ((0 : ℝ)) aux3_11
          (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1 (@Asym.envelopeLeft aux3_11 aux3_9 aux3_10
          (@RealTerm.reflex aux3_11))).1)])) (@Asym.wideHead true aux3_11 3 aux3_7 aux3_12)))
          (@chainWS ((0 : ℝ)) aux3_0 aux3_2 (aux3_6.2.2.2.2.1 ((@Rules.powEvenRules aux3_7 100
          (@Rules.powEven 50)).1) ((@Rules.powEvenRules (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C : ℝ)) 60
          (@Rules.powEven 30)).1)) aux3_4);
      let aux3_14 : ℝ := @Rules.L true aux3_7;
      let aux3_15 : ℝ := @Rules.L true aux3_14;
      let aux3_16 : ℝ := @Rules.L true aux3_15;
      let aux3_17 := @Asym.wideTail true aux3_11 2 aux3_7 aux3_12;
      let aux3_18 := @Asym.wideTail true aux3_11 1 aux3_14 aux3_17;
      let aux3_19 : ℝ := @Rules.L true aux3_5;
      show False from by linarith only [(show (aux3_1 : ℝ) < aux3_3 from @liftLt true aux3_0 aux3_2 aux3_4 aux3_13),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux3_11 : ℝ) < aux3_16
          from @Asym.wideHead true aux3_11 0 aux3_16 (@Asym.wideTail true aux3_11 0 aux3_15 aux3_18)),
          (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)),
          (show (aux3_19 : ℝ) = (100 * aux3_14) from aux3_8.2.1), (show ((1048576 * 2) : ℝ) ≤ aux3_11 from
          (@Asym.costSpecs aux3_11 1048576 2 (@Asym.envelopeRight aux3_11 aux3_9 aux3_10 (@RealTerm.reflex aux3_11))).1),
          (show ((65536 * aux3_15) : ℝ) < (aux3_14 + (1048576 * 1)) from ((@Rules.log_rules true aux3_14).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_14 (@chainWS ((0 : ℝ)) aux3_11 aux3_14 (@RealTerm.weaken ((0 : ℝ)) aux3_11
          (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1 (@Asym.envelopeLeft aux3_11 aux3_9 aux3_10
          (@RealTerm.reflex aux3_11))).1)])) (@Asym.wideHead true aux3_11 2 aux3_14 aux3_17)))),
          (show ((65536 * aux3_16) : ℝ) < (aux3_15 + (1048576 * 1)) from ((@Rules.log_rules true aux3_15).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux3_15 (@chainWS ((0 : ℝ)) aux3_11 aux3_15 (@RealTerm.weaken ((0 : ℝ)) aux3_11
          (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1 (@Asym.envelopeLeft aux3_11 aux3_9 aux3_10
          (@RealTerm.reflex aux3_11))).1)])) (@Asym.wideHead true aux3_11 1 aux3_15 aux3_18)))),
          (show (aux3_1 : ℝ) = (aux3_19 + aux3_3) from aux3_6.2.2.2.2.2.2.2.2.2.2.1 aux3_13)]), ⟨Classical.byContradiction
          (fun premise3 => let aux3_0 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux3_1 : ℝ := @Rules.L false aux3_0;
      let aux3_2 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (Real.log (↑premise1 : ℝ)) : ℝ);
      let aux3_3 : ℝ := @Rules.L false aux3_2;
      let aux3_4 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux3_5 : ℝ := @Rules.L false aux3_4;
      let aux3_6 := @Rules.mul_rules false (((↑C : ℝ) : ℝ)) aux3_5;
      let aux3_7 : ℝ := (Real.log (↑premise1 : ℝ) ^ C : ℝ);
      let aux3_8 : ℝ := (Real.log (↑premise1 : ℝ) : ℝ);
      let aux3_9 := ((@Rules.pow_rules false aux3_8 C).2).2;
      let aux3_10 : ℝ := ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_11 : ℝ := @Rules.L false aux3_10;
      let aux3_12 : ℝ := ((↑premise1 : ℝ) ^ 100 : ℝ);
      let aux3_13 : ℝ := @Rules.L false aux3_12;
      let aux3_14 : ℝ := @Rules.L false aux3_5;
      let aux3_15 : ℝ := @Rules.L false aux3_14;
      let aux3_16 : ℝ := @Asym.costOf 1048576 1;
      let aux3_17 : ℝ := @Asym.costOf 1048576 2;
      let aux3_18 : ℝ := @Asym.envelope aux3_16 aux3_17;
      let aux3_19 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) 3 (((↑premise4 : ℝ) : ℝ))) (@Asym.natTop false aux3_18 3 ℕ atTop (fun premise4 => premise4)
          (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.2.1.2;
      let aux3_20 := @Asym.wideTail false aux3_18 2 aux3_4 aux3_19;
      let aux3_21 := @Asym.wideTail false aux3_18 1 aux3_5 aux3_20;
      let aux3_22 := @chainWS (2097152 * 1) aux3_18 aux3_15 (show ((2097152 * 1) : ℝ) ≤ aux3_18 from by linarith only [
          (show ((2 * 1) : ℝ) ≤ 2 from @RealTerm.eqGe 2 (2 * 1) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))),
          (show ((1048576 * 2) : ℝ) ≤ aux3_18 from (@Asym.costSpecs aux3_18 1048576 2
          (@Asym.envelopeRight aux3_18 aux3_16 aux3_17 (@RealTerm.reflex aux3_18))).1)]) (@Asym.wideHead false aux3_18 0 aux3_15
          (@Asym.wideTail false aux3_18 0 aux3_14 aux3_21));
      let aux3_23 := @chainWS ((0 : ℝ)) aux3_18 aux3_14 (@RealTerm.weaken ((0 : ℝ)) aux3_18
          (show (((0 : ℝ)) : ℝ) < aux3_18 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_18 from (@Asym.costSpecs aux3_18 1048576 1 (@Asym.envelopeLeft aux3_18 aux3_16 aux3_17
          (@RealTerm.reflex aux3_18))).1)])) (@Asym.wideHead false aux3_18 1 aux3_14 aux3_21);
      let aux3_24 := ((@Rules.log_rules false aux3_14).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_14 aux3_23);
      let aux3_25 := @chainWS ((0 : ℝ)) aux3_18 aux3_5 (@RealTerm.weaken ((0 : ℝ)) aux3_18
          (show (((0 : ℝ)) : ℝ) < aux3_18 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_18 from (@Asym.costSpecs aux3_18 1048576 1 (@Asym.envelopeLeft aux3_18 aux3_16 aux3_17
          (@RealTerm.reflex aux3_18))).1)])) (@Asym.wideHead false aux3_18 2 aux3_5 aux3_20);
      let aux3_26 := ((@Rules.log_rules false aux3_5).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_5 aux3_25);
      let aux3_27 := show ((9007130534215680 * 1) : ℝ) < aux3_5 from by linarith only [
          (show ((137437904896 * 1) : ℝ) < aux3_14 from by linarith only [(show ((2097152 * 1) : ℝ) < aux3_15 from aux3_22),
          (show ((65536 * aux3_15) : ℝ) < (aux3_14 + (1048576 * 1)) from aux3_24)]),
          (show ((65536 * aux3_14) : ℝ) < (aux3_5 + (1048576 * 1)) from aux3_26)];
      let aux3_28 := (@Rules.npowLit false aux3_4 100 rfl).2;
      let aux3_29 : ℝ := (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_30 : ℝ := @Rules.L false aux3_29;
      let aux3_31 : ℝ := ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C : ℝ);
      let aux3_32 : ℝ := @Rules.L false aux3_31;
      let aux3_33 : ℝ := ((↑premise1 : ℝ) ^ C : ℝ);
      let aux3_34 : ℝ := @Rules.L false aux3_33;
      let aux3_35 := aux3_6.2.2.2.2.1 ((@Rules.nat_rules C).1) (@RealTerm.weaken ((0 : ℝ)) aux3_5 aux3_25);
      let aux3_36 := (@Rules.pow_rules false aux3_4 C).2;
      let aux3_37 := @chainWW ((0 : ℝ)) aux3_0 aux3_34 aux3_35 (@RealTerm.eqGe aux3_34 aux3_0 aux3_36.2.1);
      let aux3_38 := @Rules.mul_rules false aux3_4 aux3_33;
      let aux3_39 := @chainWS ((0 : ℝ)) aux3_18 aux3_4 (@RealTerm.weaken ((0 : ℝ)) aux3_18
          (show (((0 : ℝ)) : ℝ) < aux3_18 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_18 from (@Asym.costSpecs aux3_18 1048576 1 (@Asym.envelopeLeft aux3_18 aux3_16 aux3_17
          (@RealTerm.reflex aux3_18))).1)])) (@Asym.wideHead false aux3_18 3 aux3_4 aux3_19);
      let aux3_40 := aux3_38.1 aux3_39 (aux3_36.1 aux3_39);
      let aux3_41 := aux3_38.2.2.2.2.2.2.2.2.2.2.1 aux3_40;
      let aux3_42 := (@Rules.npowLit false aux3_31 60 rfl).2;
      let aux3_43 := @Rules.mul_rules false aux3_12 aux3_29;
      let aux3_44 := aux3_43.1 (aux3_28.1 aux3_39) (aux3_42.1 aux3_40);
      let aux3_45 := aux3_43.2.2.2.2.2.2.2.2.2.2.1 aux3_44;
      let aux3_46 := @Asym.realNLe aux3_7 aux3_10 premise3;
      let aux3_47 := aux3_6.1 (@RealTerm.notLe (((↑C : ℝ) : ℝ)) ((0 : ℝ)) (@revEq
          (@RealTerm.le (((↑C : ℝ) : ℝ)) ((0 : ℝ))) aux3_7 1 aux3_9.2.1 (show (1 : ℝ) < aux3_7 from by linarith only [
          (show ((94446609070457407668224 * 1) : ℝ) < aux3_7 from @chainSW (94446609070457407668224 * 1) aux3_10 aux3_7
          (show ((94446609070457407668224 * 1) : ℝ) < aux3_10 from by linarith only [
          (show ((1441140885474508800 * 1) : ℝ) < aux3_11 from by linarith only [(show
          ((900713053421568000 * 1) : ℝ) < aux3_13 from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_5
          from aux3_27), (show (aux3_13 : ℝ) = (100 * aux3_5) from aux3_28.2.1)]),
          (show ((540427832052940800 * 1) : ℝ) < aux3_30 from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_32
          from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_5 from aux3_27),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_34 from aux3_37), (show (aux3_32 : ℝ) = (aux3_5 + aux3_34) from aux3_41)]),
          (show (aux3_30 : ℝ) = (60 * aux3_32) from aux3_42.2.1)]), (show (aux3_11 : ℝ) = (aux3_13 + aux3_30) from aux3_45)]),
          (show ((65536 * aux3_11) : ℝ) < (aux3_10 + (1048576 * 1)) from ((@Rules.log_rules false aux3_10).2).1 (aux3_43.2.2.2.2.1
          ((@Rules.powEvenRules aux3_4 100 (@Rules.powEven 50)).1) ((@Rules.powEvenRules aux3_31 60 (@Rules.powEven 30)).1)))])
          (@RealTerm.weaken aux3_10 aux3_7 aux3_46)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))) aux3_25;
      let aux3_48 := @Rules.log_one_rule false;
      let aux3_49 : ℝ := @Rules.L false aux3_7;
      let aux3_50 := @liftLt false aux3_10 aux3_7 aux3_46 aux3_44;
      let aux3_51 : ℝ := @Rules.L false (((↑C : ℝ) : ℝ));
      let aux3_52 := aux3_6.2.2.2.2.2.2.2.2.2.2.1 aux3_47;
      let aux3_53 := @Rules.log_two_false;
      show False from by linarith only [(show ((aux3_1 + (5 * (@Rules.L false 2))) : ℝ) ≤ aux3_3
          from @Rules.compareLe false false false 5 0 aux3_0 aux3_2 aux3_47
          (show ((32 * aux3_0) : ℝ) ≤ aux3_2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L false 1) : ℝ) = ((0 : ℝ)) from aux3_48), (show (aux3_49 : ℝ) = aux3_2 from aux3_9.1),
          (show (aux3_13 : ℝ) = (100 * aux3_5) from aux3_28.2.1), (show (aux3_30 : ℝ) = (60 * aux3_32) from aux3_42.2.1),
          (show (aux3_34 : ℝ) = aux3_0 from aux3_36.2.1), (show ((65536 * aux3_14) : ℝ) < (aux3_5 + (1048576 * 1)) from aux3_26),
          (show (aux3_32 : ℝ) = (aux3_5 + aux3_34) from aux3_41), (show ((65536 * aux3_1) : ℝ) < (aux3_0 + (1048576 * 1))
          from ((@Rules.log_rules false aux3_0).2).1 aux3_35), (show (aux3_11 : ℝ) = (aux3_13 + aux3_30) from aux3_45),
          (show (aux3_11 : ℝ) < aux3_49 from aux3_50), (show (aux3_1 : ℝ) = (aux3_51 + aux3_14) from aux3_52),
          (show ((@Rules.L false 1) : ℝ) ≤ aux3_51 from @liftLe false 1 (((↑C : ℝ) : ℝ)) ((@Rules.nat_rules C).2
          (@RealTerm.notLe (((↑C : ℝ) : ℝ)) ((0 : ℝ)) (@revEq (@RealTerm.le (((↑C : ℝ) : ℝ)) ((0 : ℝ))) aux3_7 1 aux3_9.2.1
          (show (1 : ℝ) < aux3_7 from by linarith only [(show ((94446609070457407668224 * 1) : ℝ) < aux3_7
          from @chainSW (94446609070457407668224 * 1) aux3_10 aux3_7 (show ((94446609070457407668224 * 1) : ℝ) < aux3_10
          from by linarith only [(show ((1441140885474508800 * 1) : ℝ) < aux3_11 from by linarith only [
          (show ((900713053421568000 * 1) : ℝ) < aux3_13 from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_5
          from aux3_27), (show (aux3_13 : ℝ) = (100 * aux3_5) from aux3_28.2.1)]),
          (show ((540427832052940800 * 1) : ℝ) < aux3_30 from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_32
          from by linarith only [(show ((9007130534215680 * 1) : ℝ) < aux3_5 from aux3_27),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_34 from aux3_37), (show (aux3_32 : ℝ) = (aux3_5 + aux3_34) from aux3_41)]),
          (show (aux3_30 : ℝ) = (60 * aux3_32) from aux3_42.2.1)]), (show (aux3_11 : ℝ) = (aux3_13 + aux3_30) from aux3_45)]),
          (show ((65536 * aux3_11) : ℝ) < (aux3_10 + (1048576 * 1)) from ((@Rules.log_rules false aux3_10).2).1 (aux3_43.2.2.2.2.1
          ((@Rules.powEvenRules aux3_4 100 (@Rules.powEven 50)).1) ((@Rules.powEvenRules aux3_31 60 (@Rules.powEven 30)).1)))])
          (@RealTerm.weaken aux3_10 aux3_7 aux3_46)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))) @Rules.one_rule),
          (show ((18446744073709551616 * 1) : ℝ) < aux3_14 from @RealTerm.notLe aux3_14 (18446744073709551616 * 1) (@revLe
          (@RealTerm.le aux3_14 (18446744073709551616 * 1)) aux3_15 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux3_14 1 aux3_23) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux3_15 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux3_48), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_53.2)]), (show ((2097152 * 1) : ℝ) < aux3_15 from aux3_22),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux3_53.1),
          (show ((65536 * aux3_15) : ℝ) < (aux3_14 + (1048576 * 1)) from aux3_24),
          (show (aux3_3 : ℝ) = (aux3_51 + aux3_15) from (((((((((((@Rules.mul_rules false (((↑C : ℝ) : ℝ))
          (@Rules.L false aux3_8)).2).2).2).2).2).2).2).2).2).2).1 (@chainSW ((0 : ℝ)) aux3_49 aux3_2
          (@chainWS ((0 : ℝ)) aux3_11 aux3_49 (@RealTerm.weaken ((0 : ℝ)) aux3_11
          (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_13 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux3_5 from aux3_25), (show (aux3_13 : ℝ) = (100 * aux3_5) from aux3_28.2.1)]),
          (show (((0 : ℝ)) : ℝ) ≤ aux3_30 from @RealTerm.weaken ((0 : ℝ)) aux3_30
          (show (((0 : ℝ)) : ℝ) < aux3_30 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_32 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux3_5 from aux3_25), (show (((0 : ℝ)) : ℝ) ≤ aux3_34 from aux3_37),
          (show (aux3_32 : ℝ) = (aux3_5 + aux3_34) from aux3_41)]), (show (aux3_30 : ℝ) = (60 * aux3_32) from aux3_42.2.1)])),
          (show (aux3_11 : ℝ) = (aux3_13 + aux3_30) from aux3_45)])) aux3_50) (@RealTerm.eqLe aux3_49 aux3_2 aux3_9.1))),
          (show (aux3_1 : ℝ) = (aux3_51 + aux3_14) from aux3_52), (show ((18446744073709551616 * 1) : ℝ) < aux3_14
          from @RealTerm.notLe aux3_14 (18446744073709551616 * 1) (@revLe (@RealTerm.le aux3_14
          (18446744073709551616 * 1)) aux3_15 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
          (@Rules.compareLe false false false 0 64 aux3_14 1 aux3_23) (show (((@Rules.L false 1) + (64 *
          (@Rules.L false 2))) : ℝ) < aux3_15 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux3_48), (show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [(show ((100 *
          (@Rules.L false 2)) : ℝ) < (70 * 1) from aux3_53.2)]), (show ((2097152 * 1) : ℝ) < aux3_15 from aux3_22),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]), ⟨Classical.byContradiction (fun premise3 => @splitGuard
          ((Real.log (↑premise1 : ℝ) ^ (C + 5) : ℝ)) (32768 * ((Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) *
          (↑premise1 : ℝ) ^ C) ^ 60) ^ 2 : ℝ))) (fun premise4 => let aux4_0 : ℝ := @Asym.costOf 1048576 1;
      let aux4_1 : ℝ := @Rules.L false (((↑C : ℝ) : ℝ));
      let aux4_2 : ℝ := @Asym.costOf 1048576 aux4_1;
      let aux4_3 : ℝ := @Rules.Scale.K false 10000 1;
      let aux4_4 : ℝ := @Asym.costOf 1048576 aux4_3;
      let aux4_5 : ℝ := @Asym.envelope aux4_2 aux4_4;
      let aux4_6 : ℝ := @Asym.envelope aux4_0 aux4_5;
      let aux4_7 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux4_8 : ℝ := @Rules.L false aux4_7;
      let aux4_9 : ℝ := @Rules.L false aux4_8;
      let aux4_10 := @Internal.here ℕ atTop (fun premise5 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (((↑C : ℝ) : ℝ)))) (@Asym.costOf 1048576
          (@Rules.Scale.K false 10000 1)))) 3 (((↑premise5 : ℝ) : ℝ))) (@Asym.natTop false aux4_6 3 ℕ atTop
          (fun premise5 => premise5) (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.2.2.1;
      let aux4_11 := @Asym.wideTail false aux4_6 2 aux4_7 aux4_10;
      let aux4_12 := @Asym.wideTail false aux4_6 1 aux4_8 aux4_11;
      let aux4_13 := @Asym.wideHead false aux4_6 1 aux4_9 aux4_12;
      let aux4_14 := @Rules.log_two_false;
      let aux4_15 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (Real.log (↑premise1 : ℝ)) : ℝ);
      let aux4_16 : ℝ := (Real.log (↑premise1 : ℝ) ^ (C + 5) : ℝ);
      let aux4_17 : ℝ := @Rules.L false aux4_16;
      let aux4_18 : ℝ := (Real.log (↑premise1 : ℝ) : ℝ);
      let aux4_19 := @Rules.pow_rules false aux4_18 (C + 5);
      let aux4_20 : ℝ := (Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60) ^ 2 : ℝ);
      let aux4_21 : ℝ := @Rules.L false aux4_20;
      let aux4_22 : ℝ := @Rules.L false (((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ));
      let aux4_23 : ℝ := @Rules.L false aux4_22;
      let aux4_24 := (@Rules.npowLit false ((Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) *
          (↑premise1 : ℝ) ^ C) ^ 60) : ℝ)) 2 rfl).2;
      let aux4_25 : ℝ := @Rules.Scale.K false 2 1;
      let aux4_26 : ℝ := @Rules.Scale.K false 625 1;
      let aux4_27 := @Rules.Scale.Kproduct false 10000 4 2 625 rfl rfl;
      let aux4_28 : ℝ := @Rules.Scale.K false 5 1;
      let aux4_29 := @Rules.Scale.enclose false 5 256 594 595 rfl rfl;
      let aux4_30 := @Rules.Scale.K2 false;
      let aux4_31 := @Rules.Scale.Kpower false 625 4 5 rfl;
      let aux4_32 := @Asym.envelopeRight aux4_6 aux4_0 aux4_5 (@RealTerm.reflex aux4_6);
      let aux4_33 : ℝ := (Real.log (↑premise1 : ℝ) ^ C + 10000 * Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) *
          (↑premise1 : ℝ) ^ C) ^ 60) ^ 2 : ℝ);
      let aux4_34 : ℝ := @Rules.L false aux4_33;
      let aux4_35 := @Asym.realNLe aux4_33 aux4_16 premise3;
      let aux4_36 := @chainWS ((0 : ℝ)) aux4_6 aux4_8 (@RealTerm.weaken ((0 : ℝ)) aux4_6
          (show (((0 : ℝ)) : ℝ) < aux4_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 1 (@Asym.envelopeLeft aux4_6 aux4_0 aux4_5
          (@RealTerm.reflex aux4_6))).1)])) (@Asym.wideHead false aux4_6 2 aux4_8 aux4_11);
      let aux4_37 := aux4_19.2.1 aux4_36;
      let aux4_38 : ℝ := (10000 * Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60) ^ 2 : ℝ);
      let aux4_39 : ℝ := @Rules.L false aux4_38;
      let aux4_40 : ℝ := ((↑premise1 : ℝ) ^ 100 : ℝ);
      let aux4_41 : ℝ := @Rules.L false aux4_40;
      let aux4_42 := (@Rules.npowLit false aux4_7 100 rfl).2;
      let aux4_43 : ℝ := (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux4_44 : ℝ := @Rules.L false aux4_43;
      let aux4_45 : ℝ := ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C : ℝ);
      let aux4_46 : ℝ := @Rules.L false aux4_45;
      let aux4_47 : ℝ := ((↑premise1 : ℝ) ^ C : ℝ);
      let aux4_48 : ℝ := @Rules.L false aux4_47;
      let aux4_49 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux4_50 := @Rules.mul_rules false (((↑C : ℝ) : ℝ)) aux4_8;
      let aux4_51 := (@Rules.nat_rules C).1;
      let aux4_52 := (@Rules.pow_rules false aux4_7 C).2;
      let aux4_53 := @Rules.mul_rules false aux4_7 aux4_47;
      let aux4_54 := @chainWS ((0 : ℝ)) aux4_6 aux4_7 (@RealTerm.weaken ((0 : ℝ)) aux4_6
          (show (((0 : ℝ)) : ℝ) < aux4_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 1 (@Asym.envelopeLeft aux4_6 aux4_0 aux4_5
          (@RealTerm.reflex aux4_6))).1)])) (@Asym.wideHead false aux4_6 3 aux4_7 aux4_10);
      let aux4_55 := aux4_53.1 aux4_54 (aux4_52.1 aux4_54);
      let aux4_56 := aux4_53.2.2.2.2.2.2.2.2.2.2.1 aux4_55;
      let aux4_57 := (@Rules.npowLit false aux4_45 60 rfl).2;
      let aux4_58 := @Rules.mul_rules false aux4_40 aux4_43;
      let aux4_59 := aux4_58.2.2.2.2.2.2.2.2.2.2.1 (aux4_58.1 (aux4_42.1 aux4_54) (aux4_57.1 aux4_55));
      let aux4_60 := show (((0 : ℝ)) : ℝ) < aux4_22 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux4_41 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux4_8 from aux4_36), (show (aux4_41 : ℝ) = (100 * aux4_8) from aux4_42.2.1)]),
          (show (((0 : ℝ)) : ℝ) ≤ aux4_44 from @RealTerm.weaken ((0 : ℝ)) aux4_44
          (show (((0 : ℝ)) : ℝ) < aux4_44 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux4_46 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < aux4_8 from aux4_36), (show (((0 : ℝ)) : ℝ) ≤ aux4_48
          from @chainWW ((0 : ℝ)) aux4_49 aux4_48 (aux4_50.2.2.2.2.1 aux4_51 (@RealTerm.weaken ((0 : ℝ)) aux4_8 aux4_36))
          (@RealTerm.eqGe aux4_48 aux4_49 aux4_52.2.1)), (show (aux4_46 : ℝ) = (aux4_8 + aux4_48) from aux4_56)]),
          (show (aux4_44 : ℝ) = (60 * aux4_46) from aux4_57.2.1)])), (show (aux4_22 : ℝ) = (aux4_41 + aux4_44) from aux4_59)];
      let aux4_61 : ℝ := @Rules.L false aux4_9;
      let aux4_62 := @chainWS ((0 : ℝ)) aux4_6 aux4_9 (@RealTerm.weaken ((0 : ℝ)) aux4_6
          (show (((0 : ℝ)) : ℝ) < aux4_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 1 (@Asym.envelopeLeft aux4_6 aux4_0 aux4_5
          (@RealTerm.reflex aux4_6))).1)])) aux4_13;
      let aux4_63 : ℝ := @Rules.L false aux4_49;
      let aux4_64 : ℝ := (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) * ((↑C : ℝ) * 1) : ℝ);
      let aux4_65 : ℝ := (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) * 1 : ℝ);
      let aux4_66 := @Monomial.Proof.single aux4_8;
      let aux4_67 := @Monomial.Proof.single (((↑C : ℝ) : ℝ));
      let aux4_68 := @Monomial.Proof.left (((↑C : ℝ) * 1 : ℝ));
      let aux4_69 := @Monomial.Proof.right (((↑C : ℝ) * 1 : ℝ));
      let aux4_70 := @Monomial.Proof.rfl' 1;
      let aux4_71 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (Real.log (↑premise1 : ℝ)) : ℝ);
      let aux4_72 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux4_73 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux4_74 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) *
          ((Nat.cast (C + 5) : ℝ) * 1) : ℝ);
      let aux4_75 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) * 1 : ℝ);
      let aux4_76 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux4_77 := @Monomial.Proof.single aux4_9;
      let aux4_78 := @Monomial.Proof.single aux4_73;
      let aux4_79 := @Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise1 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux4_15 aux4_74 (@Monomial.Proof.merge aux4_9 aux4_73 aux4_75 aux4_76
          aux4_74 aux4_77 aux4_78 (@Monomial.Proof.takeL aux4_9 1 aux4_76 aux4_76 (@Monomial.Proof.left aux4_76)))
          (@Monomial.Proof.merge aux4_73 aux4_9 aux4_76 aux4_75 aux4_74 aux4_78 aux4_77
          (@Monomial.Proof.takeR aux4_9 aux4_76 1 aux4_76 (@Monomial.Proof.right aux4_76)));
      let aux4_80 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) *
          ((↑C : ℝ) * 1) : ℝ);
      let aux4_81 := @Monomial.Proof.rfl' aux4_72;
      let aux4_82 := @Monomial.Proof.dist aux4_9 aux4_73 ((((↑C : ℝ) : ℝ)) + (((Nat.cast 5 : ℝ) : ℝ))) aux4_15
          (aux4_71 + aux4_72) aux4_79 (@Monomial.Proof.add aux4_9 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux4_71 aux4_72
          (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) *
          (↑C : ℝ) : ℝ)) aux4_71 aux4_80 (@Monomial.Proof.merge aux4_9 (((↑C : ℝ) : ℝ)) aux4_75
          (((↑C : ℝ) * 1 : ℝ)) aux4_80 aux4_77 aux4_67 (@Monomial.Proof.takeL aux4_9 1 (((↑C : ℝ) * 1 : ℝ))
          (((↑C : ℝ) * 1 : ℝ)) aux4_68)) (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux4_9
          (((↑C : ℝ) * 1 : ℝ)) aux4_75 aux4_80 aux4_67 aux4_77 (@Monomial.Proof.takeR aux4_9 (((↑C : ℝ) * 1 : ℝ)) 1
          (((↑C : ℝ) * 1 : ℝ)) aux4_69))) aux4_81) (@Rules.nat_add C 5);
      let aux4_83 := @Monomial.Proof.join aux4_75 aux4_9 aux4_75 (@Monomial.Proof.merge aux4_9 1 aux4_75 1 aux4_75 aux4_77 aux4_70
          (@Monomial.Proof.right aux4_75)) aux4_77;
      let aux4_84 := @Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5);
      let aux4_85 := @Monomial.Proof.dist aux4_9 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux4_72 (5 * aux4_9) aux4_81
          (@Monomial.Proof.scale aux4_9 5 1 aux4_9 aux4_83) aux4_84;
      let aux4_86 : ℝ := (Real.log (↑premise1 : ℝ) ^ C : ℝ);
      let aux4_87 : ℝ := @Rules.L false aux4_86;
      show False from by
          have normalize0 := (show (aux4_34 : ℝ) ≤ (aux4_39 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux4_33 aux4_38
              (@chainWS ((0 : ℝ)) aux4_16 aux4_33 (aux4_19.1 (@RealTerm.weaken ((0 : ℝ)) aux4_8 aux4_36)) aux4_35)
              (show (aux4_33 : ℝ) ≤ (2 * aux4_38) from by linarith only [(show (aux4_16 : ℝ) < aux4_33 from aux4_35),
              (show (aux4_33 : ℝ) = (aux4_86 + aux4_38) from @Rules.add_rule aux4_86 aux4_38),
              (show ((2 * aux4_86) : ℝ) < aux4_16 from @RealTerm.notLe aux4_16 (2 * aux4_86) (@revLe
              (@RealTerm.le aux4_16 (2 * aux4_86)) aux4_17 (aux4_87 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 1 aux4_16 aux4_86 aux4_37)
              (show ((aux4_87 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) : ℝ) < aux4_17 from by
              simp only [Nat.cast_zero, Nat.cast_one]
              linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux4_17 : ℝ) = aux4_15 from aux4_19.2.2.1),
                  (show (aux4_87 : ℝ) = aux4_71 from (((@Rules.pow_rules false aux4_18 C).2).2).1),
                  (show (aux4_15 : ℝ) = (aux4_71 + aux4_72) from aux4_82), (show (aux4_72 : ℝ) = (5 * aux4_9) from aux4_85),
                  (show ((18446744073709551616 * 1) : ℝ) < aux4_9 from @RealTerm.notLe aux4_9 (18446744073709551616 * 1) (@revLe
                  (@RealTerm.le aux4_9 (18446744073709551616 * 1)) aux4_61 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
                  (@Rules.compareLe false false false 0 64 aux4_9 1 aux4_62)
                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux4_61 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                  (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2)]),
                  (show ((9609216 * 1) : ℝ) < aux4_61 from @chainSW (9609216 * 1) aux4_6 aux4_61
                  (show ((9609216 * 1) : ℝ) < aux4_6 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_3)
                  from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_25) from by linarith only [
                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
                  (show (aux4_25 : ℝ) = (@Rules.L false 2) from aux4_30)]),
                  (show ((20493 * 1) : ℝ) < (3200 * aux4_26) from by linarith only [
                  (show ((20493 * 1) : ℝ) < (12800 * aux4_28) from by linarith only [
                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_28) from aux4_29.1)]),
                  (show (aux4_26 : ℝ) = (4 * aux4_28) from aux4_31)]), (show (aux4_3 : ℝ) = ((4 * aux4_25) + aux4_26)
                  from aux4_27)]), (show ((1048576 * aux4_3) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 aux4_3
                  (@Asym.envelopeRight aux4_6 aux4_2 aux4_4 aux4_32)).1)]) (@RealTerm.weaken aux4_6 aux4_61
                  (@Asym.wideHead false aux4_6 0 aux4_61 (@Asym.wideTail false aux4_6 0 aux4_9 aux4_12)))),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))])))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux4_6 : ℝ) < aux4_9 from aux4_13), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2),
              (show (aux4_17 : ℝ) = aux4_15 from aux4_19.2.2.1), (show (aux4_21 : ℝ) = (2 * aux4_23) from aux4_24.2.1),
              (show (aux4_3 : ℝ) = ((4 * aux4_25) + aux4_26) from aux4_27),
              (show ((256 * aux4_28) : ℝ) ≤ (595 * (@Rules.L false 2)) from aux4_29.2),
              (show (aux4_25 : ℝ) = (@Rules.L false 2) from aux4_30), (show (aux4_26 : ℝ) = (4 * aux4_28) from aux4_31),
              (show ((1048576 * aux4_1) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 aux4_1
              (@Asym.envelopeLeft aux4_6 aux4_2 aux4_4 aux4_32)).1), (show (aux4_17 : ℝ) < aux4_34
              from @liftLt false aux4_16 aux4_33 aux4_35 aux4_37), (show (aux4_39 : ℝ) = (aux4_21 + aux4_3) from
              (@Rules.Scale.lift false aux4_38 aux4_20 false 10000 1 (@Rules.Scale.left 10000 aux4_20 false 10000 1
              (@Rules.Scale.nat 10000)) rfl).1 (aux4_24.1 aux4_60)), (show ((18446744073709551616 * 1) : ℝ) < aux4_9
              from @RealTerm.notLe aux4_9 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_9 (18446744073709551616 * 1)) aux4_61 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_9 1 aux4_62) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_61 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_61 from @chainSW (9609216 * 1) aux4_6 aux4_61
              (show ((9609216 * 1) : ℝ) < aux4_6 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_3)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_25) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show (aux4_25 : ℝ) = (@Rules.L false 2) from aux4_30)]), (show ((20493 * 1) : ℝ) < (3200 * aux4_26)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_28) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_28) from aux4_29.1)]),
              (show (aux4_26 : ℝ) = (4 * aux4_28) from aux4_31)]), (show (aux4_3 : ℝ) = ((4 * aux4_25) + aux4_26) from aux4_27)]),
              (show ((1048576 * aux4_3) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 aux4_3
              (@Asym.envelopeRight aux4_6 aux4_2 aux4_4 aux4_32)).1)]) (@RealTerm.weaken aux4_6 aux4_61
              (@Asym.wideHead false aux4_6 0 aux4_61 (@Asym.wideTail false aux4_6 0 aux4_9 aux4_12)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux4_63 : ℝ) = (aux4_1 + aux4_9)
              from aux4_50.2.2.2.2.2.2.2.2.2.2.1 (aux4_50.1 (show (((0 : ℝ)) : ℝ) < (((↑C : ℝ) : ℝ)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
              (show ((88 * 1) : ℝ) < (15 * (((↑C : ℝ) : ℝ))) from @RealTerm.notLe (15 * (((↑C : ℝ) : ℝ))) (88 * 1) (@revLe
              (@RealTerm.le (15 * (((↑C : ℝ) : ℝ))) (88 * 1)) (15 * aux4_49) (88 * aux4_8)
              (@Project.posLe aux4_8 (15 * (((↑C : ℝ) : ℝ))) (88 * 1) (15 * aux4_49) (88 * aux4_8)
              (@Monomial.Proof.scale aux4_8 15 (((↑C : ℝ) : ℝ)) aux4_49 (@Monomial.Proof.join
              ((Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) * (↑C : ℝ) : ℝ)) aux4_49 aux4_64
              (@Monomial.Proof.merge aux4_8 (((↑C : ℝ) : ℝ)) aux4_65 (((↑C : ℝ) * 1 : ℝ)) aux4_64 aux4_66 aux4_67
              (@Monomial.Proof.takeL aux4_8 1 (((↑C : ℝ) * 1 : ℝ)) (((↑C : ℝ) * 1 : ℝ)) aux4_68))
              (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux4_8 (((↑C : ℝ) * 1 : ℝ)) aux4_65 aux4_64 aux4_67 aux4_66
              (@Monomial.Proof.takeR aux4_8 (((↑C : ℝ) * 1 : ℝ)) 1 (((↑C : ℝ) * 1 : ℝ)) aux4_69))))
              (@Monomial.Proof.scale aux4_8 88 1 aux4_8 (@Monomial.Proof.join aux4_65 aux4_8 aux4_65
              (@Monomial.Proof.merge aux4_8 1 aux4_65 1 aux4_65 aux4_66 aux4_70
              (@Monomial.Proof.right aux4_65)) aux4_66)) aux4_36) (show ((88 * aux4_8) : ℝ) < (15 * aux4_49) from by linarith only [
              (show (aux4_41 : ℝ) = (100 * aux4_8) from aux4_42.2.1), (show (aux4_44 : ℝ) = (60 * aux4_46) from aux4_57.2.1),
              (show (aux4_48 : ℝ) = aux4_49 from aux4_52.2.1), (show (aux4_46 : ℝ) = (aux4_8 + aux4_48) from aux4_56),
              (show (aux4_22 : ℝ) = (aux4_41 + aux4_44) from aux4_59), (show ((512 * aux4_8) : ℝ) < aux4_22
              from @RealTerm.notLe aux4_22 (512 * aux4_8) (@revLe (@RealTerm.le aux4_22 (512 * aux4_8)) aux4_23 (aux4_9 + (9 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 9 aux4_22 aux4_8 aux4_60)
              (show ((aux4_9 + (9 * (@Rules.L false 2))) : ℝ) < aux4_23 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2),
              (show (aux4_17 : ℝ) = aux4_15 from aux4_19.2.2.1), (show (aux4_21 : ℝ) = (2 * aux4_23) from aux4_24.2.1),
              (show (aux4_15 : ℝ) = (aux4_71 + aux4_72) from aux4_82), (show (aux4_72 : ℝ) = (5 * aux4_9) from aux4_85),
              (show (((0 : ℝ)) : ℝ) ≤ aux4_71 from (((((@Rules.mul_rules false (((↑C : ℝ) : ℝ))
              (@Rules.L false aux4_18)).2).2).2).2).1 aux4_51 (@RealTerm.weaken ((0 : ℝ)) aux4_9 aux4_62)),
              (show ((18446744073709551616 * 1) : ℝ) < aux4_9 from @RealTerm.notLe aux4_9 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_9 (18446744073709551616 * 1)) aux4_61 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_9 1 aux4_62) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_61 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_61 from @chainSW (9609216 * 1) aux4_6 aux4_61
              (show ((9609216 * 1) : ℝ) < aux4_6 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_3)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_25) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show (aux4_25 : ℝ) = (@Rules.L false 2) from aux4_30)]), (show ((20493 * 1) : ℝ) < (3200 * aux4_26)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_28) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_28) from aux4_29.1)]),
              (show (aux4_26 : ℝ) = (4 * aux4_28) from aux4_31)]), (show (aux4_3 : ℝ) = ((4 * aux4_25) + aux4_26) from aux4_27)]),
              (show ((1048576 * aux4_3) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 aux4_3
              (@Asym.envelopeRight aux4_6 aux4_2 aux4_4 aux4_32)).1)]) (@RealTerm.weaken aux4_6 aux4_61
              (@Asym.wideHead false aux4_6 0 aux4_61 (@Asym.wideTail false aux4_6 0 aux4_9 aux4_12)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux4_17 : ℝ) ≤ (aux4_21 + (15 *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 15 aux4_16 aux4_20 aux4_37 premise4)])))])))])
              aux4_36)), (show ((163 * aux4_9) : ℝ) < (15 * aux4_15) from @Project.posLt aux4_9 (163 * 1) (15 * aux4_73)
              (163 * aux4_9) (15 * aux4_15) (@Monomial.Proof.scale aux4_9 163 1 aux4_9 aux4_83)
              (@Monomial.Proof.scale aux4_9 15 aux4_73 aux4_15 aux4_79) aux4_62
              (show ((163 * 1) : ℝ) < (15 * aux4_73) from by linarith only [(show ((88 * 1) : ℝ) < (15 * (((↑C : ℝ) : ℝ)))
              from @RealTerm.notLe (15 * (((↑C : ℝ) : ℝ))) (88 * 1) (@revLe
              (@RealTerm.le (15 * (((↑C : ℝ) : ℝ))) (88 * 1)) (15 * aux4_49) (88 * aux4_8)
              (@Project.posLe aux4_8 (15 * (((↑C : ℝ) : ℝ))) (88 * 1) (15 * aux4_49) (88 * aux4_8)
              (@Monomial.Proof.scale aux4_8 15 (((↑C : ℝ) : ℝ)) aux4_49 (@Monomial.Proof.join
              ((Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) * (↑C : ℝ) : ℝ)) aux4_49 aux4_64
              (@Monomial.Proof.merge aux4_8 (((↑C : ℝ) : ℝ)) aux4_65 (((↑C : ℝ) * 1 : ℝ)) aux4_64 aux4_66 aux4_67
              (@Monomial.Proof.takeL aux4_8 1 (((↑C : ℝ) * 1 : ℝ)) (((↑C : ℝ) * 1 : ℝ)) aux4_68))
              (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux4_8 (((↑C : ℝ) * 1 : ℝ)) aux4_65 aux4_64 aux4_67 aux4_66
              (@Monomial.Proof.takeR aux4_8 (((↑C : ℝ) * 1 : ℝ)) 1 (((↑C : ℝ) * 1 : ℝ)) aux4_69))))
              (@Monomial.Proof.scale aux4_8 88 1 aux4_8 (@Monomial.Proof.join aux4_65 aux4_8 aux4_65
              (@Monomial.Proof.merge aux4_8 1 aux4_65 1 aux4_65 aux4_66 aux4_70
              (@Monomial.Proof.right aux4_65)) aux4_66)) aux4_36) (show ((88 * aux4_8) : ℝ) < (15 * aux4_49) from by linarith only [
              (show (aux4_41 : ℝ) = (100 * aux4_8) from aux4_42.2.1), (show (aux4_44 : ℝ) = (60 * aux4_46) from aux4_57.2.1),
              (show (aux4_48 : ℝ) = aux4_49 from aux4_52.2.1), (show (aux4_46 : ℝ) = (aux4_8 + aux4_48) from aux4_56),
              (show (aux4_22 : ℝ) = (aux4_41 + aux4_44) from aux4_59), (show ((512 * aux4_8) : ℝ) < aux4_22
              from @RealTerm.notLe aux4_22 (512 * aux4_8) (@revLe (@RealTerm.le aux4_22 (512 * aux4_8)) aux4_23 (aux4_9 + (9 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 9 aux4_22 aux4_8 aux4_60)
              (show ((aux4_9 + (9 * (@Rules.L false 2))) : ℝ) < aux4_23 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2),
              (show (aux4_17 : ℝ) = aux4_15 from aux4_19.2.2.1), (show (aux4_21 : ℝ) = (2 * aux4_23) from aux4_24.2.1),
              (show (aux4_15 : ℝ) = (aux4_71 + aux4_72) from aux4_82), (show (aux4_72 : ℝ) = (5 * aux4_9) from aux4_85),
              (show (((0 : ℝ)) : ℝ) ≤ aux4_71 from (((((@Rules.mul_rules false (((↑C : ℝ) : ℝ))
              (@Rules.L false aux4_18)).2).2).2).2).1 aux4_51 (@RealTerm.weaken ((0 : ℝ)) aux4_9 aux4_62)),
              (show ((18446744073709551616 * 1) : ℝ) < aux4_9 from @RealTerm.notLe aux4_9 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_9 (18446744073709551616 * 1)) aux4_61 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_9 1 aux4_62) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_61 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_61 from @chainSW (9609216 * 1) aux4_6 aux4_61
              (show ((9609216 * 1) : ℝ) < aux4_6 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_3)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_25) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show (aux4_25 : ℝ) = (@Rules.L false 2) from aux4_30)]), (show ((20493 * 1) : ℝ) < (3200 * aux4_26)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_28) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_28) from aux4_29.1)]),
              (show (aux4_26 : ℝ) = (4 * aux4_28) from aux4_31)]), (show (aux4_3 : ℝ) = ((4 * aux4_25) + aux4_26) from aux4_27)]),
              (show ((1048576 * aux4_3) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 aux4_3
              (@Asym.envelopeRight aux4_6 aux4_2 aux4_4 aux4_32)).1)]) (@RealTerm.weaken aux4_6 aux4_61
              (@Asym.wideHead false aux4_6 0 aux4_61 (@Asym.wideTail false aux4_6 0 aux4_9 aux4_12)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux4_17 : ℝ) ≤ (aux4_21 + (15 *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 15 aux4_16 aux4_20 aux4_37 premise4)])))]))),
              (show ((5 * 1) : ℝ) ≤ (((Nat.cast 5 : ℝ) : ℝ)) from @RealTerm.eqGe (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux4_84),
              (show (aux4_73 : ℝ) = ((((↑C : ℝ) : ℝ)) + (((Nat.cast 5 : ℝ) : ℝ))) from @Rules.nat_add C 5)])), normalize0,
              (show (aux4_23 : ℝ) ≤ (aux4_63 + (7 * (@Rules.L false 2))) from @Rules.compareLe false false false 0 7 aux4_22
              aux4_49 aux4_60 (show (aux4_22 : ℝ) ≤ (128 * aux4_49) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux4_41 : ℝ) = (100 * aux4_8) from aux4_42.2.1),
              (show (aux4_44 : ℝ) = (60 * aux4_46) from aux4_57.2.1), (show (aux4_48 : ℝ) = aux4_49 from aux4_52.2.1),
              (show ((65536 * aux4_9) : ℝ) < (aux4_8 + (1048576 * 1)) from ((@Rules.log_rules false aux4_8).2).1
              (@RealTerm.weaken ((0 : ℝ)) aux4_8 aux4_36)), (show (aux4_46 : ℝ) = (aux4_8 + aux4_48) from aux4_56),
              (show (aux4_22 : ℝ) = (aux4_41 + aux4_44) from aux4_59), (show ((18446744073709551616 * 1) : ℝ) < aux4_9
              from @RealTerm.notLe aux4_9 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_9 (18446744073709551616 * 1)) aux4_61 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_9 1 aux4_62) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_61 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_61 from @chainSW (9609216 * 1) aux4_6 aux4_61
              (show ((9609216 * 1) : ℝ) < aux4_6 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_3)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_25) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show (aux4_25 : ℝ) = (@Rules.L false 2) from aux4_30)]), (show ((20493 * 1) : ℝ) < (3200 * aux4_26)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_28) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_28) from aux4_29.1)]),
              (show (aux4_26 : ℝ) = (4 * aux4_28) from aux4_31)]), (show (aux4_3 : ℝ) = ((4 * aux4_25) + aux4_26) from aux4_27)]),
              (show ((1048576 * aux4_3) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 aux4_3
              (@Asym.envelopeRight aux4_6 aux4_2 aux4_4 aux4_32)).1)]) (@RealTerm.weaken aux4_6 aux4_61
              (@Asym.wideHead false aux4_6 0 aux4_61 (@Asym.wideTail false aux4_6 0 aux4_9 aux4_12)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((512 * aux4_8) : ℝ) < aux4_22
              from @RealTerm.notLe aux4_22 (512 * aux4_8) (@revLe (@RealTerm.le aux4_22 (512 * aux4_8)) aux4_23 (aux4_9 + (9 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 9 aux4_22 aux4_8 aux4_60)
              (show ((aux4_9 + (9 * (@Rules.L false 2))) : ℝ) < aux4_23 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2),
              (show (aux4_17 : ℝ) = aux4_15 from aux4_19.2.2.1), (show (aux4_21 : ℝ) = (2 * aux4_23) from aux4_24.2.1),
              (show (aux4_15 : ℝ) = (aux4_71 + aux4_72) from aux4_82), (show (aux4_72 : ℝ) = (5 * aux4_9) from aux4_85),
              (show (((0 : ℝ)) : ℝ) ≤ aux4_71 from (((((@Rules.mul_rules false (((↑C : ℝ) : ℝ))
              (@Rules.L false aux4_18)).2).2).2).2).1 aux4_51 (@RealTerm.weaken ((0 : ℝ)) aux4_9 aux4_62)),
              (show ((18446744073709551616 * 1) : ℝ) < aux4_9 from @RealTerm.notLe aux4_9 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_9 (18446744073709551616 * 1)) aux4_61 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_9 1 aux4_62) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_61 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_14.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_61 from @chainSW (9609216 * 1) aux4_6 aux4_61
              (show ((9609216 * 1) : ℝ) < aux4_6 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_3)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_25) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show (aux4_25 : ℝ) = (@Rules.L false 2) from aux4_30)]), (show ((20493 * 1) : ℝ) < (3200 * aux4_26)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_28) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_14.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_28) from aux4_29.1)]),
              (show (aux4_26 : ℝ) = (4 * aux4_28) from aux4_31)]), (show (aux4_3 : ℝ) = ((4 * aux4_25) + aux4_26) from aux4_27)]),
              (show ((1048576 * aux4_3) : ℝ) ≤ aux4_6 from (@Asym.costSpecs aux4_6 1048576 aux4_3
              (@Asym.envelopeRight aux4_6 aux4_2 aux4_4 aux4_32)).1)]) (@RealTerm.weaken aux4_6 aux4_61
              (@Asym.wideHead false aux4_6 0 aux4_61 (@Asym.wideTail false aux4_6 0 aux4_9 aux4_12)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux4_17 : ℝ) ≤ (aux4_21 + (15 *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 15 aux4_16 aux4_20 aux4_37 premise4)])))]))])
              (fun premise4 => let aux4_0 := @Rules.log_two_false;
      let aux4_1 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (Real.log (↑premise1 : ℝ)) : ℝ);
      let aux4_2 : ℝ := (Real.log (↑premise1 : ℝ) ^ (C + 5) : ℝ);
      let aux4_3 : ℝ := @Rules.L false aux4_2;
      let aux4_4 : ℝ := (Real.log (↑premise1 : ℝ) : ℝ);
      let aux4_5 := (@Rules.pow_rules false aux4_4 (C + 5)).2;
      let aux4_6 : ℝ := (Real.log (↑premise1 : ℝ) ^ C : ℝ);
      let aux4_7 : ℝ := @Rules.L false aux4_6;
      let aux4_8 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (Real.log (↑premise1 : ℝ)) : ℝ);
      let aux4_9 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux4_10 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux4_11 : ℝ := @Rules.L false aux4_10;
      let aux4_12 : ℝ := @Rules.L false aux4_11;
      let aux4_13 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux4_14 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) *
          ((Nat.cast (C + 5) : ℝ) * 1) : ℝ);
      let aux4_15 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) * 1 : ℝ);
      let aux4_16 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux4_17 := @Monomial.Proof.single aux4_12;
      let aux4_18 := @Monomial.Proof.single aux4_13;
      let aux4_19 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) *
          ((↑C : ℝ) * 1) : ℝ);
      let aux4_20 := @Monomial.Proof.single (((↑C : ℝ) : ℝ));
      let aux4_21 := @Monomial.Proof.rfl' aux4_9;
      let aux4_22 : ℝ := @Rules.L false aux4_12;
      let aux4_23 : ℝ := @Asym.costOf 1048576 1;
      let aux4_24 : ℝ := @Asym.costOf 1048576 (@Rules.L false (((↑C : ℝ) : ℝ)));
      let aux4_25 : ℝ := @Rules.Scale.K false 10000 1;
      let aux4_26 : ℝ := @Asym.costOf 1048576 aux4_25;
      let aux4_27 : ℝ := @Asym.envelope aux4_24 aux4_26;
      let aux4_28 : ℝ := @Asym.envelope aux4_23 aux4_27;
      let aux4_29 := @Internal.here ℕ atTop (fun premise5 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (((↑C : ℝ) : ℝ)))) (@Asym.costOf 1048576
          (@Rules.Scale.K false 10000 1)))) 3 (((↑premise5 : ℝ) : ℝ))) (@Asym.natTop false aux4_28 3 ℕ atTop
          (fun premise5 => premise5) (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.2.2.1;
      let aux4_30 := @Asym.wideTail false aux4_28 2 aux4_10 aux4_29;
      let aux4_31 := @Asym.wideTail false aux4_28 1 aux4_11 aux4_30;
      let aux4_32 : ℝ := @Rules.Scale.K false 2 1;
      let aux4_33 : ℝ := @Rules.Scale.K false 625 1;
      let aux4_34 : ℝ := @Rules.Scale.K false 5 1;
      let aux4_35 := @chainWS ((0 : ℝ)) aux4_28 aux4_11 (@RealTerm.weaken ((0 : ℝ)) aux4_28
          (show (((0 : ℝ)) : ℝ) < aux4_28 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux4_28 from (@Asym.costSpecs aux4_28 1048576 1 (@Asym.envelopeLeft aux4_28 aux4_23 aux4_27
          (@RealTerm.reflex aux4_28))).1)])) (@Asym.wideHead false aux4_28 2 aux4_11 aux4_30);
      let aux4_36 : ℝ := (Real.log (↑premise1 : ℝ) ^ C + 10000 * Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) *
          (↑premise1 : ℝ) ^ C) ^ 60) ^ 2 : ℝ);
      let aux4_37 : ℝ := (10000 * Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60) ^ 2 : ℝ);
      let aux4_38 : ℝ := (Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60) ^ 2 : ℝ);
      let aux4_39 : ℝ := @Rules.L false (((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ));
      let aux4_40 : ℝ := @Rules.L false aux4_39;
      let aux4_41 : ℝ := @Rules.L false aux4_38;
      let aux4_42 : ℝ := (Real.log ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60) : ℝ);
      let aux4_43 : ℝ := ((↑premise1 : ℝ) ^ 100 : ℝ);
      let aux4_44 : ℝ := @Rules.L false aux4_43;
      let aux4_45 := (@Rules.npowLit false aux4_10 100 rfl).2;
      let aux4_46 : ℝ := ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C : ℝ);
      let aux4_47 : ℝ := @Rules.L false aux4_46;
      let aux4_48 : ℝ := (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux4_49 : ℝ := @Rules.L false aux4_48;
      let aux4_50 := (@Rules.npowLit false aux4_46 60 rfl).2;
      let aux4_51 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux4_52 : ℝ := ((↑premise1 : ℝ) ^ C : ℝ);
      let aux4_53 : ℝ := @Rules.L false aux4_52;
      let aux4_54 := (@Rules.pow_rules false aux4_10 C).2;
      let aux4_55 := @Rules.mul_rules false aux4_10 aux4_52;
      let aux4_56 := @chainWS ((0 : ℝ)) aux4_28 aux4_10 (@RealTerm.weaken ((0 : ℝ)) aux4_28
          (show (((0 : ℝ)) : ℝ) < aux4_28 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux4_28 from (@Asym.costSpecs aux4_28 1048576 1 (@Asym.envelopeLeft aux4_28 aux4_23 aux4_27
          (@RealTerm.reflex aux4_28))).1)])) (@Asym.wideHead false aux4_28 3 aux4_10 aux4_29);
      let aux4_57 := aux4_55.1 aux4_56 (aux4_54.1 aux4_56);
      let aux4_58 := @Rules.mul_rules false aux4_43 aux4_48;
      show False from by
          have normalize0 := (show (aux4_3 : ℝ) ≤ (aux4_7 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux4_2 aux4_6 (aux4_5.1 aux4_35)
              (show (aux4_2 : ℝ) ≤ (2 * aux4_6) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_0.1),
              (show (aux4_2 : ℝ) < aux4_36 from @Asym.realNLe aux4_36 aux4_2 premise3),
              (show (aux4_36 : ℝ) = (aux4_6 + aux4_37) from @Rules.add_rule aux4_6 aux4_37),
              (show (aux4_37 : ℝ) = (10000 * aux4_38) from @Rules.Scale.linear aux4_37 aux4_38 false 10000 0
              (@Rules.Scale.left 10000 aux4_38 false 10000 1 (@Rules.Scale.nat 10000))),
              (show (aux4_41 : ℝ) = (2 * aux4_40) from (((@Rules.npowLit false aux4_42 2 rfl).2).2).1),
              (show ((65536 * aux4_41) : ℝ) < (aux4_38 + (1048576 * 1)) from ((@Rules.log_rules false aux4_38).2).1
              ((@Rules.powEvenRules aux4_42 2 (@Rules.powEven 1)).1)), (show ((18446744073709551616 * 1) : ℝ) < aux4_12
              from @RealTerm.notLe aux4_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_12 (18446744073709551616 * 1)) aux4_22 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_12 1 (@chainWS ((0 : ℝ)) aux4_28 aux4_12
              (@RealTerm.weaken ((0 : ℝ)) aux4_28 (show (((0 : ℝ)) : ℝ) < aux4_28 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux4_28 from
              (@Asym.costSpecs aux4_28 1048576 1 (@Asym.envelopeLeft aux4_28 aux4_23 aux4_27 (@RealTerm.reflex aux4_28))).1)]))
              (@Asym.wideHead false aux4_28 1 aux4_12 aux4_31))) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_22 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_0.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_22 from @chainSW (9609216 * 1) aux4_28 aux4_22
              (show ((9609216 * 1) : ℝ) < aux4_28 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_25)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_32) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_0.1),
              (show (aux4_32 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false)]),
              (show ((20493 * 1) : ℝ) < (3200 * aux4_33) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_34)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_0.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_34) from
              (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)]), (show (aux4_33 : ℝ) = (4 * aux4_34)
              from @Rules.Scale.Kpower false 625 4 5 rfl)]), (show (aux4_25 : ℝ) = ((4 * aux4_32) + aux4_33)
              from @Rules.Scale.Kproduct false 10000 4 2 625 rfl rfl)]), (show ((1048576 * aux4_25) : ℝ) ≤ aux4_28 from
              (@Asym.costSpecs aux4_28 1048576 aux4_25 (@Asym.envelopeRight aux4_28 aux4_24 aux4_26
              (@Asym.envelopeRight aux4_28 aux4_23 aux4_27 (@RealTerm.reflex aux4_28)))).1)]) (@RealTerm.weaken aux4_28 aux4_22
              (@Asym.wideHead false aux4_28 0 aux4_22 (@Asym.wideTail false aux4_28 0 aux4_12 aux4_31)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((aux4_12 + (7 *
              (@Rules.L false 2))) : ℝ) ≤ aux4_40 from @Rules.compareLe false false false 7 0 aux4_11 aux4_39 aux4_35
              (show ((128 * aux4_11) : ℝ) ≤ aux4_39 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show (aux4_44 : ℝ) = (100 * aux4_11) from aux4_45.2.1), (show (aux4_49 : ℝ) = (60 * aux4_47) from aux4_50.2.1),
              (show (aux4_53 : ℝ) = aux4_51 from aux4_54.2.1), (show ((65536 * aux4_12) : ℝ) < (aux4_11 + (1048576 * 1))
              from ((@Rules.log_rules false aux4_11).2).1 (@RealTerm.weaken ((0 : ℝ)) aux4_11 aux4_35)),
              (show (((0 : ℝ)) : ℝ) ≤ aux4_51 from (((((@Rules.mul_rules false (((↑C : ℝ) : ℝ)) aux4_11).2).2).2).2).1
              ((@Rules.nat_rules C).1) (@RealTerm.weaken ((0 : ℝ)) aux4_11 aux4_35)),
              (show (aux4_47 : ℝ) = (aux4_11 + aux4_53) from aux4_55.2.2.2.2.2.2.2.2.2.2.1 aux4_57),
              (show (aux4_39 : ℝ) = (aux4_44 + aux4_49) from aux4_58.2.2.2.2.2.2.2.2.2.2.1 (aux4_58.1 (aux4_45.1 aux4_56)
              (aux4_50.1 aux4_57))), (show ((18446744073709551616 * 1) : ℝ) < aux4_12
              from @RealTerm.notLe aux4_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_12 (18446744073709551616 * 1)) aux4_22 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_12 1 (@chainWS ((0 : ℝ)) aux4_28 aux4_12
              (@RealTerm.weaken ((0 : ℝ)) aux4_28 (show (((0 : ℝ)) : ℝ) < aux4_28 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux4_28 from
              (@Asym.costSpecs aux4_28 1048576 1 (@Asym.envelopeLeft aux4_28 aux4_23 aux4_27 (@RealTerm.reflex aux4_28))).1)]))
              (@Asym.wideHead false aux4_28 1 aux4_12 aux4_31))) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_22 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_0.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_22 from @chainSW (9609216 * 1) aux4_28 aux4_22
              (show ((9609216 * 1) : ℝ) < aux4_28 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_25)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_32) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_0.1),
              (show (aux4_32 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false)]),
              (show ((20493 * 1) : ℝ) < (3200 * aux4_33) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_34)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_0.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_34) from
              (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)]), (show (aux4_33 : ℝ) = (4 * aux4_34)
              from @Rules.Scale.Kpower false 625 4 5 rfl)]), (show (aux4_25 : ℝ) = ((4 * aux4_32) + aux4_33)
              from @Rules.Scale.Kproduct false 10000 4 2 625 rfl rfl)]), (show ((1048576 * aux4_25) : ℝ) ≤ aux4_28 from
              (@Asym.costSpecs aux4_28 1048576 aux4_25 (@Asym.envelopeRight aux4_28 aux4_24 aux4_26
              (@Asym.envelopeRight aux4_28 aux4_23 aux4_27 (@RealTerm.reflex aux4_28)))).1)]) (@RealTerm.weaken aux4_28 aux4_22
              (@Asym.wideHead false aux4_28 0 aux4_22 (@Asym.wideTail false aux4_28 0 aux4_12 aux4_31)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))])), (show ((32768 * aux4_38) : ℝ) < aux4_2 from premise4)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_0.2),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux4_3 : ℝ) = aux4_1 from aux4_5.2.1),
              (show (aux4_7 : ℝ) = aux4_8 from (((@Rules.pow_rules false aux4_4 C).2).2).1),
              (show (aux4_1 : ℝ) = (aux4_8 + aux4_9) from @Monomial.Proof.dist aux4_12 aux4_13 ((((↑C : ℝ) : ℝ)) +
              (((Nat.cast 5 : ℝ) : ℝ))) aux4_1 (aux4_8 + aux4_9) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
              (Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux4_1 aux4_14
              (@Monomial.Proof.merge aux4_12 aux4_13 aux4_15 aux4_16 aux4_14 aux4_17 aux4_18
              (@Monomial.Proof.takeL aux4_12 1 aux4_16 aux4_16 (@Monomial.Proof.left aux4_16)))
              (@Monomial.Proof.merge aux4_13 aux4_12 aux4_16 aux4_15 aux4_14 aux4_18 aux4_17
              (@Monomial.Proof.takeR aux4_12 aux4_16 1 aux4_16 (@Monomial.Proof.right aux4_16))))
              (@Monomial.Proof.add aux4_12 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux4_8 aux4_9
              (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
              (↑premise1 : ℝ)) * (↑C : ℝ) : ℝ)) aux4_8 aux4_19 (@Monomial.Proof.merge aux4_12 (((↑C : ℝ) : ℝ)) aux4_15
              (((↑C : ℝ) * 1 : ℝ)) aux4_19 aux4_17 aux4_20 (@Monomial.Proof.takeL aux4_12 1 (((↑C : ℝ) * 1 : ℝ))
              (((↑C : ℝ) * 1 : ℝ)) (@Monomial.Proof.left (((↑C : ℝ) * 1 : ℝ)))))
              (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux4_12 (((↑C : ℝ) * 1 : ℝ)) aux4_15 aux4_19 aux4_20 aux4_17
              (@Monomial.Proof.takeR aux4_12 (((↑C : ℝ) * 1 : ℝ)) 1 (((↑C : ℝ) * 1 : ℝ))
              (@Monomial.Proof.right (((↑C : ℝ) * 1 : ℝ)))))) aux4_21) (@Rules.nat_add C 5)),
              (show (aux4_9 : ℝ) = (5 * aux4_12) from @Monomial.Proof.dist aux4_12 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux4_9
              (5 * aux4_12) aux4_21 (@Monomial.Proof.scale aux4_12 5 1 aux4_12 (@Monomial.Proof.join aux4_15 aux4_12 aux4_15
              (@Monomial.Proof.merge aux4_12 1 aux4_15 1 aux4_15 aux4_17 (@Monomial.Proof.rfl' 1)
              (@Monomial.Proof.right aux4_15)) aux4_17)) (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0
              (@Rules.Scale.nat 5))), (show ((18446744073709551616 * 1) : ℝ) < aux4_12
              from @RealTerm.notLe aux4_12 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux4_12 (18446744073709551616 * 1)) aux4_22 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux4_12 1 (@chainWS ((0 : ℝ)) aux4_28 aux4_12
              (@RealTerm.weaken ((0 : ℝ)) aux4_28 (show (((0 : ℝ)) : ℝ) < aux4_28 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux4_28 from
              (@Asym.costSpecs aux4_28 1048576 1 (@Asym.envelopeLeft aux4_28 aux4_23 aux4_27 (@RealTerm.reflex aux4_28))).1)]))
              (@Asym.wideHead false aux4_28 1 aux4_12 aux4_31))) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux4_22 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux4_0.2)]),
              (show ((9609216 * 1) : ℝ) < aux4_22 from @chainSW (9609216 * 1) aux4_28 aux4_22
              (show ((9609216 * 1) : ℝ) < aux4_28 from by linarith only [(show ((1173 * 1) : ℝ) < (128 * aux4_25)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux4_32) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_0.1),
              (show (aux4_32 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false)]),
              (show ((20493 * 1) : ℝ) < (3200 * aux4_33) from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux4_34)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux4_0.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux4_34) from
              (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)]), (show (aux4_33 : ℝ) = (4 * aux4_34)
              from @Rules.Scale.Kpower false 625 4 5 rfl)]), (show (aux4_25 : ℝ) = ((4 * aux4_32) + aux4_33)
              from @Rules.Scale.Kproduct false 10000 4 2 625 rfl rfl)]), (show ((1048576 * aux4_25) : ℝ) ≤ aux4_28 from
              (@Asym.costSpecs aux4_28 1048576 aux4_25 (@Asym.envelopeRight aux4_28 aux4_24 aux4_26
              (@Asym.envelopeRight aux4_28 aux4_23 aux4_27 (@RealTerm.reflex aux4_28)))).1)]) (@RealTerm.weaken aux4_28 aux4_22
              (@Asym.wideHead false aux4_28 0 aux4_22 (@Asym.wideTail false aux4_28 0 aux4_12 aux4_31)))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0])), Classical.byContradiction
              (fun premise3 => let aux3_0 : ℝ := (1 * ((↑premise1 : ℝ) ^ 100)⁻¹ : ℝ);
      let aux3_1 : ℝ := @Rules.L true aux3_0;
      let aux3_2 : ℝ := ((↑premise1 : ℝ) ^ C * (1 / ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60)) : ℝ);
      let aux3_3 : ℝ := @Rules.L true aux3_2;
      let aux3_4 := @Asym.realNLe aux3_2 ((1 / (↑premise1 : ℝ) ^ 100 : ℝ)) premise3;
      let aux3_5 : ℝ := (((↑premise1 : ℝ) ^ 100)⁻¹ : ℝ);
      let aux3_6 : ℝ := ((↑premise1 : ℝ) ^ 100 : ℝ);
      let aux3_7 := @Rules.inv_rules true aux3_6;
      let aux3_8 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux3_9 : ℝ := @Asym.costOf 1048576 1;
      let aux3_10 : ℝ := @Asym.costOf 1048576 2;
      let aux3_11 : ℝ := @Asym.envelope aux3_9 aux3_10;
      let aux3_12 := @Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 2)) 3 (((↑premise4 : ℝ) : ℝ))) (@Asym.natTop true aux3_11 3 ℕ atTop (fun premise4 => premise4)
          (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.2.2.2;
      let aux3_13 := @chainWS ((0 : ℝ)) aux3_11 aux3_8 (@RealTerm.weaken ((0 : ℝ)) aux3_11
          (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1 (@Asym.envelopeLeft aux3_11 aux3_9 aux3_10
          (@RealTerm.reflex aux3_11))).1)])) (@Asym.wideHead true aux3_11 3 aux3_8 aux3_12);
      let aux3_14 := ((@Rules.npowLit true aux3_8 100 rfl).2).1 aux3_13;
      let aux3_15 := @Rules.Scale.linear aux3_0 aux3_5 false 1 0 (@Rules.Scale.left 1 aux3_5 false 1 1 @Rules.Scale.one);
      let aux3_16 : ℝ := @Rules.L true aux3_8;
      let aux3_17 : ℝ := @Rules.L true aux3_16;
      let aux3_18 : ℝ := @Rules.L true aux3_17;
      let aux3_19 := @Asym.wideTail true aux3_11 2 aux3_8 aux3_12;
      let aux3_20 := @Asym.wideTail true aux3_11 1 aux3_16 aux3_19;
      let aux3_21 : ℝ := @Rules.L true aux3_5;
      let aux3_22 : ℝ := @Rules.L true aux3_6;
      let aux3_23 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L true (↑premise1 : ℝ) : ℝ);
      let aux3_24 : ℝ := ((↑premise1 : ℝ) ^ C : ℝ);
      let aux3_25 : ℝ := @Rules.L true aux3_24;
      let aux3_26 := (@Rules.pow_rules true aux3_8 C).2;
      let aux3_27 : ℝ := (1 * ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60)⁻¹ : ℝ);
      let aux3_28 : ℝ := @Rules.L true aux3_27;
      let aux3_29 : ℝ := (((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60)⁻¹ : ℝ);
      let aux3_30 : ℝ := @Rules.L true aux3_29;
      let aux3_31 : ℝ := ((↑premise1 : ℝ) ^ 100 * ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_32 : ℝ := @Rules.L true aux3_31;
      let aux3_33 : ℝ := ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C : ℝ);
      let aux3_34 : ℝ := @Rules.L true aux3_33;
      let aux3_35 : ℝ := (((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60 : ℝ);
      let aux3_36 : ℝ := @Rules.L true aux3_35;
      let aux3_37 := (@Rules.npowLit true aux3_33 60 rfl).2;
      let aux3_38 := @Rules.mul_rules true aux3_8 aux3_24;
      let aux3_39 := aux3_38.1 aux3_13 (aux3_26.1 aux3_13);
      let aux3_40 := @Rules.mul_rules true aux3_6 aux3_35;
      show False from by linarith only [(show (aux3_1 : ℝ) < aux3_3 from @liftLt true aux3_0 aux3_2 aux3_4
          (@chainSW ((0 : ℝ)) aux3_5 aux3_0 (aux3_7.2.1 aux3_14) (@RealTerm.eqGe aux3_0 aux3_5 aux3_15))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux3_11 : ℝ) < aux3_18
          from @Asym.wideHead true aux3_11 0 aux3_18 (@Asym.wideTail true aux3_11 0 aux3_17 aux3_20)),
          (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)),
          (show (aux3_1 : ℝ) = aux3_21 from @Rules.compareEq true aux3_0 aux3_5 aux3_15),
          (show (aux3_21 : ℝ) = (-aux3_22) from aux3_7.1), (show (aux3_25 : ℝ) = aux3_23 from aux3_26.2.1),
          (show (aux3_28 : ℝ) = aux3_30 from @Rules.compareEq true aux3_27 aux3_29 (@Rules.Scale.linear aux3_27 aux3_29 false 1 0
          (@Rules.Scale.left 1 aux3_29 false 1 1 @Rules.Scale.one))), (show (aux3_30 : ℝ) = (-aux3_32) from
          (@Rules.inv_rules true aux3_31).1), (show (aux3_36 : ℝ) = (60 * aux3_34) from aux3_37.2.1),
          (show ((1048576 * 2) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 2 (@Asym.envelopeRight aux3_11 aux3_9 aux3_10
          (@RealTerm.reflex aux3_11))).1), (show ((65536 * aux3_17) : ℝ) < (aux3_16 + (1048576 * 1))
          from ((@Rules.log_rules true aux3_16).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_16 (@chainWS ((0 : ℝ)) aux3_11 aux3_16
          (@RealTerm.weaken ((0 : ℝ)) aux3_11 (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_11 from
          (@Asym.costSpecs aux3_11 1048576 1 (@Asym.envelopeLeft aux3_11 aux3_9 aux3_10 (@RealTerm.reflex aux3_11))).1)]))
          (@Asym.wideHead true aux3_11 2 aux3_16 aux3_19)))), (show ((65536 * aux3_18) : ℝ) < (aux3_17 + (1048576 * 1))
          from ((@Rules.log_rules true aux3_17).2).1 (@RealTerm.weaken ((0 : ℝ)) aux3_17 (@chainWS ((0 : ℝ)) aux3_11 aux3_17
          (@RealTerm.weaken ((0 : ℝ)) aux3_11 (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux3_11 from
          (@Asym.costSpecs aux3_11 1048576 1 (@Asym.envelopeLeft aux3_11 aux3_9 aux3_10 (@RealTerm.reflex aux3_11))).1)]))
          (@Asym.wideHead true aux3_11 1 aux3_17 aux3_20)))), (show (((0 : ℝ)) : ℝ) ≤ aux3_23
          from (((((@Rules.mul_rules true (((↑C : ℝ) : ℝ)) aux3_16).2).2).2).2).1 ((@Rules.nat_rules C).1)
          (@RealTerm.weaken ((0 : ℝ)) aux3_16 (@chainWS ((0 : ℝ)) aux3_11 aux3_16 (@RealTerm.weaken ((0 : ℝ)) aux3_11
          (show (((0 : ℝ)) : ℝ) < aux3_11 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux3_11 from (@Asym.costSpecs aux3_11 1048576 1 (@Asym.envelopeLeft aux3_11 aux3_9 aux3_10
          (@RealTerm.reflex aux3_11))).1)])) (@Asym.wideHead true aux3_11 2 aux3_16 aux3_19)))),
          (show (aux3_34 : ℝ) = (aux3_16 + aux3_25) from aux3_38.2.2.2.2.2.2.2.2.2.2.1 aux3_39),
          (show (aux3_3 : ℝ) = (aux3_25 + aux3_28) from (((((((((((@Rules.mul_rules true aux3_24 ((1 / ((↑premise1 : ℝ) ^ 100 *
          ((↑premise1 : ℝ) * (↑premise1 : ℝ) ^ C) ^ 60) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@chainWS ((0 : ℝ)) aux3_0 aux3_2
          (@chainWW ((0 : ℝ)) aux3_5 aux3_0 (aux3_7.2.2.2.1 ((@Rules.powEvenRules aux3_8 100 (@Rules.powEven 50)).1))
          (@RealTerm.eqGe aux3_0 aux3_5 aux3_15)) aux3_4)), (show (aux3_32 : ℝ) = (aux3_22 + aux3_36)
          from aux3_40.2.2.2.2.2.2.2.2.2.2.1 (aux3_40.1 aux3_14 (aux3_37.1 aux3_39)))])⟩⟩⟩⟩⟩⟩⟩⟩))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/- ## Production of localized seeds -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField Primes

variable {K : Type} [Field K] [NumberField K] {n C : ℕ}

namespace SeedBank

/- Do the re-splits and keep the right sectors. -/
theorem exists_split {S : State} {q m : ℕ}
    {o : Sig n S.E (𝓞 K)} {bank : SeedBank K n S.E}
    (h : bank.Raw q m C S.view o)
    (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ m) (hl : 1 ≤ Real.log m)
    {B : ℝ} (sp : Fan.Splitting K B) (hB : 1 ≤ B)
    (hz : ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B) (hw : Real.log m ^ C ≤ B)
    (hc : Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5)) :
    ∃ (T : State) (f : Hom S T), Born f (n * ((m : ℝ) ^ C * (1 / B))) ∧
      ∃ b : SeedBank K n T.E, b.Valid q m (C + 5) T.view (fun i ↦ o i ∘ f) := by
  have hl0 : 0 ≤ Real.log m ^ C := pow_nonneg (by linarith) _
  -- Choose fan walls independent of lane.
  choose U wall split using
    fun i : bank.X ↦ sp.split (bank.Ix i).fan (by simpa using hB)
  obtain ⟨T, f, hf, z, hsplit⟩ := Can.pi fun k : bank.X × Fin n ↦
    split k.1 S _ _ hl0 hw (h.width_x k.1 k.2) (h.holds_x k.1 k.2)
  specialize hsplit T (.id T)
  refine ⟨T, f, hf.mono ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [mul_comm _ (n : ℝ), mul_assoc]
    have hb : 0 < B := by linarith
    gcongr
    exact_mod_cast h.card_X
  have hr : (bank.pull f).Raw q m (C + 5) T.view (fun i ↦ o i ∘ f) :=
    (h.mono hm hl (Nat.le_add_right ..)).pull f.map
  apply resplit hr hq (by exact_mod_cast hm) U _ (fun i j b e ↦ z e (i, j) b)
  · intro i j
    funext e
    rw [Finset.sum_apply]
    exact (hsplit (i, j)).1 e
  · exact fun i j ↦ (hsplit (i, j)).2.1
  · exact fun i j b e ↦ ((hsplit (i, j)).2.2 e b).mono hc
  · intro i b p hp
    apply le_trans _ (wall i b p hp)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hz) (norm_nonneg _)
    change ((m : ℝ) * bank.M) ^ 60 ≤ _
    have : 0 ≤ bank.M := by linarith [h.M_lower]
    gcongr
    exact h.M_upper

end SeedBank

variable {Q : DigitPrime K} {sa : ScaleParams}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/- Produce localized seeds from raw seeds. -/
theorem CanRawSeed.toCanSeed [FiniteRead]
    (h : CanRawSeed Q sa H J) (split : Fan.SplittingThm) :
    CanSeed Q sa H J := by
  obtain ⟨C, h⟩ := h
  obtain ⟨threshold, hsp⟩ := split K
  refine ⟨C + 5, ?_⟩
  filter_upwards [h, Scale.tendsto_m.eventually (SeedBank.eventually_settings C threshold)]
    with s hs hsettings
  obtain ⟨hm, hl, B, hB, hB', hz, hw, hc, herr⟩ := hsettings
  intro d hd F hF
  filter_upwards [hs d hd F hF] with n hn
  obtain ⟨E, _, _, V, o, ho⟩ := hn
  let S : State := ⟨E, V⟩
  obtain ⟨bank, hb⟩ := ho.bank
  have hq : 1 ≤ (Q.q : ℝ) := by exact_mod_cast Q.prime_q.one_lt.le
  obtain ⟨T, f, hf, bank', hb'⟩ := SeedBank.exists_split (S := S) hb hq hm hl
    (hsp B hB') hB hz hw hc
  have he : n * ((s.m : ℝ) ^ C * (1 / B)) + n * (C / d.R) ≤ n * (↑(C + 5 : ℕ) / d.R) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ 1 / d.R + C / d.R := by
        gcongr
        exact herr.trans (one_div_le_one_div_of_le d.R_pos d.R_upper)
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ d.R_pos.le
        push_cast
        linarith only
  refine ⟨T.E, inferInstance, inferInstance, T.view, (fun i ↦ o i ∘ f), ?_⟩
  refine ⟨?_, ho.standalone.pull hf he, ?_, bank', hb'⟩
  · obtain ⟨b, hb⟩ := hf.nominal
    linarith only [he, ho.birth, (hb.interval H).2, (hb.interval J).1]
  · intro i e
    exact (ho.height i (f e)).mono (pow_le_pow_right₀ d.one_le_log_R (Nat.le_add_right ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

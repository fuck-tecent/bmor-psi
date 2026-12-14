import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ComparisonFrameExistence

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean (part 1) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Growth estimates use the explicit arithmetic comparison lemmas. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/- An exponent for the resulting digit. -/
def D (C : ℕ) : ℕ := 100 * (C + 1)

/- Choice of slack parameter and numerical hypotheses. -/
structure Size (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) where
  B : ℕ
  q_large : 1000000 ≤ Q.q
  q_le : Q.q ≤ B
  B_small : B ^ 500 ≤ s.b
  m_le : (s.m : ℝ) ≤ exp B
  poly_le : (s.m : ℝ) ^ C ≤ exp B
  width_le : (log s.m) ^ C ≤ B
  C_le : Q.C ≤ B
  c_lower : 1 / (B : ℝ) ≤ Q.c
  margin (d : Digit s) : Q.C + (log d.R) ^ C + log 2 ≤ (log d.R) ^ (D C)

def slack (C m : ℕ) : ℕ := ⌈(log m) ^ (C + 5)⌉₊

set_option maxRecDepth 10000 in
lemma slack_ok (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
      B₀ ≤ slack C m ∧
      Q.q ≤ slack C m ∧
      (slack C m) ^ 500 ≤ b ∧
      (m : ℝ) ≤ exp (slack C m) ∧
      (m : ℝ) ^ C ≤ exp (slack C m) ∧
      (log m) ^ C ≤ slack C m ∧
      Q.C ≤ slack C m ∧
      1 / (slack C m : ℝ) ≤ Q.c := by
  exact (let aux0_0 := @Internal.Event.empty ℕ Filter.atTop;
      let aux0_1 : ℝ := @Asym.costOf 1048576 1;
      let aux0_2 : ℝ := @Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ));
      let aux0_3 := @Asym.idTendsto ℕ Filter.atTop;
      let aux0_4 : ℝ := @Asym.envelope aux0_1 aux0_2;
      let aux0_5 := @Internal.Event.mk ℕ Filter.atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))) 3 (((↑premise1 : ℝ) : ℝ)))
          (@Asym.natTop false aux0_4 3 ℕ Filter.atTop (fun premise1 => premise1) aux0_3);
      let aux0_6 := @Internal.Event.merge ℕ Filter.atTop aux0_0 aux0_0;
      let aux0_7 := @Internal.Event.merge ℕ Filter.atTop aux0_6 aux0_6;
      @Internal.enter ℕ Filter.atTop (fun premise1 => ∀ (m : ℕ), m = premise1 ^ sa.J → B₀ ≤ ⌈log (↑m : ℝ) ^ (C + 5)⌉₊ ∧ Q.q ≤ ⌈log
          (↑m : ℝ) ^ (C + 5)⌉₊ ∧ ⌈log (↑m : ℝ) ^ (C + 5)⌉₊ ^ 500 ≤ premise1 ∧ (↑m : ℝ) ≤ rexp (↑⌈log (↑m : ℝ) ^ (C + 5)⌉₊ : ℝ) ∧
          (↑m : ℝ) ^ C ≤ rexp (↑⌈log (↑m : ℝ) ^ (C + 5)⌉₊ : ℝ) ∧ log (↑m : ℝ) ^ C ≤ (↑⌈log (↑m : ℝ) ^ (C + 5)⌉₊ : ℝ) ∧ Q.C ≤
          (↑⌈log (↑m : ℝ) ^ (C + 5)⌉₊ : ℝ) ∧ 1 / (↑⌈log (↑m : ℝ) ^ (C + 5)⌉₊ : ℝ) ≤ Q.c)
          (@Internal.Event.merge ℕ Filter.atTop aux0_0 (@Internal.Event.merge ℕ Filter.atTop
          (@Internal.Event.merge ℕ Filter.atTop (@Internal.Event.merge ℕ Filter.atTop (@Internal.Event.merge ℕ Filter.atTop
          (@Internal.Event.mk ℕ Filter.atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 (((↑B₀ : ℝ) : ℝ))))) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false (@Asym.envelope aux0_1
          (@Asym.envelope aux0_2 (@Asym.costOf 1048576 (((↑B₀ : ℝ) : ℝ))))) 3 ℕ Filter.atTop (fun premise1 => premise1) aux0_3))
          (@Internal.Event.mk ℕ Filter.atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 (((↑Q.q : ℝ) : ℝ))))) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false (@Asym.envelope aux0_1
          (@Asym.envelope aux0_2 (@Asym.costOf 1048576 (((↑Q.q : ℝ) : ℝ))))) 3 ℕ Filter.atTop (fun premise1 => premise1) aux0_3)))
          (@Internal.Event.merge ℕ Filter.atTop (@Internal.Event.mk ℕ Filter.atTop (fun premise1 => @Asym.Wide false
          (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ))))
          (@Asym.envelope (@Asym.costOf 1048576 (((↑sa.J : ℝ) : ℝ))) (@Asym.costOf 1048576 (((Nat.cast (C + 5) : ℝ) : ℝ))))) 3
          (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false (@Asym.envelope aux0_4 (@Asym.envelope
          (@Asym.costOf 1048576 (((↑sa.J : ℝ) : ℝ))) (@Asym.costOf 1048576 (((Nat.cast (C + 5) : ℝ) : ℝ))))) 3 ℕ Filter.atTop
          (fun premise1 => premise1) aux0_3)) aux0_5)) (@Internal.Event.merge ℕ Filter.atTop
          (@Internal.Event.merge ℕ Filter.atTop (@Internal.Event.mk ℕ Filter.atTop (fun premise1 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 (@Rules.L false (((↑C : ℝ) : ℝ)))))) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false
          (@Asym.envelope aux0_1 (@Asym.envelope aux0_2 (@Asym.costOf 1048576
          (@Rules.L false (((↑C : ℝ) : ℝ)))))) 3 ℕ Filter.atTop (fun premise1 => premise1) aux0_3)) aux0_5)
          (@Internal.Event.merge ℕ Filter.atTop (@Internal.Event.mk ℕ Filter.atTop (fun premise1 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 Q.C))) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false (@Asym.envelope aux0_1
          (@Asym.envelope aux0_2 (@Asym.costOf 1048576 Q.C))) 3 ℕ Filter.atTop (fun premise1 => premise1) aux0_3))
          (@Internal.Event.mk ℕ Filter.atTop (fun premise1 => @Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1)
          (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ))) (@Asym.costOf 1048576
          (@Rules.L false Q.c)))) 3 (((↑premise1 : ℝ) : ℝ))) (@Asym.natTop false (@Asym.envelope aux0_1 (@Asym.envelope aux0_2
          (@Asym.costOf 1048576 (@Rules.L false Q.c)))) 3 ℕ Filter.atTop (fun premise1 => premise1) aux0_3)))))
          (@Internal.Event.merge ℕ Filter.atTop aux0_7 aux0_7))) (fun premise1 => fun premise2 => fun premise3 => fun premise4 =>
          ⟨Classical.byContradiction (fun premise5 => let aux5_0 : ℝ := @Asym.costOf 1048576 1;
      let aux5_1 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_2 : ℝ := @Asym.costOf 1048576 aux5_1;
      let aux5_3 : ℝ := @Asym.costOf 1048576 (((↑B₀ : ℝ) : ℝ));
      let aux5_4 : ℝ := @Asym.envelope aux5_2 aux5_3;
      let aux5_5 : ℝ := @Asym.envelope aux5_0 aux5_4;
      let aux5_6 := @Asym.envelopeRight aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5);
      let aux5_7 := @Rules.log_two_false.1;
      let aux5_8 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_9 : ℝ := @Rules.L false aux5_8;
      let aux5_10 : ℝ := @Rules.L false aux5_9;
      let aux5_11 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_12 : ℝ := @Rules.L false aux5_11;
      let aux5_13 : ℝ := @Rules.L false aux5_12;
      let aux5_14 := @Rules.compareEq false aux5_11 aux5_8 (@Asym.natEq premise3 (premise1 ^ sa.J) premise4);
      let aux5_15 := @Rules.compareEq false aux5_12 aux5_9 aux5_14;
      let aux5_16 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_17 : ℕ := ⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊;
      let aux5_18 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_19 : ℝ := @Rules.L false aux5_18;
      let aux5_20 : ℝ := @Rules.L false aux5_19;
      let aux5_21 : ℝ := @Rules.L false aux5_20;
      let aux5_22 := @Asym.wideTail false aux5_5 2 aux5_18 (@Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 (((↑B₀ : ℝ) : ℝ))))) 3 (((↑premise6 : ℝ) : ℝ)))
          (@Asym.natTop false aux5_5 3 ℕ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.1.1.1);
      let aux5_23 := @Asym.wideTail false aux5_5 1 aux5_19 aux5_22;
      let aux5_24 := @Rules.Scale.nat 100000;
      let aux5_25 := @Rules.Scale.linear aux5_1 1 false 100000 0 aux5_24;
      let aux5_26 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_27 : ℝ := @Rules.L false aux5_26;
      let aux5_28 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_29 : ℝ := @Rules.L false aux5_28;
      let aux5_30 := @Rules.compareEq false aux5_8 aux5_28 (@Rules.nat_pow premise1 sa.J);
      let aux5_31 := (((@Rules.pow_rules false aux5_18 sa.J).2).2).1;
      let aux5_32 := @Rules.compareEq false aux5_9 aux5_26 (@eqComp aux5_9 aux5_29 aux5_26 (@eqFlip aux5_29 aux5_9
          (@eqFlip aux5_9 aux5_29 aux5_30)) aux5_31);
      let aux5_33 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_34 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_35 : ℝ := @Rules.L false aux5_34;
      let aux5_36 := (@Rules.pow_rules false ((log (↑premise3 : ℝ) : ℝ)) (C + 5)).2;
      let aux5_37 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (↑C : ℝ) : ℝ);
      let aux5_38 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux5_39 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_40 : ℝ := ((Nat.cast (C + 5) : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise3 : ℝ)) * 1) : ℝ);
      let aux5_41 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * 1 : ℝ);
      let aux5_42 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux5_43 := @Monomial.Proof.single aux5_13;
      let aux5_44 := @Monomial.Proof.single aux5_39;
      let aux5_45 := @Monomial.Proof.right aux5_41;
      let aux5_46 := @Monomial.Proof.rfl' aux5_38;
      let aux5_47 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_48 : ℝ := @Rules.L false aux5_1;
      let aux5_49 := @Rules.Scale.liftUnit false aux5_1 false 100000 1 aux5_24;
      let aux5_50 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_51 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_52 := @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl;
      let aux5_53 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_54 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux5_55 := @Rules.Scale.K2 false;
      let aux5_56 := @Rules.Scale.Kpower false 3125 5 5 rfl;
      let aux5_57 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      let aux5_58 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_59 := show (((0 : ℝ)) : ℝ) < aux5_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_1 : ℝ) = (100000 * 1) from aux5_25)];
      let aux5_60 := @liftLe false aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_58 aux5_59;
      let aux5_61 : ℝ := @Rules.L false aux5_16;
      let aux5_62 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_19;
      let aux5_63 := aux5_62.1 (@chainSW ((0 : ℝ)) aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_59 aux5_58) (@chainWS ((0 : ℝ)) aux5_5 aux5_19
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 2 aux5_19 aux5_22));
      let aux5_64 := aux5_62.2.2.2.2.2.2.2.2.2.2.1 aux5_63;
      let aux5_65 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7)];
      show False from by linarith only [(show ((1048576 * (((↑B₀ : ℝ) : ℝ))) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 (((↑B₀ : ℝ) : ℝ)) (@Asym.envelopeRight aux5_5 aux5_2 aux5_3 aux5_6)).1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7),
          (show (aux5_13 : ℝ) = aux5_10 from aux5_15), (show ((aux5_16 + 1) : ℝ) ≤ (((↑B₀ : ℝ) : ℝ)) from
          (@Asym.natNLe B₀ aux5_17 premise5).2), (show (aux5_5 : ℝ) < aux5_21 from @Asym.wideHead false aux5_5 0 aux5_21
          (@Asym.wideTail false aux5_5 0 aux5_20 aux5_23)), (show (aux5_1 : ℝ) = (100000 * 1) from aux5_25),
          (show (aux5_10 : ℝ) = aux5_27 from aux5_32), (show (aux5_35 : ℝ) = aux5_33 from aux5_36.2.1),
          (show (aux5_33 : ℝ) = (aux5_37 + aux5_38) from @Monomial.Proof.dist aux5_13 aux5_39 ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 5 : ℝ) : ℝ))) aux5_33 (aux5_37 + aux5_38) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux5_33 aux5_40
          (@Monomial.Proof.merge aux5_13 aux5_39 aux5_41 aux5_42 aux5_40 aux5_43 aux5_44
          (@Monomial.Proof.takeR aux5_39 aux5_41 1 aux5_41 aux5_45)) (@Monomial.Proof.merge aux5_39 aux5_13 aux5_42 aux5_41 aux5_40
          aux5_44 aux5_43 (@Monomial.Proof.takeL aux5_39 1 aux5_41 aux5_41 (@Monomial.Proof.left aux5_41))))
          (@Monomial.Proof.add aux5_13 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux5_37 aux5_38
          (@Monomial.Proof.rfl' aux5_37) aux5_46) (@Rules.nat_add C 5)), (show (aux5_38 : ℝ) = (5 * aux5_13)
          from @Monomial.Proof.dist aux5_13 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux5_38 (5 * aux5_13) aux5_46
          (@Monomial.Proof.scale aux5_13 5 1 aux5_13 (@Monomial.Proof.join aux5_41 aux5_13 aux5_41
          (@Monomial.Proof.merge aux5_13 1 aux5_41 1 aux5_41 aux5_43 (@Monomial.Proof.rfl' 1) aux5_45) aux5_43))
          (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5))),
          (show (aux5_48 : ℝ) = aux5_47 from aux5_49), (show (aux5_47 : ℝ) = ((5 * aux5_50) + aux5_51) from aux5_52),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_53) from aux5_54),
          (show (aux5_50 : ℝ) = (@Rules.L false 2) from aux5_55), (show (aux5_51 : ℝ) = (5 * aux5_53) from aux5_56),
          (show ((1048576 * aux5_1) : ℝ) ≤ aux5_5 from (@Asym.costSpecs aux5_5 1048576 aux5_1
          (@Asym.envelopeLeft aux5_5 aux5_2 aux5_3 aux5_6)).1), (show (aux5_48 : ℝ) ≤ aux5_57 from aux5_60),
          (show ((65536 * aux5_61) : ℝ) < (aux5_16 + (1048576 * 1)) from ((@Rules.log_rules false aux5_16).2).1
          ((@Rules.nat_rules aux5_17).1)), (show ((65536 * aux5_21) : ℝ) < (aux5_20 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_20).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_20 (@chainWS ((0 : ℝ)) aux5_5 aux5_20
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 1 aux5_20 aux5_23)))), (show (aux5_27 : ℝ) = (aux5_57 + aux5_20) from aux5_64),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_37 from (((((@Rules.mul_rules false aux5_13 (((↑C : ℝ) : ℝ))).2).2).2).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_13 (@chainSW ((0 : ℝ)) aux5_10 aux5_13 (@chainSW ((0 : ℝ)) aux5_27 aux5_10
          (show (((0 : ℝ)) : ℝ) < aux5_27 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_57
          from @chainSW ((0 : ℝ)) aux5_48 aux5_57 (@chainSW ((0 : ℝ)) aux5_47 aux5_48
          (show (((0 : ℝ)) : ℝ) < aux5_47 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_50 from @chainSW ((0 : ℝ))
          (@Rules.L false 2) aux5_50 aux5_65 (@RealTerm.eqGe aux5_50 (@Rules.L false 2) aux5_55)),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_51 from @RealTerm.weaken ((0 : ℝ)) aux5_51
          (show (((0 : ℝ)) : ℝ) < aux5_51 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_53 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux5_65), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_53) from aux5_54)]), (show (aux5_51 : ℝ) = (5 * aux5_53) from aux5_56)])),
          (show (aux5_47 : ℝ) = ((5 * aux5_50) + aux5_51) from aux5_52)]) (@RealTerm.eqGe aux5_48 aux5_47 aux5_49)) aux5_60),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_20 from @RealTerm.weaken ((0 : ℝ)) aux5_20 (@chainWS ((0 : ℝ)) aux5_5 aux5_20
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 1 aux5_20 aux5_23))), (show (aux5_27 : ℝ) = (aux5_57 + aux5_20) from aux5_64)])
          (@RealTerm.eqGe aux5_10 aux5_27 aux5_32)) (@RealTerm.eqGe aux5_13 aux5_10 aux5_15))) ((@Rules.nat_rules C).1)),
          (show (aux5_35 : ℝ) ≤ aux5_61 from @liftLe false aux5_34 aux5_16 ((@Rules.nat_ceil aux5_34).1) (aux5_36.1
          (@chainSW ((0 : ℝ)) aux5_9 aux5_12 (@chainSW ((0 : ℝ)) aux5_29 aux5_9 (@chainSW ((0 : ℝ)) aux5_26 aux5_29 aux5_63
          (@RealTerm.eqGe aux5_29 aux5_26 aux5_31)) (@RealTerm.eqGe aux5_9 aux5_29 aux5_30))
          (@RealTerm.eqGe aux5_12 aux5_9 aux5_14))))]), ⟨Classical.byContradiction
          (fun premise5 => let aux5_0 : ℝ := @Asym.costOf 1048576 1;
      let aux5_1 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_2 : ℝ := @Asym.costOf 1048576 aux5_1;
      let aux5_3 : ℝ := @Asym.costOf 1048576 (((↑Q.q : ℝ) : ℝ));
      let aux5_4 : ℝ := @Asym.envelope aux5_2 aux5_3;
      let aux5_5 : ℝ := @Asym.envelope aux5_0 aux5_4;
      let aux5_6 := @Asym.envelopeRight aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5);
      let aux5_7 := @Rules.log_two_false.1;
      let aux5_8 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_9 : ℝ := @Rules.L false aux5_8;
      let aux5_10 : ℝ := @Rules.L false aux5_9;
      let aux5_11 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_12 : ℝ := @Rules.L false aux5_11;
      let aux5_13 : ℝ := @Rules.L false aux5_12;
      let aux5_14 := @Rules.compareEq false aux5_11 aux5_8 (@Asym.natEq premise3 (premise1 ^ sa.J) premise4);
      let aux5_15 := @Rules.compareEq false aux5_12 aux5_9 aux5_14;
      let aux5_16 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_17 : ℕ := ⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊;
      let aux5_18 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_19 : ℝ := @Rules.L false aux5_18;
      let aux5_20 : ℝ := @Rules.L false aux5_19;
      let aux5_21 : ℝ := @Rules.L false aux5_20;
      let aux5_22 := @Asym.wideTail false aux5_5 2 aux5_18 (@Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 (((↑Q.q : ℝ) : ℝ))))) 3 (((↑premise6 : ℝ) : ℝ)))
          (@Asym.natTop false aux5_5 3 ℕ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.1.1.2);
      let aux5_23 := @Asym.wideTail false aux5_5 1 aux5_19 aux5_22;
      let aux5_24 := @Rules.Scale.nat 100000;
      let aux5_25 := @Rules.Scale.linear aux5_1 1 false 100000 0 aux5_24;
      let aux5_26 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_27 : ℝ := @Rules.L false aux5_26;
      let aux5_28 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_29 : ℝ := @Rules.L false aux5_28;
      let aux5_30 := @Rules.compareEq false aux5_8 aux5_28 (@Rules.nat_pow premise1 sa.J);
      let aux5_31 := (((@Rules.pow_rules false aux5_18 sa.J).2).2).1;
      let aux5_32 := @Rules.compareEq false aux5_9 aux5_26 (@eqComp aux5_9 aux5_29 aux5_26 (@eqFlip aux5_29 aux5_9
          (@eqFlip aux5_9 aux5_29 aux5_30)) aux5_31);
      let aux5_33 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_34 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_35 : ℝ := @Rules.L false aux5_34;
      let aux5_36 := (@Rules.pow_rules false ((log (↑premise3 : ℝ) : ℝ)) (C + 5)).2;
      let aux5_37 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (↑C : ℝ) : ℝ);
      let aux5_38 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux5_39 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_40 : ℝ := ((Nat.cast (C + 5) : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise3 : ℝ)) * 1) : ℝ);
      let aux5_41 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * 1 : ℝ);
      let aux5_42 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux5_43 := @Monomial.Proof.single aux5_13;
      let aux5_44 := @Monomial.Proof.single aux5_39;
      let aux5_45 := @Monomial.Proof.right aux5_41;
      let aux5_46 := @Monomial.Proof.rfl' aux5_38;
      let aux5_47 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_48 : ℝ := @Rules.L false aux5_1;
      let aux5_49 := @Rules.Scale.liftUnit false aux5_1 false 100000 1 aux5_24;
      let aux5_50 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_51 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_52 := @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl;
      let aux5_53 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_54 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux5_55 := @Rules.Scale.K2 false;
      let aux5_56 := @Rules.Scale.Kpower false 3125 5 5 rfl;
      let aux5_57 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      let aux5_58 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_59 := show (((0 : ℝ)) : ℝ) < aux5_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_1 : ℝ) = (100000 * 1) from aux5_25)];
      let aux5_60 := @liftLe false aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_58 aux5_59;
      let aux5_61 : ℝ := @Rules.L false aux5_16;
      let aux5_62 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_19;
      let aux5_63 := aux5_62.1 (@chainSW ((0 : ℝ)) aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_59 aux5_58) (@chainWS ((0 : ℝ)) aux5_5 aux5_19
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 2 aux5_19 aux5_22));
      let aux5_64 := aux5_62.2.2.2.2.2.2.2.2.2.2.1 aux5_63;
      let aux5_65 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7)];
      show False from by linarith only [(show ((1048576 * (((↑Q.q : ℝ) : ℝ))) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 (((↑Q.q : ℝ) : ℝ)) (@Asym.envelopeRight aux5_5 aux5_2 aux5_3 aux5_6)).1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7),
          (show (aux5_13 : ℝ) = aux5_10 from aux5_15), (show ((aux5_16 + 1) : ℝ) ≤ (((↑Q.q : ℝ) : ℝ)) from
          (@Asym.natNLe Q.q aux5_17 premise5).2), (show (aux5_5 : ℝ) < aux5_21 from @Asym.wideHead false aux5_5 0 aux5_21
          (@Asym.wideTail false aux5_5 0 aux5_20 aux5_23)), (show (aux5_1 : ℝ) = (100000 * 1) from aux5_25),
          (show (aux5_10 : ℝ) = aux5_27 from aux5_32), (show (aux5_35 : ℝ) = aux5_33 from aux5_36.2.1),
          (show (aux5_33 : ℝ) = (aux5_37 + aux5_38) from @Monomial.Proof.dist aux5_13 aux5_39 ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 5 : ℝ) : ℝ))) aux5_33 (aux5_37 + aux5_38) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux5_33 aux5_40
          (@Monomial.Proof.merge aux5_13 aux5_39 aux5_41 aux5_42 aux5_40 aux5_43 aux5_44
          (@Monomial.Proof.takeR aux5_39 aux5_41 1 aux5_41 aux5_45)) (@Monomial.Proof.merge aux5_39 aux5_13 aux5_42 aux5_41 aux5_40
          aux5_44 aux5_43 (@Monomial.Proof.takeL aux5_39 1 aux5_41 aux5_41 (@Monomial.Proof.left aux5_41))))
          (@Monomial.Proof.add aux5_13 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux5_37 aux5_38
          (@Monomial.Proof.rfl' aux5_37) aux5_46) (@Rules.nat_add C 5)), (show (aux5_38 : ℝ) = (5 * aux5_13)
          from @Monomial.Proof.dist aux5_13 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux5_38 (5 * aux5_13) aux5_46
          (@Monomial.Proof.scale aux5_13 5 1 aux5_13 (@Monomial.Proof.join aux5_41 aux5_13 aux5_41
          (@Monomial.Proof.merge aux5_13 1 aux5_41 1 aux5_41 aux5_43 (@Monomial.Proof.rfl' 1) aux5_45) aux5_43))
          (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5))),
          (show (aux5_48 : ℝ) = aux5_47 from aux5_49), (show (aux5_47 : ℝ) = ((5 * aux5_50) + aux5_51) from aux5_52),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_53) from aux5_54),
          (show (aux5_50 : ℝ) = (@Rules.L false 2) from aux5_55), (show (aux5_51 : ℝ) = (5 * aux5_53) from aux5_56),
          (show ((1048576 * aux5_1) : ℝ) ≤ aux5_5 from (@Asym.costSpecs aux5_5 1048576 aux5_1
          (@Asym.envelopeLeft aux5_5 aux5_2 aux5_3 aux5_6)).1), (show (aux5_48 : ℝ) ≤ aux5_57 from aux5_60),
          (show ((65536 * aux5_61) : ℝ) < (aux5_16 + (1048576 * 1)) from ((@Rules.log_rules false aux5_16).2).1
          ((@Rules.nat_rules aux5_17).1)), (show ((65536 * aux5_21) : ℝ) < (aux5_20 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_20).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_20 (@chainWS ((0 : ℝ)) aux5_5 aux5_20
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 1 aux5_20 aux5_23)))), (show (aux5_27 : ℝ) = (aux5_57 + aux5_20) from aux5_64),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_37 from (((((@Rules.mul_rules false aux5_13 (((↑C : ℝ) : ℝ))).2).2).2).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_13 (@chainSW ((0 : ℝ)) aux5_10 aux5_13 (@chainSW ((0 : ℝ)) aux5_27 aux5_10
          (show (((0 : ℝ)) : ℝ) < aux5_27 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_57
          from @chainSW ((0 : ℝ)) aux5_48 aux5_57 (@chainSW ((0 : ℝ)) aux5_47 aux5_48
          (show (((0 : ℝ)) : ℝ) < aux5_47 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_50 from @chainSW ((0 : ℝ))
          (@Rules.L false 2) aux5_50 aux5_65 (@RealTerm.eqGe aux5_50 (@Rules.L false 2) aux5_55)),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_51 from @RealTerm.weaken ((0 : ℝ)) aux5_51
          (show (((0 : ℝ)) : ℝ) < aux5_51 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_53 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux5_65), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_53) from aux5_54)]), (show (aux5_51 : ℝ) = (5 * aux5_53) from aux5_56)])),
          (show (aux5_47 : ℝ) = ((5 * aux5_50) + aux5_51) from aux5_52)]) (@RealTerm.eqGe aux5_48 aux5_47 aux5_49)) aux5_60),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_20 from @RealTerm.weaken ((0 : ℝ)) aux5_20 (@chainWS ((0 : ℝ)) aux5_5 aux5_20
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 1 aux5_20 aux5_23))), (show (aux5_27 : ℝ) = (aux5_57 + aux5_20) from aux5_64)])
          (@RealTerm.eqGe aux5_10 aux5_27 aux5_32)) (@RealTerm.eqGe aux5_13 aux5_10 aux5_15))) ((@Rules.nat_rules C).1)),
          (show (aux5_35 : ℝ) ≤ aux5_61 from @liftLe false aux5_34 aux5_16 ((@Rules.nat_ceil aux5_34).1) (aux5_36.1
          (@chainSW ((0 : ℝ)) aux5_9 aux5_12 (@chainSW ((0 : ℝ)) aux5_29 aux5_9 (@chainSW ((0 : ℝ)) aux5_26 aux5_29 aux5_63
          (@RealTerm.eqGe aux5_29 aux5_26 aux5_31)) (@RealTerm.eqGe aux5_9 aux5_29 aux5_30))
          (@RealTerm.eqGe aux5_12 aux5_9 aux5_14))))]), ⟨Classical.byContradiction
          (fun premise5 => let aux5_0 : ℝ := @Asym.costOf 1048576 1;
      let aux5_1 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_2 : ℝ := @Asym.costOf 1048576 aux5_1;
      let aux5_3 : ℝ := @Asym.envelope aux5_0 aux5_2;
      let aux5_4 : ℝ := @Asym.costOf 1048576 (((↑sa.J : ℝ) : ℝ));
      let aux5_5 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_6 : ℝ := @Asym.costOf 1048576 aux5_5;
      let aux5_7 : ℝ := @Asym.envelope aux5_4 aux5_6;
      let aux5_8 : ℝ := @Asym.envelope aux5_3 aux5_7;
      let aux5_9 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_10 : ℝ := @Rules.L false aux5_9;
      let aux5_11 : ℝ := @Rules.L false aux5_10;
      let aux5_12 := @Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false (@Asym.envelope (@Asym.envelope
          (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))) (@Asym.envelope
          (@Asym.costOf 1048576 (((↑sa.J : ℝ) : ℝ))) (@Asym.costOf 1048576 (((Nat.cast (C + 5) : ℝ) : ℝ))))) 3
          (((↑premise6 : ℝ) : ℝ))) (@Asym.natTop false aux5_8 3 ℕ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.1.2.1;
      let aux5_13 := @Asym.wideTail false aux5_8 2 aux5_9 aux5_12;
      let aux5_14 := @Asym.wideTail false aux5_8 1 aux5_10 aux5_13;
      let aux5_15 := @Asym.wideHead false aux5_8 1 aux5_11 aux5_14;
      let aux5_16 := @Rules.log_two_false;
      let aux5_17 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_18 : ℝ := @Rules.L false aux5_17;
      let aux5_19 : ℝ := @Rules.L false aux5_18;
      let aux5_20 : ℝ := @Rules.L false aux5_19;
      let aux5_21 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_22 : ℝ := @Rules.L false aux5_21;
      let aux5_23 : ℝ := @Rules.L false aux5_22;
      let aux5_24 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_25 : ℝ := @Rules.L false aux5_24;
      let aux5_26 : ℝ := @Rules.L false aux5_25;
      let aux5_27 := @Rules.compareEq false aux5_18 aux5_25 (@Rules.compareEq false aux5_17 aux5_24
          (@Asym.natEq premise3 (premise1 ^ sa.J) premise4));
      let aux5_28 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_29 : ℝ := @Rules.L false aux5_28;
      let aux5_30 := @Rules.compareEq false aux5_25 aux5_21 (@eqComp aux5_25 aux5_29 aux5_21 (@eqFlip aux5_29 aux5_25
          (@eqFlip aux5_25 aux5_29 (@Rules.compareEq false aux5_24 aux5_28 (@Rules.nat_pow premise1 sa.J))))
          ((((@Rules.pow_rules false aux5_9 sa.J).2).2).1));
      let aux5_31 := @Asym.envelopeRight aux5_8 aux5_3 aux5_7 (@RealTerm.reflex aux5_8);
      let aux5_32 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      let aux5_33 : ℝ := @Rules.L false aux5_5;
      let aux5_34 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_10;
      let aux5_35 := @Rules.Scale.nat 100000;
      let aux5_36 := @Rules.Scale.linear aux5_1 1 false 100000 0 aux5_35;
      let aux5_37 := show (((0 : ℝ)) : ℝ) < aux5_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_1 : ℝ) = (100000 * 1) from aux5_36)];
      let aux5_38 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_39 := @Asym.envelopeLeft aux5_8 aux5_3 aux5_7 (@RealTerm.reflex aux5_8);
      let aux5_40 := @chainWS ((0 : ℝ)) aux5_8 aux5_10 (@RealTerm.weaken ((0 : ℝ)) aux5_8
          (show (((0 : ℝ)) : ℝ) < aux5_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_8 from (@Asym.costSpecs aux5_8 1048576 1
          (@Asym.envelopeLeft aux5_8 aux5_0 aux5_2 aux5_39)).1)])) (@Asym.wideHead false aux5_8 2 aux5_10 aux5_13);
      let aux5_41 := aux5_34.2.2.2.2.2.2.2.2.2.2.1 (aux5_34.1 (@chainSW ((0 : ℝ)) aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_37 aux5_38) aux5_40);
      let aux5_42 : ℝ := (max (log (↑premise3 : ℝ) ^ (C + 5)) 0 : ℝ);
      let aux5_43 : ℝ := @Rules.L false aux5_42;
      let aux5_44 : ℝ := @Rules.L false aux5_43;
      let aux5_45 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_46 : ℝ := @Rules.L false aux5_45;
      let aux5_47 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_48 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_49 := (@Rules.nat_ceil aux5_47).2;
      let aux5_50 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) ^ 500 : ℝ);
      let aux5_51 := ((@Rules.npowLit false aux5_48 500 rfl).2).2;
      let aux5_52 : ℕ := ⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊;
      let aux5_53 := (@Rules.nat_rules aux5_52).1;
      let aux5_54 : ℝ := ((Nat.cast (⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ ^ 500) : ℝ) : ℝ);
      let aux5_55 := (@Asym.natNLe (⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ ^ 500) premise1 premise5).1;
      let aux5_56 := @Rules.nat_pow aux5_52 500;
      let aux5_57 : ℝ := (log (↑premise3 : ℝ) : ℝ);
      let aux5_58 : ℝ := @Rules.L false aux5_1;
      let aux5_59 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_60 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_61 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_16.1)];
      let aux5_62 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_63 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_64 := @chainWS ((0 : ℝ)) aux5_8 aux5_11 (@RealTerm.weaken ((0 : ℝ)) aux5_8
          (show (((0 : ℝ)) : ℝ) < aux5_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_8 from (@Asym.costSpecs aux5_8 1048576 1
          (@Asym.envelopeLeft aux5_8 aux5_0 aux5_2 aux5_39)).1)])) aux5_15;
      let aux5_65 := show (((0 : ℝ)) : ℝ) < aux5_22 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_32
          from @chainSW ((0 : ℝ)) aux5_58 aux5_32 (@chainSW ((0 : ℝ)) aux5_59 aux5_58
          (show (((0 : ℝ)) : ℝ) < aux5_59 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_60 from @chainSW ((0 : ℝ))
          (@Rules.L false 2) aux5_60 aux5_61 (@RealTerm.eqGe aux5_60 (@Rules.L false 2) (@Rules.Scale.K2 false))),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_62 from @RealTerm.weaken ((0 : ℝ)) aux5_62
          (show (((0 : ℝ)) : ℝ) < aux5_62 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_63 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux5_61), (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_63) from
          (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)]), (show (aux5_62 : ℝ) = (5 * aux5_63)
          from @Rules.Scale.Kpower false 3125 5 5 rfl)])), (show (aux5_59 : ℝ) = ((5 * aux5_60) + aux5_62)
          from @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl)]) (@RealTerm.eqGe aux5_58 aux5_59
          (@Rules.Scale.liftUnit false aux5_1 false 100000 1 aux5_35))) (@liftLe false aux5_1
          (((↑sa.J : ℝ) : ℝ)) aux5_38 aux5_37)), (show (((0 : ℝ)) : ℝ) ≤ aux5_11 from @RealTerm.weaken ((0 : ℝ)) aux5_11 aux5_64),
          (show (aux5_22 : ℝ) = (aux5_32 + aux5_11) from aux5_41)];
      let aux5_66 := @Rules.mul_rules false aux5_5 (@Rules.L false aux5_57);
      let aux5_67 : ℝ := @Rules.L false aux5_11;
      let aux5_68 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_16.2)];
      let aux5_69 := @chainWS (104857600000 * 1) aux5_8 aux5_67 (show ((104857600000 * 1) : ℝ) ≤ aux5_8 from by linarith only [
          (show ((100000 * 1) : ℝ) ≤ aux5_1 from @RealTerm.eqGe aux5_1 (100000 * 1) aux5_36),
          (show ((1048576 * aux5_1) : ℝ) ≤ aux5_8 from (@Asym.costSpecs aux5_8 1048576 aux5_1
          (@Asym.envelopeRight aux5_8 aux5_0 aux5_2 aux5_39)).1)]) (@Asym.wideHead false aux5_8 0 aux5_67
          (@Asym.wideTail false aux5_8 0 aux5_11 aux5_14));
      let aux5_70 : ℝ := @Rules.L false aux5_48;
      let aux5_71 : ℝ := @Rules.L false aux5_70;
      let aux5_72 : ℝ := @Rules.L false aux5_50;
      let aux5_73 : ℝ := @Rules.L false aux5_54;
      let aux5_74 := @liftLt false aux5_9 aux5_54 aux5_55 (@chainWS ((0 : ℝ)) aux5_8 aux5_9
          (@RealTerm.weaken ((0 : ℝ)) aux5_8 (show (((0 : ℝ)) : ℝ) < aux5_8 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_8 from
          (@Asym.costSpecs aux5_8 1048576 1 (@Asym.envelopeLeft aux5_8 aux5_0 aux5_2 aux5_39)).1)]))
          (@Asym.wideHead false aux5_8 3 aux5_9 aux5_12));
      let aux5_75 := @chainWS ((0 : ℝ)) aux5_10 aux5_73 (@RealTerm.weaken ((0 : ℝ)) aux5_10 aux5_40) aux5_74;
      let aux5_76 := @Rules.compareEq false aux5_54 aux5_50 aux5_56;
      let aux5_77 := @chainSW ((0 : ℝ)) aux5_73 aux5_72 aux5_75 (@RealTerm.eqLe aux5_73 aux5_72 aux5_76);
      let aux5_78 : ℝ := @Rules.L false aux5_72;
      let aux5_79 : ℝ := @Rules.L false aux5_73;
      let aux5_80 := @liftLt false aux5_10 aux5_73 aux5_74 aux5_40;
      let aux5_81 := @Rules.compareLt false false false 0 1 aux5_48 aux5_42 (@RealTerm.notLe aux5_48 ((0 : ℝ)) (@revEq
          (@RealTerm.le aux5_48 ((0 : ℝ))) aux5_50 ((0 : ℝ)) (aux5_51.2 aux5_53) (@chainSW ((0 : ℝ)) aux5_54 aux5_50
          (@chainWS ((0 : ℝ)) aux5_9 aux5_54 ((@Rules.nat_rules premise1).1) aux5_55)
          (@RealTerm.eqLe aux5_54 aux5_50 aux5_56)))) (show (aux5_48 : ℝ) < (2 * aux5_42) from by linarith only [
          (show (aux5_48 : ℝ) < (aux5_42 + 1) from aux5_49.1), (show (1 : ℝ) ≤ aux5_42 from by linarith only [
          (show ((7378697628357903428616067 * 1) : ℝ) < (125 * aux5_42) from by linarith only [
          (show ((7378697628357903428616192 * 1) : ℝ) < (125 * aux5_48) from by linarith only [
          (show ((112589990667082268672 * 1) : ℝ) < (125 * aux5_70) from by linarith only [
          (show ((450359962668329074688 * 1) : ℝ) < aux5_72 from by linarith only [
          (show ((6871947672551424 * 1) : ℝ) < aux5_78 from @chainSW (6871947672551424 * 1) aux5_79 aux5_78
          (@chainSW (6871947672551424 * 1) aux5_11 aux5_79 (show ((6871947672551424 * 1) : ℝ) < aux5_11 from by linarith only [
          (show ((104857600000 * 1) : ℝ) < aux5_67 from aux5_69), (show ((65536 * aux5_67) : ℝ) < (aux5_11 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_11).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_11 aux5_64))])
          (@RealTerm.weaken aux5_11 aux5_79 aux5_80)) (@RealTerm.eqLe aux5_79 aux5_78
          (@Rules.compareEq false aux5_73 aux5_72 aux5_76))), (show ((65536 * aux5_78) : ℝ) < (aux5_72 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_72).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_72 aux5_77))]),
          (show (aux5_72 : ℝ) = (500 * aux5_70) from aux5_51.1)]), (show ((65536 * aux5_70) : ℝ) < (aux5_48 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_48).2).1 aux5_53)]), (show (aux5_48 : ℝ) < (aux5_42 + 1) from aux5_49.1)]),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]);
      show False from by
          have normalize0 := (show (aux5_71 : ℝ) < (aux5_44 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 1 aux5_70 aux5_43
              (show (((0 : ℝ)) : ℝ) < aux5_70 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_72 from aux5_77),
              (show (aux5_72 : ℝ) = (500 * aux5_70) from aux5_51.1)]) (show (aux5_70 : ℝ) < (2 * aux5_43) from by
              have normalize0 := (show (aux5_70 : ℝ) < (aux5_43 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux5_81)
              simp only [Nat.cast_zero, Nat.cast_one] at normalize0
              linarith only [normalize0, (show ((@Rules.L false 2) : ℝ) ≤ aux5_43 from by linarith only [
                  (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_68),
                  (show ((4835703278458516694629 * 1) : ℝ) < (2 * aux5_43) from by
                  have normalize0 := (show (aux5_70 : ℝ) < (aux5_43 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux5_81)
                  simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                  linarith only [(show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_68),
                      (show ((12089258196146291736576 * 1) : ℝ) < (5 * aux5_70) from by linarith only [
                      (show ((1208925819614629173657600 * 1) : ℝ) < aux5_72
                      from @chainSW (1208925819614629173657600 * 1) aux5_73 aux5_72
                      (@chainSW (1208925819614629173657600 * 1) aux5_10 aux5_73
                      (show ((1208925819614629173657600 * 1) : ℝ) < aux5_10 from by linarith only [
                      (show ((18446744073709551616 * 1) : ℝ) < aux5_11 from @RealTerm.notLe aux5_11 (18446744073709551616 * 1)
                      (@revLe (@RealTerm.le aux5_11 (18446744073709551616 * 1)) aux5_67 ((@Rules.L false 1) + (64 *
                      (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux5_11 1 aux5_64)
                      (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux5_67 from by linarith only [
                      (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                      (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_68),
                      (show ((104857600000 * 1) : ℝ) < aux5_67 from aux5_69), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                      (show ((65536 * aux5_11) : ℝ) < (aux5_10 + (1048576 * 1)) from ((@Rules.log_rules false aux5_10).2).1
                      (@RealTerm.weaken ((0 : ℝ)) aux5_10 aux5_40))]) (@RealTerm.weaken aux5_10 aux5_73 aux5_74))
                      (@RealTerm.eqLe aux5_73 aux5_72 aux5_76)), (show (aux5_72 : ℝ) = (500 * aux5_70)
                      from aux5_51.1)]), normalize0]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux5_8 : ℝ) < aux5_11 from aux5_15), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux5_16.2),
              (show (aux5_20 : ℝ) = aux5_23 from @Rules.compareEq false aux5_19 aux5_22 (@eqComp aux5_19 aux5_26 aux5_22
              (@eqFlip aux5_26 aux5_19 (@eqFlip aux5_19 aux5_26 aux5_27)) aux5_30)),
              (show ((1048576 * (((↑sa.J : ℝ) : ℝ))) : ℝ) ≤ aux5_8 from (@Asym.costSpecs aux5_8 1048576 (((↑sa.J : ℝ) : ℝ))
              (@Asym.envelopeLeft aux5_8 aux5_4 aux5_6 aux5_31)).1), (show ((1048576 * aux5_5) : ℝ) ≤ aux5_8 from
              (@Asym.costSpecs aux5_8 1048576 aux5_5 (@Asym.envelopeRight aux5_8 aux5_4 aux5_6 aux5_31)).1),
              (show ((65536 * aux5_32) : ℝ) < ((((↑sa.J : ℝ) : ℝ)) + (1048576 * 1))
              from ((@Rules.log_rules false (((↑sa.J : ℝ) : ℝ))).2).1 ((@Rules.nat_rules sa.J).1)),
              (show ((65536 * aux5_33) : ℝ) < (aux5_5 + (1048576 * 1)) from ((@Rules.log_rules false aux5_5).2).1
              ((@Rules.nat_rules (C + 5)).1)), (show (aux5_22 : ℝ) = (aux5_32 + aux5_11) from aux5_41),
              (show (aux5_44 : ℝ) = aux5_46 from @Rules.compareEq false aux5_43 aux5_45 (@eqComp aux5_43
              (@Rules.L false aux5_47) aux5_45 (@Rules.compareEq false aux5_42 aux5_47 ((((@Rules.max_rules aux5_47 0).2).2).2
              (@RealTerm.weaken ((0 : ℝ)) aux5_47 (@RealTerm.notLe aux5_47 ((0 : ℝ)) (@revEq
              (@RealTerm.le aux5_47 ((0 : ℝ))) aux5_48 ((0 : ℝ)) aux5_49.2 (@RealTerm.notLe aux5_48 ((0 : ℝ)) (@revEq
              (@RealTerm.le aux5_48 ((0 : ℝ))) aux5_50 ((0 : ℝ)) (aux5_51.2 aux5_53) (@chainSW ((0 : ℝ)) aux5_54 aux5_50
              (@chainWS ((0 : ℝ)) aux5_9 aux5_54 ((@Rules.nat_rules premise1).1) aux5_55)
              (@RealTerm.eqLe aux5_54 aux5_50 aux5_56))))))))) ((((@Rules.pow_rules false aux5_57 (C + 5)).2).2).1))),
              (show ((65536 * aux5_23) : ℝ) < (aux5_22 + (1048576 * 1)) from ((@Rules.log_rules false aux5_22).2).1
              (@RealTerm.weaken ((0 : ℝ)) aux5_22 aux5_65)), (show (aux5_46 : ℝ) = (aux5_33 + aux5_20)
              from aux5_66.2.2.2.2.2.2.2.2.2.2.1 (aux5_66.1 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ (((↑C : ℝ) : ℝ)) from (@Rules.nat_rules C).1),
              (show (((0 : ℝ)) : ℝ) < (((Nat.cast 5 : ℝ) : ℝ)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((((Nat.cast 5 : ℝ) : ℝ)) : ℝ) = (5 * 1)
              from @Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5))]),
              (show (aux5_5 : ℝ) = ((((↑C : ℝ) : ℝ)) + (((Nat.cast 5 : ℝ) : ℝ))) from @Rules.nat_add C 5)])
              (@chainSW ((0 : ℝ)) aux5_26 aux5_19 (@chainSW ((0 : ℝ)) aux5_22 aux5_26 aux5_65
              (@RealTerm.eqGe aux5_26 aux5_22 aux5_30)) (@RealTerm.eqGe aux5_19 aux5_26 aux5_27)))),
              (show ((18446744073709551616 * 1) : ℝ) < aux5_11 from @RealTerm.notLe aux5_11 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux5_11 (18446744073709551616 * 1)) aux5_67 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux5_11 1 aux5_64) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux5_67 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_68),
              (show ((104857600000 * 1) : ℝ) < aux5_67 from aux5_69), (show (((0 : ℝ)) : ℝ) < 1
              from @Rules.one_rule)]))), normalize0, (show (aux5_11 : ℝ) ≤ (aux5_71 + (9 *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 9 aux5_10 aux5_70 aux5_40
              (show (aux5_10 : ℝ) ≤ (512 * aux5_70) from by linarith only [(show (aux5_10 : ℝ) < aux5_73 from aux5_74),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux5_73 : ℝ) = aux5_72 from aux5_76),
              (show (aux5_72 : ℝ) = (500 * aux5_70) from aux5_51.1), (show ((65536 * aux5_79) : ℝ) < (aux5_73 + (1048576 * 1))
              from ((@Rules.log_rules false aux5_73).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_73 aux5_75)),
              (show (aux5_11 : ℝ) < aux5_79 from aux5_80), (show ((18446744073709551616 * 1) : ℝ) < aux5_11
              from @RealTerm.notLe aux5_11 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux5_11 (18446744073709551616 * 1)) aux5_67 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux5_11 1 aux5_64) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux5_67 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux5_68),
              (show ((104857600000 * 1) : ℝ) < aux5_67 from aux5_69), (show (((0 : ℝ)) : ℝ) < 1
              from @Rules.one_rule)])))]))]), ⟨Classical.byContradiction (fun premise5
              => let aux5_0 : ℝ := (rexp (↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_1 : ℝ := @Rules.L false aux5_0;
      let aux5_2 : ℝ := @Rules.L false aux5_1;
      let aux5_3 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_4 : ℝ := @Rules.L false aux5_3;
      let aux5_5 : ℝ := @Rules.L false aux5_4;
      let aux5_6 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_7 := @Rules.exp_false aux5_6;
      let aux5_8 := @liftLt false aux5_0 aux5_3 (@Asym.realNLe aux5_3 aux5_0 premise5) aux5_7.1;
      let aux5_9 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_10 := (@Rules.pow_rules false ((log (↑premise3 : ℝ) : ℝ)) (C + 5)).2;
      let aux5_11 := aux5_10.1 (@chainWS ((0 : ℝ)) aux5_1 aux5_4 (@chainWW ((0 : ℝ)) aux5_6 aux5_1 ((@Rules.nat_rules (⌈log
          (↑premise3 : ℝ) ^ (C + 5)⌉₊)).1) (@RealTerm.eqGe aux5_1 aux5_6 aux5_7.2)) aux5_8);
      let aux5_12 := (@Rules.nat_ceil aux5_9).1;
      let aux5_13 := @Rules.log_two_false.1;
      let aux5_14 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_15 : ℝ := @Rules.L false aux5_14;
      let aux5_16 : ℝ := @Rules.L false aux5_15;
      let aux5_17 := @Rules.compareEq false aux5_4 aux5_15 (@Rules.compareEq false aux5_3 aux5_14
          (@Asym.natEq premise3 (premise1 ^ sa.J) premise4));
      let aux5_18 : ℝ := @Asym.costOf 1048576 1;
      let aux5_19 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_20 : ℝ := @Asym.costOf 1048576 aux5_19;
      let aux5_21 : ℝ := @Asym.envelope aux5_18 aux5_20;
      let aux5_22 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_23 : ℝ := @Rules.L false aux5_22;
      let aux5_24 : ℝ := @Rules.L false aux5_23;
      let aux5_25 : ℝ := @Rules.L false aux5_24;
      let aux5_26 := @Asym.wideTail false aux5_21 2 aux5_22 (@Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))) 3
          (((↑premise6 : ℝ) : ℝ))) (@Asym.natTop false aux5_21 3 ℕ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.1.2.2);
      let aux5_27 := @Asym.wideTail false aux5_21 1 aux5_23 aux5_26;
      let aux5_28 := @Rules.Scale.nat 100000;
      let aux5_29 := @Rules.Scale.linear aux5_19 1 false 100000 0 aux5_28;
      let aux5_30 : ℝ := @Rules.L false aux5_6;
      let aux5_31 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_32 : ℝ := @Rules.L false aux5_31;
      let aux5_33 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_34 : ℝ := @Rules.L false aux5_33;
      let aux5_35 := @Rules.compareEq false aux5_15 aux5_31 (@eqComp aux5_15 aux5_34 aux5_31 (@eqFlip aux5_34 aux5_15
          (@eqFlip aux5_15 aux5_34 (@Rules.compareEq false aux5_14 aux5_33 (@Rules.nat_pow premise1 sa.J))))
          ((((@Rules.pow_rules false aux5_22 sa.J).2).2).1));
      let aux5_36 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_37 : ℝ := @Rules.L false aux5_9;
      let aux5_38 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (↑C : ℝ) : ℝ);
      let aux5_39 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux5_40 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_41 : ℝ := ((Nat.cast (C + 5) : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise3 : ℝ)) * 1) : ℝ);
      let aux5_42 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * 1 : ℝ);
      let aux5_43 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux5_44 := @Monomial.Proof.single aux5_5;
      let aux5_45 := @Monomial.Proof.single aux5_40;
      let aux5_46 := @Monomial.Proof.right aux5_42;
      let aux5_47 := @Monomial.Proof.rfl' aux5_39;
      let aux5_48 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_49 : ℝ := @Rules.L false aux5_19;
      let aux5_50 := @Rules.Scale.liftUnit false aux5_19 false 100000 1 aux5_28;
      let aux5_51 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_52 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_53 := @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl;
      let aux5_54 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_55 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux5_56 := @Rules.Scale.K2 false;
      let aux5_57 := @Rules.Scale.Kpower false 3125 5 5 rfl;
      let aux5_58 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      let aux5_59 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_60 := show (((0 : ℝ)) : ℝ) < aux5_19 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_19 : ℝ) = (100000 * 1) from aux5_29)];
      let aux5_61 := @liftLe false aux5_19 (((↑sa.J : ℝ) : ℝ)) aux5_59 aux5_60;
      let aux5_62 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_23;
      let aux5_63 := aux5_62.2.2.2.2.2.2.2.2.2.2.1 (aux5_62.1 (@chainSW ((0 : ℝ)) aux5_19 (((↑sa.J : ℝ) : ℝ)) aux5_60 aux5_59)
          (@chainWS ((0 : ℝ)) aux5_21 aux5_23 (@RealTerm.weaken ((0 : ℝ)) aux5_21
          (show (((0 : ℝ)) : ℝ) < aux5_21 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_21 from (@Asym.costSpecs aux5_21 1048576 1 (@Asym.envelopeLeft aux5_21 aux5_18 aux5_20
          (@RealTerm.reflex aux5_21))).1)])) (@Asym.wideHead false aux5_21 2 aux5_23 aux5_26)));
      let aux5_64 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_13)];
      show False from by linarith only [(show (aux5_2 : ℝ) < aux5_5 from @liftLt false aux5_1 aux5_4 aux5_8
          (@chainSW ((0 : ℝ)) aux5_6 aux5_1 (@chainSW ((0 : ℝ)) aux5_9 aux5_6 aux5_11 aux5_12)
          (@RealTerm.eqGe aux5_1 aux5_6 aux5_7.2))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_13), (show (aux5_5 : ℝ) = aux5_16 from aux5_17),
          (show (aux5_21 : ℝ) < aux5_25 from @Asym.wideHead false aux5_21 0 aux5_25
          (@Asym.wideTail false aux5_21 0 aux5_24 aux5_27)), (show (aux5_19 : ℝ) = (100000 * 1) from aux5_29),
          (show (aux5_2 : ℝ) = aux5_30 from @Rules.compareEq false aux5_1 aux5_6 aux5_7.2),
          (show (aux5_16 : ℝ) = aux5_32 from aux5_35), (show (aux5_37 : ℝ) = aux5_36 from aux5_10.2.1),
          (show (aux5_36 : ℝ) = (aux5_38 + aux5_39) from @Monomial.Proof.dist aux5_5 aux5_40 ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 5 : ℝ) : ℝ))) aux5_36 (aux5_38 + aux5_39) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux5_36 aux5_41
          (@Monomial.Proof.merge aux5_5 aux5_40 aux5_42 aux5_43 aux5_41 aux5_44 aux5_45
          (@Monomial.Proof.takeR aux5_40 aux5_42 1 aux5_42 aux5_46)) (@Monomial.Proof.merge aux5_40 aux5_5 aux5_43 aux5_42 aux5_41
          aux5_45 aux5_44 (@Monomial.Proof.takeL aux5_40 1 aux5_42 aux5_42 (@Monomial.Proof.left aux5_42))))
          (@Monomial.Proof.add aux5_5 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux5_38 aux5_39
          (@Monomial.Proof.rfl' aux5_38) aux5_47) (@Rules.nat_add C 5)), (show (aux5_39 : ℝ) = (5 * aux5_5)
          from @Monomial.Proof.dist aux5_5 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux5_39 (5 * aux5_5) aux5_47
          (@Monomial.Proof.scale aux5_5 5 1 aux5_5 (@Monomial.Proof.join aux5_42 aux5_5 aux5_42
          (@Monomial.Proof.merge aux5_5 1 aux5_42 1 aux5_42 aux5_44 (@Monomial.Proof.rfl' 1) aux5_46) aux5_44))
          (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5))),
          (show (aux5_49 : ℝ) = aux5_48 from aux5_50), (show (aux5_48 : ℝ) = ((5 * aux5_51) + aux5_52) from aux5_53),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_54) from aux5_55),
          (show (aux5_51 : ℝ) = (@Rules.L false 2) from aux5_56), (show (aux5_52 : ℝ) = (5 * aux5_54) from aux5_57),
          (show ((1048576 * aux5_19) : ℝ) ≤ aux5_21 from (@Asym.costSpecs aux5_21 1048576 aux5_19
          (@Asym.envelopeRight aux5_21 aux5_18 aux5_20 (@RealTerm.reflex aux5_21))).1),
          (show (aux5_49 : ℝ) ≤ aux5_58 from aux5_61), (show ((65536 * aux5_25) : ℝ) < (aux5_24 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_24).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_24 (@chainWS ((0 : ℝ)) aux5_21 aux5_24
          (@RealTerm.weaken ((0 : ℝ)) aux5_21 (show (((0 : ℝ)) : ℝ) < aux5_21 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_21 from
          (@Asym.costSpecs aux5_21 1048576 1 (@Asym.envelopeLeft aux5_21 aux5_18 aux5_20 (@RealTerm.reflex aux5_21))).1)]))
          (@Asym.wideHead false aux5_21 1 aux5_24 aux5_27)))), (show (aux5_32 : ℝ) = (aux5_58 + aux5_24) from aux5_63),
          (show (aux5_37 : ℝ) ≤ aux5_30 from @liftLe false aux5_9 aux5_6 aux5_12 aux5_11),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_38 from (((((@Rules.mul_rules false aux5_5 (((↑C : ℝ) : ℝ))).2).2).2).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (@chainSW ((0 : ℝ)) aux5_16 aux5_5 (@chainSW ((0 : ℝ)) aux5_32 aux5_16
          (show (((0 : ℝ)) : ℝ) < aux5_32 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_58
          from @chainSW ((0 : ℝ)) aux5_49 aux5_58 (@chainSW ((0 : ℝ)) aux5_48 aux5_49
          (show (((0 : ℝ)) : ℝ) < aux5_48 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_51 from @chainSW ((0 : ℝ))
          (@Rules.L false 2) aux5_51 aux5_64 (@RealTerm.eqGe aux5_51 (@Rules.L false 2) aux5_56)),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_52 from @RealTerm.weaken ((0 : ℝ)) aux5_52
          (show (((0 : ℝ)) : ℝ) < aux5_52 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_54 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux5_64), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_54) from aux5_55)]), (show (aux5_52 : ℝ) = (5 * aux5_54) from aux5_57)])),
          (show (aux5_48 : ℝ) = ((5 * aux5_51) + aux5_52) from aux5_53)]) (@RealTerm.eqGe aux5_49 aux5_48 aux5_50)) aux5_61),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_24 from @RealTerm.weaken ((0 : ℝ)) aux5_24 (@chainWS ((0 : ℝ)) aux5_21 aux5_24
          (@RealTerm.weaken ((0 : ℝ)) aux5_21 (show (((0 : ℝ)) : ℝ) < aux5_21 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_21 from
          (@Asym.costSpecs aux5_21 1048576 1 (@Asym.envelopeLeft aux5_21 aux5_18 aux5_20 (@RealTerm.reflex aux5_21))).1)]))
          (@Asym.wideHead false aux5_21 1 aux5_24 aux5_27))), (show (aux5_32 : ℝ) = (aux5_58 + aux5_24) from aux5_63)])
          (@RealTerm.eqGe aux5_16 aux5_32 aux5_35)) (@RealTerm.eqGe aux5_5 aux5_16 aux5_17)))
          ((@Rules.nat_rules C).1))]), ⟨Classical.byContradiction (fun premise5
          => let aux5_0 : ℝ := @Rules.L false (((↑C : ℝ) : ℝ));
      let aux5_1 : ℝ := @Asym.costOf 1048576 1;
      let aux5_2 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_3 : ℝ := @Asym.costOf 1048576 aux5_2;
      let aux5_4 : ℝ := @Asym.costOf 1048576 aux5_0;
      let aux5_5 : ℝ := @Asym.envelope aux5_3 aux5_4;
      let aux5_6 : ℝ := @Asym.envelope aux5_1 aux5_5;
      let aux5_7 := @Asym.envelopeRight aux5_6 aux5_1 aux5_5 (@RealTerm.reflex aux5_6);
      let aux5_8 := @Rules.log_two_false.1;
      let aux5_9 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_10 : ℝ := @Rules.L false aux5_9;
      let aux5_11 : ℝ := @Rules.L false aux5_10;
      let aux5_12 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_13 : ℝ := @Rules.L false aux5_12;
      let aux5_14 : ℝ := @Rules.L false aux5_13;
      let aux5_15 := @Rules.compareEq false aux5_13 aux5_10 (@Rules.compareEq false aux5_12 aux5_9
          (@Asym.natEq premise3 (premise1 ^ sa.J) premise4));
      let aux5_16 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_17 : ℝ := @Rules.L false aux5_16;
      let aux5_18 : ℝ := @Rules.L false aux5_17;
      let aux5_19 : ℝ := @Rules.L false aux5_18;
      let aux5_20 := @Asym.wideTail false aux5_6 2 aux5_16 (@Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 (@Rules.L false (((↑C : ℝ) : ℝ)))))) 3 (((↑premise6 : ℝ) : ℝ)))
          (@Asym.natTop false aux5_6 3 ℕ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.2.1.1);
      let aux5_21 := @Asym.wideTail false aux5_6 1 aux5_17 aux5_20;
      let aux5_22 := @Rules.Scale.nat 100000;
      let aux5_23 := @Rules.Scale.linear aux5_2 1 false 100000 0 aux5_22;
      let aux5_24 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_25 : ℝ := @Rules.L false aux5_24;
      let aux5_26 : ℝ := (rexp (↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_27 : ℝ := @Rules.L false aux5_26;
      let aux5_28 : ℝ := @Rules.L false aux5_27;
      let aux5_29 := @Rules.exp_false aux5_24;
      let aux5_30 : ℝ := ((↑premise3 : ℝ) ^ C : ℝ);
      let aux5_31 : ℝ := @Rules.L false aux5_30;
      let aux5_32 : ℝ := @Rules.L false aux5_31;
      let aux5_33 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ) : ℝ);
      let aux5_34 : ℝ := @Rules.L false aux5_33;
      let aux5_35 := (((@Rules.pow_rules false aux5_12 C).2).2).1;
      let aux5_36 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_37 : ℝ := @Rules.L false aux5_36;
      let aux5_38 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_39 : ℝ := @Rules.L false aux5_38;
      let aux5_40 := @Rules.compareEq false aux5_10 aux5_36 (@eqComp aux5_10 aux5_39 aux5_36 (@eqFlip aux5_39 aux5_10
          (@eqFlip aux5_10 aux5_39 (@Rules.compareEq false aux5_9 aux5_38 (@Rules.nat_pow premise1 sa.J))))
          ((((@Rules.pow_rules false aux5_16 sa.J).2).2).1));
      let aux5_41 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_42 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_43 : ℝ := @Rules.L false aux5_42;
      let aux5_44 := (@Rules.pow_rules false ((log (↑premise3 : ℝ) : ℝ)) (C + 5)).2;
      let aux5_45 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (↑C : ℝ) : ℝ);
      let aux5_46 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux5_47 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_48 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          ((Nat.cast (C + 5) : ℝ) * 1) : ℝ);
      let aux5_49 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * 1 : ℝ);
      let aux5_50 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux5_51 := @Monomial.Proof.single aux5_14;
      let aux5_52 := @Monomial.Proof.single aux5_47;
      let aux5_53 := @Monomial.Proof.rfl' aux5_46;
      let aux5_54 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_55 : ℝ := @Rules.L false aux5_2;
      let aux5_56 := @Rules.Scale.liftUnit false aux5_2 false 100000 1 aux5_22;
      let aux5_57 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_58 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_59 := @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl;
      let aux5_60 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_61 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux5_62 := @Rules.Scale.K2 false;
      let aux5_63 := @Rules.Scale.Kpower false 3125 5 5 rfl;
      let aux5_64 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      let aux5_65 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_66 := show (((0 : ℝ)) : ℝ) < aux5_2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_2 : ℝ) = (100000 * 1) from aux5_23)];
      let aux5_67 := @liftLe false aux5_2 (((↑sa.J : ℝ) : ℝ)) aux5_65 aux5_66;
      let aux5_68 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_17;
      let aux5_69 := aux5_68.2.2.2.2.2.2.2.2.2.2.1 (aux5_68.1 (@chainSW ((0 : ℝ)) aux5_2 (((↑sa.J : ℝ) : ℝ)) aux5_66 aux5_65)
          (@chainWS ((0 : ℝ)) aux5_6 aux5_17 (@RealTerm.weaken ((0 : ℝ)) aux5_6
          (show (((0 : ℝ)) : ℝ) < aux5_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_6 from (@Asym.costSpecs aux5_6 1048576 1 (@Asym.envelopeLeft aux5_6 aux5_1 aux5_5
          (@RealTerm.reflex aux5_6))).1)])) (@Asym.wideHead false aux5_6 2 aux5_17 aux5_20)));
      let aux5_70 := (((((@Rules.mul_rules false (((↑C : ℝ) : ℝ)) aux5_13).2).2).2).2).2;
      let aux5_71 := @liftLt false aux5_26 aux5_30 (@Asym.realNLe aux5_30 aux5_26 premise5) aux5_29.1;
      let aux5_72 := @chainSW ((0 : ℝ)) aux5_31 aux5_33 (@chainWS ((0 : ℝ)) aux5_27 aux5_31
          (@chainWW ((0 : ℝ)) aux5_24 aux5_27 ((@Rules.nat_rules (⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊)).1)
          (@RealTerm.eqGe aux5_27 aux5_24 aux5_29.2)) aux5_71) (@RealTerm.eqLe aux5_31 aux5_33 aux5_35);
      let aux5_73 := (@Rules.nat_ceil aux5_42).1;
      let aux5_74 := aux5_44.1 (@RealTerm.notLe aux5_13 ((0 : ℝ)) (@revLe (@RealTerm.le aux5_13 ((0 : ℝ))) aux5_33 ((0 : ℝ))
          (aux5_70.1 ((@Rules.nat_rules C).1)) aux5_72));
      let aux5_75 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_8)];
      show False from by linarith only [(show ((1048576 * aux5_0) : ℝ) ≤ aux5_6 from (@Asym.costSpecs aux5_6 1048576 aux5_0
          (@Asym.envelopeRight aux5_6 aux5_3 aux5_4 aux5_7)).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_8), (show (aux5_14 : ℝ) = aux5_11 from aux5_15),
          (show (aux5_6 : ℝ) < aux5_19 from @Asym.wideHead false aux5_6 0 aux5_19
          (@Asym.wideTail false aux5_6 0 aux5_18 aux5_21)), (show (aux5_2 : ℝ) = (100000 * 1) from aux5_23),
          (show (aux5_28 : ℝ) = aux5_25 from @Rules.compareEq false aux5_27 aux5_24 aux5_29.2),
          (show (aux5_32 : ℝ) = aux5_34 from @Rules.compareEq false aux5_31 aux5_33 aux5_35),
          (show (aux5_11 : ℝ) = aux5_37 from aux5_40), (show (aux5_43 : ℝ) = aux5_41 from aux5_44.2.1),
          (show (aux5_41 : ℝ) = (aux5_45 + aux5_46) from @Monomial.Proof.dist aux5_14 aux5_47 ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 5 : ℝ) : ℝ))) aux5_41 (aux5_45 + aux5_46) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux5_41 aux5_48
          (@Monomial.Proof.merge aux5_14 aux5_47 aux5_49 aux5_50 aux5_48 aux5_51 aux5_52
          (@Monomial.Proof.takeL aux5_14 1 aux5_50 aux5_50 (@Monomial.Proof.left aux5_50)))
          (@Monomial.Proof.merge aux5_47 aux5_14 aux5_50 aux5_49 aux5_48 aux5_52 aux5_51
          (@Monomial.Proof.takeR aux5_14 aux5_50 1 aux5_50 (@Monomial.Proof.right aux5_50))))
          (@Monomial.Proof.add aux5_14 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux5_45 aux5_46
          (@Monomial.Proof.rfl' aux5_45) aux5_53) (@Rules.nat_add C 5)), (show (aux5_46 : ℝ) = (5 * aux5_14)
          from @Monomial.Proof.dist aux5_14 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux5_46 (5 * aux5_14) aux5_53
          (@Monomial.Proof.scale aux5_14 5 1 aux5_14 (@Monomial.Proof.join aux5_49 aux5_14 aux5_49
          (@Monomial.Proof.merge aux5_14 1 aux5_49 1 aux5_49 aux5_51 (@Monomial.Proof.rfl' 1)
          (@Monomial.Proof.right aux5_49)) aux5_51)) (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0
          (@Rules.Scale.nat 5))), (show (aux5_55 : ℝ) = aux5_54 from aux5_56),
          (show (aux5_54 : ℝ) = ((5 * aux5_57) + aux5_58) from aux5_59), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_60) from aux5_61), (show (aux5_57 : ℝ) = (@Rules.L false 2) from aux5_62),
          (show (aux5_58 : ℝ) = (5 * aux5_60) from aux5_63), (show ((1048576 * aux5_2) : ℝ) ≤ aux5_6 from
          (@Asym.costSpecs aux5_6 1048576 aux5_2 (@Asym.envelopeLeft aux5_6 aux5_3 aux5_4 aux5_7)).1),
          (show (aux5_55 : ℝ) ≤ aux5_64 from aux5_67), (show ((65536 * aux5_19) : ℝ) < (aux5_18 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_18).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_18 (@chainWS ((0 : ℝ)) aux5_6 aux5_18
          (@RealTerm.weaken ((0 : ℝ)) aux5_6 (show (((0 : ℝ)) : ℝ) < aux5_6 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_6 from
          (@Asym.costSpecs aux5_6 1048576 1 (@Asym.envelopeLeft aux5_6 aux5_1 aux5_5 (@RealTerm.reflex aux5_6))).1)]))
          (@Asym.wideHead false aux5_6 1 aux5_18 aux5_21)))), (show (aux5_37 : ℝ) = (aux5_64 + aux5_18) from aux5_69),
          (show (aux5_34 : ℝ) = (aux5_0 + aux5_14) from aux5_70.2.2.2.2.2.1 aux5_72),
          (show (aux5_43 : ℝ) ≤ aux5_25 from @liftLe false aux5_42 aux5_24 aux5_73 aux5_74),
          (show (((0 : ℝ)) : ℝ) < aux5_45 from (@Rules.mul_rules false aux5_14 (((↑C : ℝ) : ℝ))).1
          (@chainSW ((0 : ℝ)) aux5_11 aux5_14 (@chainSW ((0 : ℝ)) aux5_37 aux5_11
          (show (((0 : ℝ)) : ℝ) < aux5_37 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_64
          from @chainSW ((0 : ℝ)) aux5_55 aux5_64 (@chainSW ((0 : ℝ)) aux5_54 aux5_55
          (show (((0 : ℝ)) : ℝ) < aux5_54 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_57 from @chainSW ((0 : ℝ))
          (@Rules.L false 2) aux5_57 aux5_75 (@RealTerm.eqGe aux5_57 (@Rules.L false 2) aux5_62)),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_58 from @RealTerm.weaken ((0 : ℝ)) aux5_58
          (show (((0 : ℝ)) : ℝ) < aux5_58 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_60 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux5_75), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_60) from aux5_61)]), (show (aux5_58 : ℝ) = (5 * aux5_60) from aux5_63)])),
          (show (aux5_54 : ℝ) = ((5 * aux5_57) + aux5_58) from aux5_59)]) (@RealTerm.eqGe aux5_55 aux5_54 aux5_56)) aux5_67),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_18 from @RealTerm.weaken ((0 : ℝ)) aux5_18 (@chainWS ((0 : ℝ)) aux5_6 aux5_18
          (@RealTerm.weaken ((0 : ℝ)) aux5_6 (show (((0 : ℝ)) : ℝ) < aux5_6 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_6 from
          (@Asym.costSpecs aux5_6 1048576 1 (@Asym.envelopeLeft aux5_6 aux5_1 aux5_5 (@RealTerm.reflex aux5_6))).1)]))
          (@Asym.wideHead false aux5_6 1 aux5_18 aux5_21))), (show (aux5_37 : ℝ) = (aux5_64 + aux5_18) from aux5_69)])
          (@RealTerm.eqGe aux5_11 aux5_37 aux5_40)) (@RealTerm.eqGe aux5_14 aux5_11 aux5_15))
          (@RealTerm.notLe (((↑C : ℝ) : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le (((↑C : ℝ) : ℝ)) ((0 : ℝ))) aux5_33 ((0 : ℝ))
          (@skipGuard (@RealTerm.le (((↑C : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux5_13)
          (@RealTerm.le aux5_33 ((0 : ℝ))) aux5_70.2.1 (@RealTerm.weaken ((0 : ℝ)) aux5_13 (@RealTerm.notLe aux5_13 ((0 : ℝ))
          (@revLe (@RealTerm.le aux5_13 ((0 : ℝ))) aux5_33 ((0 : ℝ)) (aux5_70.1 ((@Rules.nat_rules C).1)) aux5_72)))) aux5_72))),
          (show (aux5_28 : ℝ) < aux5_32 from @liftLt false aux5_27 aux5_31 aux5_71 (@chainSW ((0 : ℝ)) aux5_24 aux5_27
          (@chainSW ((0 : ℝ)) aux5_42 aux5_24 aux5_74 aux5_73) (@RealTerm.eqGe aux5_27 aux5_24 aux5_29.2)))]),
          ⟨Classical.byContradiction (fun premise5 => let aux5_0 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_1 : ℝ := @Rules.L false aux5_0;
      let aux5_2 : ℝ := (log (↑premise3 : ℝ) ^ C : ℝ);
      let aux5_3 : ℝ := @Rules.L false aux5_2;
      let aux5_4 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_5 : ℝ := (log (↑premise3 : ℝ) : ℝ);
      let aux5_6 := (@Rules.pow_rules false aux5_5 (C + 5)).2;
      let aux5_7 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_8 : ℝ := @Rules.L false aux5_7;
      let aux5_9 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_10 : ℝ := @Rules.L false aux5_9;
      let aux5_11 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_12 : ℝ := @Rules.L false aux5_11;
      let aux5_13 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_14 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_15 : ℝ := @Rules.L false aux5_14;
      let aux5_16 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_15;
      let aux5_17 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_18 := @Rules.Scale.nat 100000;
      let aux5_19 := @Rules.Scale.linear aux5_17 1 false 100000 0 aux5_18;
      let aux5_20 := show (((0 : ℝ)) : ℝ) < aux5_17 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_17 : ℝ) = (100000 * 1) from aux5_19)];
      let aux5_21 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_22 : ℝ := @Asym.costOf 1048576 1;
      let aux5_23 : ℝ := @Asym.costOf 1048576 aux5_17;
      let aux5_24 : ℝ := @Asym.envelope aux5_22 aux5_23;
      let aux5_25 := @Asym.wideTail false aux5_24 2 aux5_14 (@Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))) 3
          (((↑premise6 : ℝ) : ℝ))) (@Asym.natTop false aux5_24 3 ℕ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.2.1.2);
      let aux5_26 := aux5_16.1 (@chainSW ((0 : ℝ)) aux5_17 (((↑sa.J : ℝ) : ℝ)) aux5_20 aux5_21)
          (@chainWS ((0 : ℝ)) aux5_24 aux5_15 (@RealTerm.weaken ((0 : ℝ)) aux5_24
          (show (((0 : ℝ)) : ℝ) < aux5_24 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_24 from (@Asym.costSpecs aux5_24 1048576 1 (@Asym.envelopeLeft aux5_24 aux5_22 aux5_23
          (@RealTerm.reflex aux5_24))).1)])) (@Asym.wideHead false aux5_24 2 aux5_15 aux5_25));
      let aux5_27 := (((@Rules.pow_rules false aux5_14 sa.J).2).2).1;
      let aux5_28 := @Rules.compareEq false aux5_7 aux5_11 (@Rules.nat_pow premise1 sa.J);
      let aux5_29 := @Rules.compareEq false aux5_9 aux5_7 (@Asym.natEq premise3 (premise1 ^ sa.J) premise4);
      let aux5_30 := aux5_6.1 (@chainSW ((0 : ℝ)) aux5_8 aux5_10 (@chainSW ((0 : ℝ)) aux5_12 aux5_8
          (@chainSW ((0 : ℝ)) aux5_13 aux5_12 aux5_26 (@RealTerm.eqGe aux5_12 aux5_13 aux5_27))
          (@RealTerm.eqGe aux5_8 aux5_12 aux5_28)) (@RealTerm.eqGe aux5_10 aux5_8 aux5_29));
      let aux5_31 := (@Rules.nat_ceil aux5_4).1;
      let aux5_32 : ℝ := @Rules.L false aux5_8;
      let aux5_33 : ℝ := @Rules.L false aux5_10;
      let aux5_34 : ℝ := @Rules.L false aux5_15;
      let aux5_35 : ℝ := @Rules.L false aux5_34;
      let aux5_36 := @Asym.wideTail false aux5_24 1 aux5_15 aux5_25;
      let aux5_37 : ℝ := ((↑C : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_38 : ℝ := @Rules.L false aux5_13;
      let aux5_39 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_40 : ℝ := @Rules.L false aux5_4;
      let aux5_41 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux5_42 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_43 : ℝ := ((Nat.cast (C + 5) : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise3 : ℝ)) * 1) : ℝ);
      let aux5_44 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * 1 : ℝ);
      let aux5_45 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux5_46 := @Monomial.Proof.single aux5_33;
      let aux5_47 := @Monomial.Proof.single aux5_42;
      let aux5_48 := @Monomial.Proof.right aux5_44;
      let aux5_49 := @Monomial.Proof.left aux5_44;
      let aux5_50 : ℝ := ((↑C : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise3 : ℝ)) * 1) : ℝ);
      let aux5_51 := @Monomial.Proof.single (((↑C : ℝ) : ℝ));
      let aux5_52 := @Monomial.Proof.rfl' aux5_41;
      let aux5_53 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_54 : ℝ := @Rules.L false aux5_17;
      let aux5_55 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_56 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_57 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_58 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      show False from by linarith only [(show (aux5_1 : ℝ) < aux5_3 from @liftLt false aux5_0 aux5_2
          (@Asym.realNLe aux5_2 aux5_0 premise5) (@chainSW ((0 : ℝ)) aux5_4 aux5_0 aux5_30 aux5_31)),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
          (@Rules.L false 2)) from @Rules.log_two_false.1), (show (aux5_33 : ℝ) = aux5_32
          from @Rules.compareEq false aux5_10 aux5_8 aux5_29), (show (aux5_24 : ℝ) < aux5_35
          from @Asym.wideHead false aux5_24 0 aux5_35 (@Asym.wideTail false aux5_24 0 aux5_34 aux5_36)),
          (show (aux5_17 : ℝ) = (100000 * 1) from aux5_19), (show (aux5_3 : ℝ) = aux5_37
          from (((@Rules.pow_rules false aux5_5 C).2).2).1), (show (aux5_32 : ℝ) = aux5_38
          from @Rules.compareEq false aux5_8 aux5_13 (@eqComp aux5_8 aux5_12 aux5_13 (@eqFlip aux5_12 aux5_8
          (@eqFlip aux5_8 aux5_12 aux5_28)) aux5_27)), (show (aux5_40 : ℝ) = aux5_39 from aux5_6.2.1),
          (show (aux5_39 : ℝ) = (aux5_37 + aux5_41) from @Monomial.Proof.dist aux5_33 aux5_42 ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 5 : ℝ) : ℝ))) aux5_39 (aux5_37 + aux5_41) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux5_39 aux5_43
          (@Monomial.Proof.merge aux5_33 aux5_42 aux5_44 aux5_45 aux5_43 aux5_46 aux5_47
          (@Monomial.Proof.takeR aux5_42 aux5_44 1 aux5_44 aux5_48)) (@Monomial.Proof.merge aux5_42 aux5_33 aux5_45 aux5_44 aux5_43
          aux5_47 aux5_46 (@Monomial.Proof.takeL aux5_42 1 aux5_44 aux5_44 aux5_49)))
          (@Monomial.Proof.add aux5_33 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux5_37 aux5_41
          (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (↑C : ℝ) : ℝ)) aux5_37 aux5_50 (@Monomial.Proof.merge aux5_33 (((↑C : ℝ) : ℝ)) aux5_44
          (((↑C : ℝ) * 1 : ℝ)) aux5_50 aux5_46 aux5_51 (@Monomial.Proof.takeR (((↑C : ℝ) : ℝ)) aux5_44 1 aux5_44 aux5_48))
          (@Monomial.Proof.merge (((↑C : ℝ) : ℝ)) aux5_33 (((↑C : ℝ) * 1 : ℝ)) aux5_44 aux5_50 aux5_51 aux5_46
          (@Monomial.Proof.takeL (((↑C : ℝ) : ℝ)) 1 aux5_44 aux5_44 aux5_49))) aux5_52) (@Rules.nat_add C 5)),
          (show (aux5_41 : ℝ) = (5 * aux5_33) from @Monomial.Proof.dist aux5_33 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux5_41
          (5 * aux5_33) aux5_52 (@Monomial.Proof.scale aux5_33 5 1 aux5_33 (@Monomial.Proof.join aux5_44 aux5_33 aux5_44
          (@Monomial.Proof.merge aux5_33 1 aux5_44 1 aux5_44 aux5_46 (@Monomial.Proof.rfl' 1) aux5_48) aux5_46))
          (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5))),
          (show (aux5_54 : ℝ) = aux5_53 from @Rules.Scale.liftUnit false aux5_17 false 100000 1 aux5_18),
          (show (aux5_53 : ℝ) = ((5 * aux5_55) + aux5_56) from @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_57) from (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1),
          (show (aux5_55 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
          (show (aux5_56 : ℝ) = (5 * aux5_57) from @Rules.Scale.Kpower false 3125 5 5 rfl),
          (show ((1048576 * aux5_17) : ℝ) ≤ aux5_24 from (@Asym.costSpecs aux5_24 1048576 aux5_17
          (@Asym.envelopeRight aux5_24 aux5_22 aux5_23 (@RealTerm.reflex aux5_24))).1),
          (show (aux5_54 : ℝ) ≤ aux5_58 from @liftLe false aux5_17 (((↑sa.J : ℝ) : ℝ)) aux5_21 aux5_20),
          (show ((65536 * aux5_35) : ℝ) < (aux5_34 + (1048576 * 1)) from ((@Rules.log_rules false aux5_34).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_34 (@chainWS ((0 : ℝ)) aux5_24 aux5_34 (@RealTerm.weaken ((0 : ℝ)) aux5_24
          (show (((0 : ℝ)) : ℝ) < aux5_24 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_24 from (@Asym.costSpecs aux5_24 1048576 1 (@Asym.envelopeLeft aux5_24 aux5_22 aux5_23
          (@RealTerm.reflex aux5_24))).1)])) (@Asym.wideHead false aux5_24 1 aux5_34 aux5_36)))),
          (show (aux5_38 : ℝ) = (aux5_58 + aux5_34) from aux5_16.2.2.2.2.2.2.2.2.2.2.1 aux5_26),
          (show (aux5_40 : ℝ) ≤ aux5_1 from @liftLe false aux5_4 aux5_0 aux5_31 aux5_30)]), ⟨Classical.byContradiction
          (fun premise5 => let aux5_0 : ℝ := @Asym.costOf 1048576 1;
      let aux5_1 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_2 : ℝ := @Asym.costOf 1048576 aux5_1;
      let aux5_3 : ℝ := @Asym.costOf 1048576 Q.C;
      let aux5_4 : ℝ := @Asym.envelope aux5_2 aux5_3;
      let aux5_5 : ℝ := @Asym.envelope aux5_0 aux5_4;
      let aux5_6 := @Asym.envelopeRight aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5);
      let aux5_7 := @Rules.log_two_false.1;
      let aux5_8 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_9 : ℝ := @Rules.L false aux5_8;
      let aux5_10 : ℝ := @Rules.L false aux5_9;
      let aux5_11 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_12 : ℝ := @Rules.L false aux5_11;
      let aux5_13 : ℝ := @Rules.L false aux5_12;
      let aux5_14 := @Rules.compareEq false aux5_11 aux5_8 (@Asym.natEq premise3 (premise1 ^ sa.J) premise4);
      let aux5_15 := @Rules.compareEq false aux5_12 aux5_9 aux5_14;
      let aux5_16 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_17 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_18 : ℝ := @Rules.L false aux5_17;
      let aux5_19 : ℝ := @Rules.L false aux5_18;
      let aux5_20 : ℝ := @Rules.L false aux5_19;
      let aux5_21 := @Asym.wideTail false aux5_5 2 aux5_17 (@Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 Q.C))) 3 (((↑premise6 : ℝ) : ℝ))) (@Asym.natTop false aux5_5 3 ℕ Filter.atTop
          (fun premise6 => premise6) (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.2.2.1);
      let aux5_22 := @Asym.wideTail false aux5_5 1 aux5_18 aux5_21;
      let aux5_23 := @Rules.Scale.nat 100000;
      let aux5_24 := @Rules.Scale.linear aux5_1 1 false 100000 0 aux5_23;
      let aux5_25 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_26 : ℝ := @Rules.L false aux5_25;
      let aux5_27 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_28 : ℝ := @Rules.L false aux5_27;
      let aux5_29 := @Rules.compareEq false aux5_8 aux5_27 (@Rules.nat_pow premise1 sa.J);
      let aux5_30 := (((@Rules.pow_rules false aux5_17 sa.J).2).2).1;
      let aux5_31 := @Rules.compareEq false aux5_9 aux5_25 (@eqComp aux5_9 aux5_28 aux5_25 (@eqFlip aux5_28 aux5_9
          (@eqFlip aux5_9 aux5_28 aux5_29)) aux5_30);
      let aux5_32 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_33 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_34 : ℝ := @Rules.L false aux5_33;
      let aux5_35 := (@Rules.pow_rules false ((log (↑premise3 : ℝ) : ℝ)) (C + 5)).2;
      let aux5_36 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (↑C : ℝ) : ℝ);
      let aux5_37 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux5_38 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_39 : ℝ := ((Nat.cast (C + 5) : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise3 : ℝ)) * 1) : ℝ);
      let aux5_40 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * 1 : ℝ);
      let aux5_41 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux5_42 := @Monomial.Proof.single aux5_13;
      let aux5_43 := @Monomial.Proof.single aux5_38;
      let aux5_44 := @Monomial.Proof.right aux5_40;
      let aux5_45 := @Monomial.Proof.rfl' aux5_37;
      let aux5_46 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_47 : ℝ := @Rules.L false aux5_1;
      let aux5_48 := @Rules.Scale.liftUnit false aux5_1 false 100000 1 aux5_23;
      let aux5_49 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_50 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_51 := @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl;
      let aux5_52 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_53 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux5_54 := @Rules.Scale.K2 false;
      let aux5_55 := @Rules.Scale.Kpower false 3125 5 5 rfl;
      let aux5_56 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      let aux5_57 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_58 := show (((0 : ℝ)) : ℝ) < aux5_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_1 : ℝ) = (100000 * 1) from aux5_24)];
      let aux5_59 := @liftLe false aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_57 aux5_58;
      let aux5_60 : ℝ := @Rules.L false aux5_16;
      let aux5_61 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_18;
      let aux5_62 := aux5_61.1 (@chainSW ((0 : ℝ)) aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_58 aux5_57) (@chainWS ((0 : ℝ)) aux5_5 aux5_18
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 2 aux5_18 aux5_21));
      let aux5_63 := aux5_61.2.2.2.2.2.2.2.2.2.2.1 aux5_62;
      let aux5_64 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7)];
      show False from by linarith only [(show ((1048576 * Q.C) : ℝ) ≤ aux5_5 from (@Asym.costSpecs aux5_5 1048576 Q.C
          (@Asym.envelopeRight aux5_5 aux5_2 aux5_3 aux5_6)).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7), (show (aux5_13 : ℝ) = aux5_10 from aux5_15),
          (show (aux5_16 : ℝ) < Q.C from @Asym.realNLe Q.C aux5_16 premise5),
          (show (aux5_5 : ℝ) < aux5_20 from @Asym.wideHead false aux5_5 0 aux5_20
          (@Asym.wideTail false aux5_5 0 aux5_19 aux5_22)), (show (aux5_1 : ℝ) = (100000 * 1) from aux5_24),
          (show (aux5_10 : ℝ) = aux5_26 from aux5_31), (show (aux5_34 : ℝ) = aux5_32 from aux5_35.2.1),
          (show (aux5_32 : ℝ) = (aux5_36 + aux5_37) from @Monomial.Proof.dist aux5_13 aux5_38 ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 5 : ℝ) : ℝ))) aux5_32 (aux5_36 + aux5_37) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux5_32 aux5_39
          (@Monomial.Proof.merge aux5_13 aux5_38 aux5_40 aux5_41 aux5_39 aux5_42 aux5_43
          (@Monomial.Proof.takeR aux5_38 aux5_40 1 aux5_40 aux5_44)) (@Monomial.Proof.merge aux5_38 aux5_13 aux5_41 aux5_40 aux5_39
          aux5_43 aux5_42 (@Monomial.Proof.takeL aux5_38 1 aux5_40 aux5_40 (@Monomial.Proof.left aux5_40))))
          (@Monomial.Proof.add aux5_13 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux5_36 aux5_37
          (@Monomial.Proof.rfl' aux5_36) aux5_45) (@Rules.nat_add C 5)), (show (aux5_37 : ℝ) = (5 * aux5_13)
          from @Monomial.Proof.dist aux5_13 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux5_37 (5 * aux5_13) aux5_45
          (@Monomial.Proof.scale aux5_13 5 1 aux5_13 (@Monomial.Proof.join aux5_40 aux5_13 aux5_40
          (@Monomial.Proof.merge aux5_13 1 aux5_40 1 aux5_40 aux5_42 (@Monomial.Proof.rfl' 1) aux5_44) aux5_42))
          (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5))),
          (show (aux5_47 : ℝ) = aux5_46 from aux5_48), (show (aux5_46 : ℝ) = ((5 * aux5_49) + aux5_50) from aux5_51),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_52) from aux5_53),
          (show (aux5_49 : ℝ) = (@Rules.L false 2) from aux5_54), (show (aux5_50 : ℝ) = (5 * aux5_52) from aux5_55),
          (show ((1048576 * aux5_1) : ℝ) ≤ aux5_5 from (@Asym.costSpecs aux5_5 1048576 aux5_1
          (@Asym.envelopeLeft aux5_5 aux5_2 aux5_3 aux5_6)).1), (show (aux5_47 : ℝ) ≤ aux5_56 from aux5_59),
          (show ((65536 * aux5_60) : ℝ) < (aux5_16 + (1048576 * 1)) from ((@Rules.log_rules false aux5_16).2).1 ((@Rules.nat_rules
          (⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊)).1)), (show ((65536 * aux5_20) : ℝ) < (aux5_19 + (1048576 * 1))
          from ((@Rules.log_rules false aux5_19).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_19 (@chainWS ((0 : ℝ)) aux5_5 aux5_19
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 1 aux5_19 aux5_22)))), (show (aux5_26 : ℝ) = (aux5_56 + aux5_19) from aux5_63),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_36 from (((((@Rules.mul_rules false aux5_13 (((↑C : ℝ) : ℝ))).2).2).2).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_13 (@chainSW ((0 : ℝ)) aux5_10 aux5_13 (@chainSW ((0 : ℝ)) aux5_26 aux5_10
          (show (((0 : ℝ)) : ℝ) < aux5_26 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_56
          from @chainSW ((0 : ℝ)) aux5_47 aux5_56 (@chainSW ((0 : ℝ)) aux5_46 aux5_47
          (show (((0 : ℝ)) : ℝ) < aux5_46 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_49 from @chainSW ((0 : ℝ))
          (@Rules.L false 2) aux5_49 aux5_64 (@RealTerm.eqGe aux5_49 (@Rules.L false 2) aux5_54)),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_50 from @RealTerm.weaken ((0 : ℝ)) aux5_50
          (show (((0 : ℝ)) : ℝ) < aux5_50 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_52 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux5_64), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_52) from aux5_53)]), (show (aux5_50 : ℝ) = (5 * aux5_52) from aux5_55)])),
          (show (aux5_46 : ℝ) = ((5 * aux5_49) + aux5_50) from aux5_51)]) (@RealTerm.eqGe aux5_47 aux5_46 aux5_48)) aux5_59),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_19 from @RealTerm.weaken ((0 : ℝ)) aux5_19 (@chainWS ((0 : ℝ)) aux5_5 aux5_19
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 1 aux5_19 aux5_22))), (show (aux5_26 : ℝ) = (aux5_56 + aux5_19) from aux5_63)])
          (@RealTerm.eqGe aux5_10 aux5_26 aux5_31)) (@RealTerm.eqGe aux5_13 aux5_10 aux5_15))) ((@Rules.nat_rules C).1)),
          (show (aux5_34 : ℝ) ≤ aux5_60 from @liftLe false aux5_33 aux5_16 ((@Rules.nat_ceil aux5_33).1) (aux5_35.1
          (@chainSW ((0 : ℝ)) aux5_9 aux5_12 (@chainSW ((0 : ℝ)) aux5_28 aux5_9 (@chainSW ((0 : ℝ)) aux5_25 aux5_28 aux5_62
          (@RealTerm.eqGe aux5_28 aux5_25 aux5_30)) (@RealTerm.eqGe aux5_9 aux5_28 aux5_29))
          (@RealTerm.eqGe aux5_12 aux5_9 aux5_14))))]), Classical.byContradiction
          (fun premise5 => let aux5_0 : ℝ := @Asym.costOf 1048576 1;
      let aux5_1 : ℝ := ((Nat.cast 100000 : ℝ) : ℝ);
      let aux5_2 : ℝ := @Asym.costOf 1048576 aux5_1;
      let aux5_3 : ℝ := @Asym.costOf 1048576 (@Rules.L false Q.c);
      let aux5_4 : ℝ := @Asym.envelope aux5_2 aux5_3;
      let aux5_5 : ℝ := @Asym.envelope aux5_0 aux5_4;
      let aux5_6 := @Asym.envelopeRight aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5);
      let aux5_7 := @Rules.log_two_false.1;
      let aux5_8 : ℝ := ((Nat.cast (premise1 ^ sa.J) : ℝ) : ℝ);
      let aux5_9 : ℝ := @Rules.L false aux5_8;
      let aux5_10 : ℝ := @Rules.L false aux5_9;
      let aux5_11 : ℝ := ((↑premise3 : ℝ) : ℝ);
      let aux5_12 : ℝ := @Rules.L false aux5_11;
      let aux5_13 : ℝ := @Rules.L false aux5_12;
      let aux5_14 := @Rules.compareEq false aux5_12 aux5_9 (@Rules.compareEq false aux5_11 aux5_8
          (@Asym.natEq premise3 (premise1 ^ sa.J) premise4));
      let aux5_15 : ℝ := ((↑premise1 : ℝ) : ℝ);
      let aux5_16 : ℝ := @Rules.L false aux5_15;
      let aux5_17 : ℝ := @Rules.L false aux5_16;
      let aux5_18 : ℝ := @Rules.L false aux5_17;
      let aux5_19 := @Asym.wideTail false aux5_5 2 aux5_15 (@Internal.here ℕ Filter.atTop (fun premise6 => @Asym.Wide false
          (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast 100000 : ℝ) : ℝ)))
          (@Asym.costOf 1048576 (@Rules.L false Q.c)))) 3 (((↑premise6 : ℝ) : ℝ)))
          (@Asym.natTop false aux5_5 3 ℕ Filter.atTop (fun premise6 => premise6)
          (@Asym.idTendsto ℕ Filter.atTop)) premise1 premise2.1.2.1.2.2.2);
      let aux5_20 := @Asym.wideTail false aux5_5 1 aux5_16 aux5_19;
      let aux5_21 := @Rules.Scale.nat 100000;
      let aux5_22 := @Rules.Scale.linear aux5_1 1 false 100000 0 aux5_21;
      let aux5_23 : ℝ := (1 * (↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ)⁻¹ : ℝ);
      let aux5_24 : ℝ := @Rules.L false aux5_23;
      let aux5_25 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ)⁻¹ : ℝ);
      let aux5_26 : ℝ := @Rules.L false aux5_25;
      let aux5_27 := @Rules.Scale.linear aux5_23 aux5_25 false 1 0 (@Rules.Scale.left 1 aux5_25 false 1 1 @Rules.Scale.one);
      let aux5_28 : ℝ := ((↑sa.J : ℝ) * Transcendence.Arith.Scl.Rules.L false (↑premise1 : ℝ) : ℝ);
      let aux5_29 : ℝ := @Rules.L false aux5_28;
      let aux5_30 : ℝ := ((↑premise1 : ℝ) ^ sa.J : ℝ);
      let aux5_31 : ℝ := @Rules.L false aux5_30;
      let aux5_32 := @Rules.compareEq false aux5_9 aux5_28 (@eqComp aux5_9 aux5_31 aux5_28 (@eqFlip aux5_31 aux5_9
          (@eqFlip aux5_9 aux5_31 (@Rules.compareEq false aux5_8 aux5_30 (@Rules.nat_pow premise1 sa.J))))
          ((((@Rules.pow_rules false aux5_15 sa.J).2).2).1));
      let aux5_33 : ℝ := ((↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ);
      let aux5_34 : ℝ := @Rules.L false aux5_33;
      let aux5_35 := @Rules.inv_rules false aux5_33;
      let aux5_36 : ℝ := ((Nat.cast (C + 5) : ℝ) * Transcendence.Arith.Scl.Rules.L false (log (↑premise3 : ℝ)) : ℝ);
      let aux5_37 : ℝ := (log (↑premise3 : ℝ) ^ (C + 5) : ℝ);
      let aux5_38 : ℝ := @Rules.L false aux5_37;
      let aux5_39 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (↑C : ℝ) : ℝ);
      let aux5_40 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) *
          (Nat.cast 5 : ℝ) : ℝ);
      let aux5_41 : ℝ := ((Nat.cast (C + 5) : ℝ) : ℝ);
      let aux5_42 : ℝ := ((Nat.cast (C + 5) : ℝ) * (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false
          (↑premise3 : ℝ)) * 1) : ℝ);
      let aux5_43 : ℝ := (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * 1 : ℝ);
      let aux5_44 : ℝ := ((Nat.cast (C + 5) : ℝ) * 1 : ℝ);
      let aux5_45 := @Monomial.Proof.single aux5_13;
      let aux5_46 := @Monomial.Proof.single aux5_41;
      let aux5_47 := @Monomial.Proof.right aux5_43;
      let aux5_48 := @Monomial.Proof.rfl' aux5_40;
      let aux5_49 : ℝ := @Rules.Scale.K false 100000 1;
      let aux5_50 : ℝ := @Rules.L false aux5_1;
      let aux5_51 := @Rules.Scale.liftUnit false aux5_1 false 100000 1 aux5_21;
      let aux5_52 : ℝ := @Rules.Scale.K false 2 1;
      let aux5_53 : ℝ := @Rules.Scale.K false 3125 1;
      let aux5_54 := @Rules.Scale.Kproduct false 100000 5 2 3125 rfl rfl;
      let aux5_55 : ℝ := @Rules.Scale.K false 5 1;
      let aux5_56 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux5_57 := @Rules.Scale.K2 false;
      let aux5_58 := @Rules.Scale.Kpower false 3125 5 5 rfl;
      let aux5_59 : ℝ := @Rules.L false (((↑sa.J : ℝ) : ℝ));
      let aux5_60 := @Asym.natLe 100000 sa.J sa.J_large;
      let aux5_61 := show (((0 : ℝ)) : ℝ) < aux5_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux5_1 : ℝ) = (100000 * 1) from aux5_22)];
      let aux5_62 := @liftLe false aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_60 aux5_61;
      let aux5_63 := @Asym.realNLe ((1 / (↑⌈log (↑premise3 : ℝ) ^ (C + 5)⌉₊ : ℝ) : ℝ)) Q.c premise5;
      let aux5_64 := @Rules.mul_rules false (((↑sa.J : ℝ) : ℝ)) aux5_16;
      let aux5_65 := aux5_64.2.2.2.2.2.2.2.2.2.2.1 (aux5_64.1 (@chainSW ((0 : ℝ)) aux5_1 (((↑sa.J : ℝ) : ℝ)) aux5_61 aux5_60)
          (@chainWS ((0 : ℝ)) aux5_5 aux5_16 (@RealTerm.weaken ((0 : ℝ)) aux5_5
          (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_5 from (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4
          (@RealTerm.reflex aux5_5))).1)])) (@Asym.wideHead false aux5_5 2 aux5_16 aux5_19)));
      let aux5_66 := @Rules.nat_ceil aux5_37;
      let aux5_67 := show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
          (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7)];
      show False from by linarith only [(show ((1048576 * (-(@Rules.L false Q.c))) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 (@Rules.L false Q.c) (@Asym.envelopeRight aux5_5 aux5_2 aux5_3 aux5_6)).2),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux5_7),
          (show (aux5_13 : ℝ) = aux5_10 from aux5_14), (show (aux5_5 : ℝ) < aux5_18 from @Asym.wideHead false aux5_5 0 aux5_18
          (@Asym.wideTail false aux5_5 0 aux5_17 aux5_20)), (show (aux5_1 : ℝ) = (100000 * 1) from aux5_22),
          (show (aux5_24 : ℝ) = aux5_26 from @Rules.compareEq false aux5_23 aux5_25 aux5_27),
          (show (aux5_10 : ℝ) = aux5_29 from aux5_32), (show (aux5_26 : ℝ) = (-aux5_34) from aux5_35.1),
          (show (aux5_38 : ℝ) = aux5_36 from (((@Rules.pow_rules false ((log (↑premise3 : ℝ) : ℝ)) (C + 5)).2).2).1),
          (show (aux5_36 : ℝ) = (aux5_39 + aux5_40) from @Monomial.Proof.dist aux5_13 aux5_41 ((((↑C : ℝ) : ℝ)) +
          (((Nat.cast 5 : ℝ) : ℝ))) aux5_36 (aux5_39 + aux5_40) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
          (Transcendence.Arith.Scl.Rules.L false (↑premise3 : ℝ)) * (Nat.cast (C + 5) : ℝ) : ℝ)) aux5_36 aux5_42
          (@Monomial.Proof.merge aux5_13 aux5_41 aux5_43 aux5_44 aux5_42 aux5_45 aux5_46
          (@Monomial.Proof.takeR aux5_41 aux5_43 1 aux5_43 aux5_47)) (@Monomial.Proof.merge aux5_41 aux5_13 aux5_44 aux5_43 aux5_42
          aux5_46 aux5_45 (@Monomial.Proof.takeL aux5_41 1 aux5_43 aux5_43 (@Monomial.Proof.left aux5_43))))
          (@Monomial.Proof.add aux5_13 (((↑C : ℝ) : ℝ)) (((Nat.cast 5 : ℝ) : ℝ)) aux5_39 aux5_40
          (@Monomial.Proof.rfl' aux5_39) aux5_48) (@Rules.nat_add C 5)), (show (aux5_40 : ℝ) = (5 * aux5_13)
          from @Monomial.Proof.dist aux5_13 (((Nat.cast 5 : ℝ) : ℝ)) (5 * 1) aux5_40 (5 * aux5_13) aux5_48
          (@Monomial.Proof.scale aux5_13 5 1 aux5_13 (@Monomial.Proof.join aux5_43 aux5_13 aux5_43
          (@Monomial.Proof.merge aux5_13 1 aux5_43 1 aux5_43 aux5_45 (@Monomial.Proof.rfl' 1) aux5_47) aux5_45))
          (@Rules.Scale.linear (((Nat.cast 5 : ℝ) : ℝ)) 1 false 5 0 (@Rules.Scale.nat 5))),
          (show (aux5_50 : ℝ) = aux5_49 from aux5_51), (show (aux5_49 : ℝ) = ((5 * aux5_52) + aux5_53) from aux5_54),
          (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_55) from aux5_56),
          (show (aux5_52 : ℝ) = (@Rules.L false 2) from aux5_57), (show (aux5_53 : ℝ) = (5 * aux5_55) from aux5_58),
          (show ((1048576 * aux5_1) : ℝ) ≤ aux5_5 from (@Asym.costSpecs aux5_5 1048576 aux5_1
          (@Asym.envelopeLeft aux5_5 aux5_2 aux5_3 aux5_6)).1), (show (aux5_50 : ℝ) ≤ aux5_59 from aux5_62),
          (show ((@Rules.L false Q.c) : ℝ) < aux5_24 from @liftLt false Q.c aux5_23 aux5_63 (DigitPrime.c_pos Q)),
          (show ((65536 * aux5_18) : ℝ) < (aux5_17 + (1048576 * 1)) from ((@Rules.log_rules false aux5_17).2).1
          (@RealTerm.weaken ((0 : ℝ)) aux5_17 (@chainWS ((0 : ℝ)) aux5_5 aux5_17 (@RealTerm.weaken ((0 : ℝ)) aux5_5
          (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((1048576 * 1) : ℝ) ≤ aux5_5 from (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4
          (@RealTerm.reflex aux5_5))).1)])) (@Asym.wideHead false aux5_5 1 aux5_17 aux5_20)))),
          (show (aux5_29 : ℝ) = (aux5_59 + aux5_17) from aux5_65), (show (aux5_38 : ℝ) ≤ aux5_34
          from @liftLe false aux5_37 aux5_33 aux5_66.1 (@RealTerm.notLe aux5_37 ((0 : ℝ)) (@revEq
          (@RealTerm.le aux5_37 ((0 : ℝ))) aux5_33 ((0 : ℝ)) aux5_66.2.2 (@RealTerm.notLe aux5_33 ((0 : ℝ)) (@revLe
          (@RealTerm.le aux5_33 ((0 : ℝ))) aux5_25 ((0 : ℝ)) aux5_35.2.2.2.2 (@chainSW ((0 : ℝ)) aux5_23 aux5_25
          (@chainWS ((0 : ℝ)) Q.c aux5_23 (@RealTerm.weaken ((0 : ℝ)) Q.c (DigitPrime.c_pos Q)) aux5_63)
          (@RealTerm.eqLe aux5_23 aux5_25 aux5_27))))))), (show (((0 : ℝ)) : ℝ) ≤ aux5_39
          from (((((@Rules.mul_rules false aux5_13 (((↑C : ℝ) : ℝ))).2).2).2).2).1 (@RealTerm.weaken ((0 : ℝ)) aux5_13
          (@chainSW ((0 : ℝ)) aux5_10 aux5_13 (@chainSW ((0 : ℝ)) aux5_29 aux5_10
          (show (((0 : ℝ)) : ℝ) < aux5_29 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_59
          from @chainSW ((0 : ℝ)) aux5_50 aux5_59 (@chainSW ((0 : ℝ)) aux5_49 aux5_50
          (show (((0 : ℝ)) : ℝ) < aux5_49 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_52 from @chainSW ((0 : ℝ))
          (@Rules.L false 2) aux5_52 aux5_67 (@RealTerm.eqGe aux5_52 (@Rules.L false 2) aux5_57)),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_53 from @RealTerm.weaken ((0 : ℝ)) aux5_53
          (show (((0 : ℝ)) : ℝ) < aux5_53 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux5_55 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from aux5_67), (show ((594 *
          (@Rules.L false 2)) : ℝ) ≤ (256 * aux5_55) from aux5_56)]), (show (aux5_53 : ℝ) = (5 * aux5_55) from aux5_58)])),
          (show (aux5_49 : ℝ) = ((5 * aux5_52) + aux5_53) from aux5_54)]) (@RealTerm.eqGe aux5_50 aux5_49 aux5_51)) aux5_62),
          (show (((0 : ℝ)) : ℝ) ≤ aux5_17 from @RealTerm.weaken ((0 : ℝ)) aux5_17 (@chainWS ((0 : ℝ)) aux5_5 aux5_17
          (@RealTerm.weaken ((0 : ℝ)) aux5_5 (show (((0 : ℝ)) : ℝ) < aux5_5 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1048576 * 1) : ℝ) ≤ aux5_5 from
          (@Asym.costSpecs aux5_5 1048576 1 (@Asym.envelopeLeft aux5_5 aux5_0 aux5_4 (@RealTerm.reflex aux5_5))).1)]))
          (@Asym.wideHead false aux5_5 1 aux5_17 aux5_20))), (show (aux5_29 : ℝ) = (aux5_59 + aux5_17) from aux5_65)])
          (@RealTerm.eqGe aux5_10 aux5_29 aux5_32)) (@RealTerm.eqGe aux5_13 aux5_10 aux5_14))) ((@Rules.nat_rules C).1))])⟩⟩⟩⟩⟩⟩⟩))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end

end

import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionMirror2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangent2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Construct/Pulse.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/- ### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees. -/

section

variable {q : ℕ} (p : Params q)

/- Unit increment of log width. -/
def step : ℝ := Real.log p.B ^ 4 / 10

/- Birth error allowed for one vector fan split. -/
def fanFee (n : ℕ) : ℝ := n * (1 / p.W + 1 / p.W)

/- Birth error allowed for one vector gap split (or for a whole branch). -/
def fee (n : ℕ) : ℝ := n * (1 / p.B ^ 160 + 1 / p.B ^ 160)

/- Large-`B` assumption for width estimates. -/
def Room : Prop := 10 ^ 8 ≤ Real.log p.B

theorem step_nonneg : 0 ≤ step p := by
  unfold step
  positivity

variable {p}

namespace Room
variable (h : Room p)
include h

theorem log : Real.log p.B ≤ step p := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := Real.log p.B ^ 4 * 10⁻¹;
      let aux1_1 : ℝ := @Rules.L false aux1_0;
      let aux1_2 : ℝ := @Rules.L false (@Rules.L false p.B);
      let aux1_3 := (@Rules.npowLit false (Real.log p.B) 4 rfl).2;
      let aux1_4 := @Rules.Scale.nat 10;
      let aux1_5 := @Rules.Scale.pow 10 8 10 1 aux1_4;
      let aux1_6 := show (((0 : ℝ)) : ℝ) < (10 ^ 8) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 8) : ℝ) = (100000000 * 1) from @Rules.Scale.linear (10 ^ 8) 1 false 100000000 0 aux1_5)];
      let aux1_7 := aux1_3.1 (@chainSW ((0 : ℝ)) (10 ^ 8) (@Rules.L false p.B) aux1_6 h);
      let aux1_8 := @Rules.Scale.right (Real.log p.B ^ 4) 10⁻¹ false 1 10 (@Rules.Scale.inv 10 false 10 1 aux1_4);
      let aux1_9 : ℝ := @Rules.L false (Real.log p.B ^ 4);
      let aux1_10 : ℝ := @Rules.Scale.K false 100000000 1;
      let aux1_11 : ℝ := @Rules.L false (10 ^ 8);
      let aux1_12 : ℝ := @Rules.Scale.K false 2 1;
      let aux1_13 : ℝ := @Rules.Scale.K false 390625 1;
      let aux1_14 : ℝ := @Rules.Scale.K false 10 1;
      let aux1_15 : ℝ := @Rules.Scale.K false 1 10;
      let aux1_16 : ℝ := @Rules.Scale.K false 5 1;
      show False from by
          have normalize0 := (show (aux1_14 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_12) + aux1_16)
              from @Rules.Scale.Kproduct false 10 1 2 5 rfl rfl)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show (aux1_1 : ℝ) < aux1_2 from @liftLt false aux1_0 (@Rules.L false p.B)
              (@Asym.realNLe (Real.log p.B) (Real.log p.B ^ 4 / 10) premise1) (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (Real.log p.B ^ 4) from aux1_7), (show ((10 * aux1_0) : ℝ) = (Real.log p.B ^ 4)
              from @Rules.Scale.linear aux1_0 (Real.log p.B ^ 4) false 1 9 aux1_8)])),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
              (@Rules.L false 2)) from @Rules.log_two_false.1), (show (aux1_9 : ℝ) = (4 * aux1_2) from aux1_3.2.1),
              (show (aux1_11 : ℝ) = aux1_10 from @Rules.Scale.liftUnit false (10 ^ 8) false 100000000 1 aux1_5),
              (show (aux1_10 : ℝ) = ((8 * aux1_12) + aux1_13) from @Rules.Scale.Kproduct false 100000000 8 2 390625 rfl rfl),
              (show (aux1_15 : ℝ) = -aux1_14 from @Rules.Scale.Kinv false 10),
              (show (aux1_12 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
              (show (aux1_13 : ℝ) = (8 * aux1_16) from @Rules.Scale.Kpower false 390625 8 5 rfl), normalize0,
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_16) from (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1),
              (show (aux1_11 : ℝ) ≤ aux1_2 from @liftLe false (10 ^ 8) (@Rules.L false p.B) h aux1_6),
              (show (aux1_1 : ℝ) = (aux1_9 + aux1_15) from (@Rules.Scale.lift false aux1_0
              (Real.log p.B ^ 4) false 1 10 aux1_8 rfl).1 aux1_7)]))

theorem fan : 10000 * Real.log p.W ^ 2 ≤ step p := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux1_1 := @Rules.Scale.enclose false 5 256 594 595 rfl rfl;
      let aux1_2 := @Rules.log_two_false;
      let aux1_3 : ℝ := @Rules.L false (@Rules.L false p.B);
      let aux1_4 : ℝ := @Rules.L false (Real.log p.B ^ 4);
      let aux1_5 := (@Rules.npowLit false (Real.log p.B) 4 rfl).2;
      let aux1_6 : ℝ := Real.log (p.B ^ 5000) ^ 2;
      let aux1_7 : ℝ := @Rules.L false aux1_6;
      let aux1_8 : ℝ := @Rules.L false (p.B ^ 5000);
      let aux1_9 : ℝ := @Rules.L false aux1_8;
      let aux1_10 := (((@Rules.npowLit false (Real.log (p.B ^ 5000)) 2 rfl).2).2).1;
      let aux1_11 : ℝ := @Rules.Scale.K false 100000000 1;
      let aux1_12 : ℝ := @Rules.L false (10 ^ 8);
      let aux1_13 := @Rules.Scale.nat 10;
      let aux1_14 := @Rules.Scale.pow 10 8 10 1 aux1_13;
      let aux1_15 := @Rules.Scale.liftUnit false (10 ^ 8) false 100000000 1 aux1_14;
      let aux1_16 : ℝ := @Rules.Scale.K false 10000 1;
      let aux1_17 : ℝ := @Rules.Scale.K false 2 1;
      let aux1_18 : ℝ := @Rules.Scale.K false 625 1;
      let aux1_19 := @Rules.Scale.Kproduct false 10000 4 2 625 rfl rfl;
      let aux1_20 : ℝ := @Rules.Scale.K false 390625 1;
      let aux1_21 := @Rules.Scale.Kproduct false 100000000 8 2 390625 rfl rfl;
      let aux1_22 : ℝ := @Rules.Scale.K false 10 1;
      let aux1_23 : ℝ := @Rules.Scale.K false 1 10;
      let aux1_24 := @Rules.Scale.Kinv false 10;
      let aux1_25 := @Rules.Scale.K2 false;
      let aux1_26 := @Rules.Scale.Kpower false 625 4 5 rfl;
      let aux1_27 := @Rules.Scale.Kpower false 390625 8 5 rfl;
      let aux1_28 := @Rules.Scale.Kproduct false 10 1 2 5 rfl rfl;
      let aux1_29 := show (((0 : ℝ)) : ℝ) < (10 ^ 8) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 8) : ℝ) = (100000000 * 1) from @Rules.Scale.linear (10 ^ 8) 1 false 100000000 0 aux1_14)];
      let aux1_30 := @liftLe false (10 ^ 8) (@Rules.L false p.B) h aux1_29;
      let aux1_31 : ℝ := Real.log p.B ^ 4 * 10⁻¹;
      let aux1_32 : ℝ := @Rules.L false aux1_31;
      let aux1_33 := @Rules.Scale.right (Real.log p.B ^ 4) 10⁻¹ false 1 10 (@Rules.Scale.inv 10 false 10 1 aux1_13);
      let aux1_34 := @chainSW ((0 : ℝ)) (10 ^ 8) (@Rules.L false p.B) aux1_29 h;
      let aux1_35 := (@Rules.Scale.lift false aux1_31 (Real.log p.B ^ 4) false 1 10 aux1_33 rfl).1 (aux1_5.1 aux1_34);
      let aux1_36 : ℝ := 10000 * Real.log (p.B ^ 5000) ^ 2;
      let aux1_37 : ℝ := @Rules.L false aux1_36;
      let aux1_38 := @Rules.Scale.left 10000 aux1_6 false 10000 1 (@Rules.Scale.nat 10000);
      let aux1_39 := @Rules.Scale.linear aux1_31 (Real.log p.B ^ 4) false 1 9 aux1_33;
      let aux1_40 := @Asym.realNLe aux1_36 (Real.log p.B ^ 4 / 10) premise1;
      let aux1_41 := (@Rules.Scale.lift false aux1_36 aux1_6 false 10000 1 aux1_38 rfl).1
          (show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_36
          from @chainWS ((0 : ℝ)) aux1_31 aux1_36 (show (((0 : ℝ)) : ℝ) ≤ aux1_31 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ (Real.log p.B ^ 4) from (@Rules.powEvenRules (Real.log p.B) 4 (@Rules.powEven 2)).1),
          (show ((10 * aux1_31) : ℝ) = (Real.log p.B ^ 4) from aux1_39)]) aux1_40),
          (show (aux1_36 : ℝ) = (10000 * aux1_6) from @Rules.Scale.linear aux1_36 aux1_6 false 10000 0 aux1_38)]);
      let aux1_42 := @liftLt false aux1_31 aux1_36 aux1_40 (show (((0 : ℝ)) : ℝ) < aux1_31 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (Real.log p.B ^ 4) from aux1_5.1 aux1_34),
          (show ((10 * aux1_31) : ℝ) = (Real.log p.B ^ 4) from aux1_39)]);
      let aux1_43 := (((@Rules.npowLit false p.B 5000 rfl).2).2).1;
      let aux1_44 := show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [(show (((0 : ℝ)) : ℝ) <
          (@Rules.L false p.B) from aux1_34), (show (aux1_8 : ℝ) = (5000 * (@Rules.L false p.B)) from aux1_43)];
      let aux1_45 := @Rules.log_one_rule false;
      let aux1_46 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
          (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_2.2)];
      let aux1_47 := show ((10 * aux1_17) : ℝ) < (7 * 1) from by linarith only [(show ((10 *
          (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_46), (show (aux1_17 : ℝ) = (@Rules.L false 2) from aux1_25)];
      let aux1_48 := show ((512 * aux1_0) : ℝ) < (833 * 1) from by linarith only [
          (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_46), (show ((256 * aux1_0) : ℝ) ≤ (595 *
          (@Rules.L false 2)) from aux1_1.2)];
      let aux1_49 := show ((640 * aux1_16) : ℝ) < (5957 * 1) from by linarith only [
          (show ((10 * aux1_17) : ℝ) < (7 * 1) from aux1_47), (show ((128 * aux1_18) : ℝ) < (833 * 1) from by linarith only [
          (show ((512 * aux1_0) : ℝ) < (833 * 1) from aux1_48), (show (aux1_18 : ℝ) = (4 * aux1_0) from aux1_26)]),
          (show (aux1_16 : ℝ) = ((4 * aux1_17) + aux1_18) from aux1_19)];
      let aux1_50 := show ((-(5957 * 1)) : ℝ) < (2560 * aux1_23) from by linarith only [
          (show ((2560 * aux1_22) : ℝ) < (5957 * 1) from by
          have normalize0 := (show (aux1_22 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_17) + aux1_0) from aux1_28)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show ((10 * aux1_17) : ℝ) < (7 * 1) from aux1_47),
              (show ((512 * aux1_0) : ℝ) < (833 * 1) from aux1_48), normalize0]), (show (aux1_23 : ℝ) = -aux1_22 from aux1_24)];
      show False from by
          have normalize0 := (show (aux1_22 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_17) + aux1_0) from aux1_28)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1.1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (aux1_4 : ℝ) = (4 * aux1_3) from aux1_5.2.1), (show (aux1_7 : ℝ) = (2 * aux1_9) from aux1_10),
              (show (aux1_12 : ℝ) = aux1_11 from aux1_15), (show (aux1_16 : ℝ) = ((4 * aux1_17) + aux1_18) from aux1_19),
              (show (aux1_11 : ℝ) = ((8 * aux1_17) + aux1_20) from aux1_21), (show (aux1_23 : ℝ) = -aux1_22 from aux1_24),
              (show (aux1_17 : ℝ) = (@Rules.L false 2) from aux1_25), (show (aux1_18 : ℝ) = (4 * aux1_0) from aux1_26),
              (show (aux1_20 : ℝ) = (8 * aux1_0) from aux1_27), normalize0, (show (aux1_12 : ℝ) ≤ aux1_3 from aux1_30),
              (show (aux1_32 : ℝ) = (aux1_4 + aux1_23) from aux1_35), (show (aux1_37 : ℝ) = (aux1_7 + aux1_16) from aux1_41),
              (show (aux1_32 : ℝ) < aux1_37 from aux1_42), (show (aux1_9 : ℝ) ≤ (aux1_3 + (13 *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 13 aux1_8 (@Rules.L false p.B) aux1_44
              (show (aux1_8 : ℝ) ≤ (8192 * (@Rules.L false p.B)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_8 : ℝ) = (5000 * (@Rules.L false p.B)) from aux1_43),
              (show ((18446744073709551616 * 1) : ℝ) < aux1_8 from @RealTerm.notLe aux1_8 (18446744073709551616 * 1) (@revLe
              (@RealTerm.le aux1_8 (18446744073709551616 * 1)) aux1_9 ((@Rules.L false 1) + (64 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 64 aux1_8 1 aux1_44) (show (((@Rules.L false 1) + (64 *
              (@Rules.L false 2))) : ℝ) < aux1_9 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux1_45), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_46), (show ((1228867 * 1) : ℝ) < (25600 * aux1_9) from by linarith only [
              (show ((1228867 * 1) : ℝ) < (12800 * aux1_7) from by linarith only [
              (show ((640 * aux1_16) : ℝ) < (5957 * 1) from aux1_49), (show ((1348007 * 1) : ℝ) < (12800 * aux1_37)
              from by linarith only [(show ((1348007 * 1) : ℝ) < (12800 * aux1_32) from by linarith only [
              (show ((2691 * 1) : ℝ) < (25 * aux1_4) from by linarith only [(show ((2691 * 1) : ℝ) < (100 * aux1_3)
              from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 1) from @RealTerm.eqGe
              (@Rules.L false 1) ((0 : ℝ)) aux1_45), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (((@Rules.L false 1) + (39 * (@Rules.L false 2))) : ℝ) < aux1_3
              from @Rules.compareLt false false false 39 0 1 (@Rules.L false p.B) @Rules.one_rule
              (show ((549755813888 * 1) : ℝ) < (@Rules.L false p.B) from by linarith only [
              (show ((562949953421312 * 1) : ℝ) < (625 * (@Rules.L false p.B)) from by linarith only [
              (show ((4503599627370496 * 1) : ℝ) < aux1_8 from @RealTerm.notLe aux1_8 (4503599627370496 * 1) (@revLe
              (@RealTerm.le aux1_8 (4503599627370496 * 1)) aux1_9 ((@Rules.L false 1) + (52 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 52 aux1_8 1 aux1_44) (show (((@Rules.L false 1) + (52 *
              (@Rules.L false 2))) : ℝ) < aux1_9 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux1_45), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_46), (show ((946243 * 1) : ℝ) < (25600 * aux1_9) from by linarith only [
              (show ((946243 * 1) : ℝ) < (12800 * aux1_7) from by linarith only [(show ((640 * aux1_16) : ℝ) < (5957 * 1)
              from aux1_49), (show ((1065383 * 1) : ℝ) < (12800 * aux1_37) from by linarith only [
              (show ((1065383 * 1) : ℝ) < (12800 * aux1_32) from by linarith only [
              (show ((2139 * 1) : ℝ) < (25 * aux1_4) from by linarith only [(show ((2139 * 1) : ℝ) < (100 * aux1_3)
              from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (@Rules.L false 1) from @RealTerm.eqGe
              (@Rules.L false 1) ((0 : ℝ)) aux1_45), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (((@Rules.L false 1) + (31 * (@Rules.L false 2))) : ℝ) < aux1_3
              from @Rules.compareLt false false false 31 0 1 (@Rules.L false p.B) @Rules.one_rule
              (show ((2147483648 * 1) : ℝ) < (@Rules.L false p.B) from by linarith only [
              (show ((2199023255552 * 1) : ℝ) < (625 * (@Rules.L false p.B)) from by linarith only [
              (show ((17592186044416 * 1) : ℝ) < aux1_8 from @RealTerm.notLe aux1_8 (17592186044416 * 1) (@revLe
              (@RealTerm.le aux1_8 (17592186044416 * 1)) aux1_9 ((@Rules.L false 1) + (44 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 44 aux1_8 1 aux1_44) (show (((@Rules.L false 1) + (44 *
              (@Rules.L false 2))) : ℝ) < aux1_9 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) aux1_45), (show ((10 *
              (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_46), (show ((31579 * 1) : ℝ) < (1024 * aux1_9) from by linarith only [
              (show ((31579 * 1) : ℝ) < (512 * aux1_7) from by linarith only [(show ((640 * aux1_16) : ℝ) < (5957 * 1)
              from aux1_49), (show ((181723 * 1) : ℝ) < (2560 * aux1_37) from by linarith only [
              (show ((181723 * 1) : ℝ) < (2560 * aux1_32) from by linarith only [(show ((1173 * 1) : ℝ) < (16 * aux1_4)
              from by linarith only [(show ((1173 * 1) : ℝ) < (64 * aux1_3) from by linarith only [
              (show ((1173 * 1) : ℝ) < (64 * aux1_12) from by linarith only [(show ((1173 * 1) : ℝ) < (64 * aux1_11)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux1_17) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show (aux1_17 : ℝ) = (@Rules.L false 2) from aux1_25)]), (show ((20493 * 1) : ℝ) < (1600 * aux1_20)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux1_0) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_2.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1.1)]),
              (show (aux1_20 : ℝ) = (8 * aux1_0) from aux1_27)]), (show (aux1_11 : ℝ) = ((8 * aux1_17) + aux1_20) from aux1_21)]),
              (show (aux1_12 : ℝ) = aux1_11 from aux1_15)]), (show (aux1_12 : ℝ) ≤ aux1_3 from aux1_30)]),
              (show (aux1_4 : ℝ) = (4 * aux1_3) from aux1_5.2.1)]), (show ((-(5957 * 1)) : ℝ) < (2560 * aux1_23) from aux1_50),
              (show (aux1_32 : ℝ) = (aux1_4 + aux1_23) from aux1_35)]), (show (aux1_32 : ℝ) < aux1_37 from aux1_42)]),
              (show (aux1_37 : ℝ) = (aux1_7 + aux1_16) from aux1_41)]), (show (aux1_7 : ℝ) = (2 * aux1_9) from aux1_10)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux1_8 : ℝ) = (5000 *
              (@Rules.L false p.B)) from aux1_43)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]),
              (show (aux1_4 : ℝ) = (4 * aux1_3) from aux1_5.2.1)]), (show ((-(5957 * 1)) : ℝ) < (2560 * aux1_23) from aux1_50),
              (show (aux1_32 : ℝ) = (aux1_4 + aux1_23) from aux1_35)]), (show (aux1_32 : ℝ) < aux1_37 from aux1_42)]),
              (show (aux1_37 : ℝ) = (aux1_7 + aux1_16) from aux1_41)]), (show (aux1_7 : ℝ) = (2 * aux1_9) from aux1_10)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux1_8 : ℝ) = (5000 *
              (@Rules.L false p.B)) from aux1_43)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]),
              (show (aux1_4 : ℝ) = (4 * aux1_3) from aux1_5.2.1)]), (show ((-(5957 * 1)) : ℝ) < (2560 * aux1_23) from aux1_50),
              (show (aux1_32 : ℝ) = (aux1_4 + aux1_23) from aux1_35)]), (show (aux1_32 : ℝ) < aux1_37 from aux1_42)]),
              (show (aux1_37 : ℝ) = (aux1_7 + aux1_16) from aux1_41)]), (show (aux1_7 : ℝ) = (2 * aux1_9) from aux1_10)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]))]))

theorem gap : 1000 * Real.log p.B ≤ step p := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := Real.log p.B ^ 4 * 10⁻¹;
      let aux1_1 : ℝ := @Rules.L false aux1_0;
      let aux1_2 : ℝ := 1000 * Real.log p.B;
      let aux1_3 : ℝ := @Rules.L false aux1_2;
      let aux1_4 := (@Rules.npowLit false (Real.log p.B) 4 rfl).2;
      let aux1_5 := @Rules.Scale.nat 10;
      let aux1_6 := @Rules.Scale.pow 10 8 10 1 aux1_5;
      let aux1_7 := show (((0 : ℝ)) : ℝ) < (10 ^ 8) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 8) : ℝ) = (100000000 * 1) from @Rules.Scale.linear (10 ^ 8) 1 false 100000000 0 aux1_6)];
      let aux1_8 := @chainSW ((0 : ℝ)) (10 ^ 8) (@Rules.L false p.B) aux1_7 h;
      let aux1_9 := @Rules.Scale.right (Real.log p.B ^ 4) 10⁻¹ false 1 10 (@Rules.Scale.inv 10 false 10 1 aux1_5);
      let aux1_10 : ℝ := @Rules.L false (@Rules.L false p.B);
      let aux1_11 : ℝ := @Rules.L false (Real.log p.B ^ 4);
      let aux1_12 : ℝ := @Rules.Scale.K false 100000000 1;
      let aux1_13 : ℝ := @Rules.L false (10 ^ 8);
      let aux1_14 : ℝ := @Rules.Scale.K false 2 1;
      let aux1_15 : ℝ := @Rules.Scale.K false 390625 1;
      let aux1_16 : ℝ := @Rules.Scale.K false 10 1;
      let aux1_17 : ℝ := @Rules.Scale.K false 1 10;
      let aux1_18 : ℝ := @Rules.Scale.K false 1000 1;
      let aux1_19 : ℝ := @Rules.Scale.K false 125 1;
      let aux1_20 : ℝ := @Rules.Scale.K false 5 1;
      show False from by
          have normalize0 := (show (aux1_16 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_14) + aux1_20)
              from @Rules.Scale.Kproduct false 10 1 2 5 rfl rfl)
          simp only [Nat.cast_one] at normalize0
          linarith only [(show (aux1_1 : ℝ) < aux1_3 from @liftLt false aux1_0 aux1_2
              (@Asym.realNLe aux1_2 (Real.log p.B ^ 4 / 10) premise1) (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (Real.log p.B ^ 4) from aux1_4.1 aux1_8),
              (show ((10 * aux1_0) : ℝ) = (Real.log p.B ^ 4) from @Rules.Scale.linear aux1_0
              (Real.log p.B ^ 4) false 1 9 aux1_9)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from @Rules.log_two_false.1),
              (show (aux1_11 : ℝ) = (4 * aux1_10) from aux1_4.2.1), (show (aux1_13 : ℝ) = aux1_12
              from @Rules.Scale.liftUnit false (10 ^ 8) false 100000000 1 aux1_6),
              (show (aux1_12 : ℝ) = ((8 * aux1_14) + aux1_15) from @Rules.Scale.Kproduct false 100000000 8 2 390625 rfl rfl),
              (show (aux1_17 : ℝ) = -aux1_16 from @Rules.Scale.Kinv false 10),
              (show (aux1_18 : ℝ) = ((3 * aux1_14) + aux1_19) from @Rules.Scale.Kproduct false 1000 3 2 125 rfl rfl),
              (show (aux1_14 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
              (show (aux1_15 : ℝ) = (8 * aux1_20) from @Rules.Scale.Kpower false 390625 8 5 rfl), normalize0,
              (show (aux1_19 : ℝ) = (3 * aux1_20) from @Rules.Scale.Kpower false 125 3 5 rfl),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_20) from (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1),
              (show (aux1_13 : ℝ) ≤ aux1_10 from @liftLe false (10 ^ 8) (@Rules.L false p.B) h aux1_7),
              (show (aux1_3 : ℝ) = (aux1_10 + aux1_18) from (@Rules.Scale.lift false aux1_2 (Real.log p.B) false 1000 1
              (@Rules.Scale.left 1000 (Real.log p.B) false 1000 1 (@Rules.Scale.nat 1000)) rfl).1 aux1_8),
              (show (aux1_1 : ℝ) = (aux1_11 + aux1_17) from (@Rules.Scale.lift false aux1_0
              (Real.log p.B ^ 4) false 1 10 aux1_9 rfl).1 (aux1_4.1 aux1_8))]))

theorem two : Real.log 2 ≤ step p := by
  exact le_trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K false 2 1;
                         let aux1_1 := @Rules.log_two_false;
                         let aux1_2 : ℝ := @Rules.Scale.K false 625 1;
                         let aux1_3 : ℝ := @Rules.Scale.K false 5 1;
                         let aux1_4 : ℝ := @Rules.Scale.K false 10000 1;
                         let aux1_5 : ℝ := @Rules.L false (10 ^ 4);
                         let aux1_6 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                         show False from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux1_0) from by linarith only [
                             (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_1.1),
                             (show (aux1_0 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false)]),
                             (show ((20493 * 1) : ℝ) < (3200 * aux1_2) from by linarith only [
                             (show ((20493 * 1) : ℝ) < (12800 * aux1_3) from by linarith only [
                             (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_1.1),
                             (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_3) from
                             (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1)]),
                             (show (aux1_2 : ℝ) = (4 * aux1_3) from @Rules.Scale.Kpower false 625 4 5 rfl)]),
                             (show ((10 * aux1_4) : ℝ) < (7 * 1) from by linarith only [
                             (show ((10 * aux1_5) : ℝ) < (7 * 1) from by linarith only [
                             (show ((10 * (@Rules.L false p.B)) : ℝ) < (7 * 1) from by linarith only [
                             (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                             (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_1.2)]),
                             (show ((@Rules.L false p.B) : ℝ) < (@Rules.L false 2)
                             from @Asym.realNLe (Real.log 2) (Real.log p.B) premise1)]),
                             (show (aux1_5 : ℝ) ≤ (@Rules.L false p.B) from @liftLe false (10 ^ 4) p.B p.B_ge
                             (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                             (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                             (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_6)]))]),
                             (show (aux1_5 : ℝ) = aux1_4 from @Rules.Scale.liftUnit false (10 ^ 4) false 10000 1 aux1_6)]),
                             (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                             (show (aux1_4 : ℝ) = ((4 * aux1_0) + aux1_2) from @Rules.Scale.Kproduct false 10000 4 2 625 rfl
                             rfl)]))) h.log

set_option maxRecDepth 10000 in
theorem bins : Fintype.card p.Bin ≤ Real.exp (step p) := by
  exact p.card_bin_le.trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 := @Rules.log_two_false;
                              let aux1_1 : ℝ := @Rules.L false (@Rules.L false p.B);
                              let aux1_2 : ℝ := @Rules.L false (Real.log p.B ^ 4);
                              let aux1_3 := (@Rules.npowLit false (Real.log p.B) 4 rfl).2;
                              let aux1_4 : ℝ := @Rules.Scale.K false 100000000 1;
                              let aux1_5 : ℝ := @Rules.L false (10 ^ 8);
                              let aux1_6 := @Rules.Scale.nat 10;
                              let aux1_7 := @Rules.Scale.pow 10 8 10 1 aux1_6;
                              let aux1_8 := @Rules.Scale.liftUnit false (10 ^ 8) false 100000000 1 aux1_7;
                              let aux1_9 : ℝ := @Rules.Scale.K false 2 1;
                              let aux1_10 : ℝ := @Rules.Scale.K false 390625 1;
                              let aux1_11 := @Rules.Scale.Kproduct false 100000000 8 2 390625 rfl rfl;
                              let aux1_12 := @Rules.Scale.K2 false;
                              let aux1_13 : ℝ := @Rules.Scale.K false 5 1;
                              let aux1_14 := @Rules.Scale.Kpower false 390625 8 5 rfl;
                              let aux1_15 := @Rules.Scale.enclose false 5 256 594 595 rfl rfl;
                              let aux1_16 := show (((0 : ℝ)) : ℝ) < (10 ^ 8) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 8) : ℝ) = (100000000 * 1) from @Rules.Scale.linear
                                  (10 ^ 8) 1 false 100000000 0 aux1_7)];
                              let aux1_17 := @liftLe false (10 ^ 8) (@Rules.L false p.B) h aux1_16;
                              let aux1_18 := aux1_3.1 (@chainSW ((0 : ℝ)) (10 ^ 8) (@Rules.L false p.B) aux1_16 h);
                              let aux1_19 : ℝ := Real.exp (Real.log p.B ^ 4 / 10);
                              let aux1_20 : ℝ := @Rules.L false aux1_19;
                              let aux1_21 : ℝ := @Rules.L false (p.B ^ 381);
                              let aux1_22 := @Rules.exp_false (Real.log p.B ^ 4 / 10);
                              let aux1_23 : ℝ := Real.log p.B ^ 4 * 10⁻¹;
                              let aux1_24 := @Rules.Scale.right (Real.log p.B ^ 4) 10⁻¹ false 1 10
                                  (@Rules.Scale.inv 10 false 10 1 aux1_6);
                              let aux1_25 := @Rules.Scale.linear aux1_23 (Real.log p.B ^ 4) false 1 9 aux1_24;
                              let aux1_26 : ℝ := @Rules.L false aux1_23;
                              let aux1_27 := show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux1_0.2)];
                              let aux1_28 : ℝ := @Rules.Scale.K false 1 10;
                              let aux1_29 : ℝ := @Rules.Scale.K false 10 1;
                              show False from by linarith only [(show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_0.1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_2 : ℝ) = (4 * aux1_1) from aux1_3.2.1), (show (aux1_5 : ℝ) = aux1_4 from aux1_8),
                                  (show (aux1_4 : ℝ) = ((8 * aux1_9) + aux1_10) from aux1_11),
                                  (show (aux1_9 : ℝ) = (@Rules.L false 2) from aux1_12),
                                  (show (aux1_10 : ℝ) = (8 * aux1_13) from aux1_14),
                                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15.1),
                                  (show (aux1_5 : ℝ) ≤ aux1_1 from aux1_17),
                                  (show (aux1_2 : ℝ) ≤ (aux1_1 + (12 * (@Rules.L false 2)))
                                  from @Rules.compareLe false false false 0 12 (Real.log p.B ^ 4)
                                  (@Rules.L false p.B) aux1_18 (show ((Real.log p.B ^ 4) : ℝ) ≤ (4096 *
                                  (@Rules.L false p.B)) from by linarith only [(show (aux1_20 : ℝ) < aux1_21
                                  from @liftLt false aux1_19 (p.B ^ 381) (@Asym.realNLe (p.B ^ 381) aux1_19 premise1) aux1_22.1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_20 : ℝ) = aux1_23 from aux1_22.2),
                                  (show (aux1_21 : ℝ) = (381 * (@Rules.L false p.B))
                                  from (((@Rules.npowLit false p.B 381 rfl).2).2).1),
                                  (show ((10 * aux1_23) : ℝ) = (Real.log p.B ^ 4) from aux1_25),
                                  (show ((18446744073709551616 * 1) : ℝ) < aux1_23
                                  from @RealTerm.notLe aux1_23 (18446744073709551616 * 1) (@revLe
                                  (@RealTerm.le aux1_23 (18446744073709551616 * 1)) aux1_26 ((@Rules.L false 1) + (64 *
                                  (@Rules.L false 2))) (@Rules.compareLe false false false 0 64 aux1_23 1
                                  (show (((0 : ℝ)) : ℝ) < aux1_23 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (Real.log p.B ^ 4) from aux1_18),
                                  (show ((10 * aux1_23) : ℝ) = (Real.log p.B ^ 4) from aux1_25)]))
                                  (show (((@Rules.L false 1) + (64 * (@Rules.L false 2))) : ℝ) < aux1_26 from by linarith only [
                                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                                  (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_27),
                                  (show ((181723 * 1) : ℝ) < (2560 * aux1_26) from by linarith only [
                                  (show ((1173 * 1) : ℝ) < (16 * aux1_2) from by linarith only [
                                  (show ((1173 * 1) : ℝ) < (64 * aux1_1) from by linarith only [
                                  (show ((1173 * 1) : ℝ) < (64 * aux1_5) from by linarith only [
                                  (show ((1173 * 1) : ℝ) < (64 * aux1_4) from by linarith only [
                                  (show ((69 * 1) : ℝ) < (100 * aux1_9) from by linarith only [
                                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_0.1),
                                  (show (aux1_9 : ℝ) = (@Rules.L false 2) from aux1_12)]),
                                  (show ((20493 * 1) : ℝ) < (1600 * aux1_10) from by linarith only [
                                  (show ((20493 * 1) : ℝ) < (12800 * aux1_13) from by linarith only [
                                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_0.1),
                                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15.1)]),
                                  (show (aux1_10 : ℝ) = (8 * aux1_13) from aux1_14)]),
                                  (show (aux1_4 : ℝ) = ((8 * aux1_9) + aux1_10) from aux1_11)]),
                                  (show (aux1_5 : ℝ) = aux1_4 from aux1_8)]), (show (aux1_5 : ℝ) ≤ aux1_1 from aux1_17)]),
                                  (show (aux1_2 : ℝ) = (4 * aux1_1) from aux1_3.2.1)]),
                                  (show ((-(5957 * 1)) : ℝ) < (2560 * aux1_28) from by linarith only [
                                  (show ((2560 * aux1_29) : ℝ) < (5957 * 1) from by
                                  have normalize0 := (show (aux1_29 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_9) + aux1_13)
                                      from @Rules.Scale.Kproduct false 10 1 2 5 rfl rfl)
                                  simp only [Nat.cast_one] at normalize0
                                  linarith only [(show ((10 * aux1_9) : ℝ) < (7 * 1) from by linarith only [
                                      (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_27),
                                      (show (aux1_9 : ℝ) = (@Rules.L false 2) from aux1_12)]),
                                      (show ((512 * aux1_13) : ℝ) < (833 * 1) from by linarith only [
                                      (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from aux1_27),
                                      (show ((256 * aux1_13) : ℝ) ≤ (595 * (@Rules.L false 2)) from aux1_15.2)]), normalize0]),
                                      (show (aux1_28 : ℝ) = -aux1_29 from @Rules.Scale.Kinv false 10)]),
                                      (show (aux1_26 : ℝ) = (aux1_2 + aux1_28) from
                                      (@Rules.Scale.lift false aux1_23 (Real.log p.B ^ 4) false 1 10 aux1_24 rfl).1 aux1_18)]),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]))])))

theorem fits {d : ℕ} (hd : d ≤ 10 * p.k) : d * step p ≤ p.B ^ 4 := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L false ((↑p.k : ℝ));
      let aux1_1 := @chainSW ((0 : ℝ)) 2 ((↑p.k : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
          (@Rules.Scale.nat 2))]) (@Asym.natLe 2 p.k p.k_ge);
      let aux1_2 := @Rules.Scale.nat 10;
      let aux1_3 := @Rules.Scale.linear (10 ^ 8) 1 false 100000000 0 (@Rules.Scale.pow 10 8 10 1 aux1_2);
      let aux1_4 : ℝ := @Rules.L false ((↑(10 * p.k) : ℝ));
      let aux1_5 : ℝ := @Rules.L false ((↑10 * ↑p.k : ℝ));
      let aux1_6 : ℝ := @Rules.L false (p.B ^ 4);
      let aux1_7 := (@Rules.npowLit false p.B 4 rfl).2;
      let aux1_8 : ℝ := @Rules.L false (Real.log p.B ^ 4);
      let aux1_9 : ℝ := @Rules.L false (@Rules.L false p.B);
      let aux1_10 := (@Rules.npowLit false (Real.log p.B) 4 rfl).2;
      let aux1_11 : ℝ := @Rules.Scale.K false 1 10;
      let aux1_12 : ℝ := @Rules.Scale.K false 10 1;
      let aux1_13 : ℝ := (↑d * (Real.log p.B ^ 4 / 10) : ℝ);
      let aux1_14 : ℝ := @Rules.L false aux1_13;
      let aux1_15 : ℝ := @Rules.L false ((↑d : ℝ));
      let aux1_16 : ℝ := Real.log p.B ^ 4 * 10⁻¹;
      let aux1_17 : ℝ := @Rules.L false aux1_16;
      let aux1_18 := ((((((@Rules.mul_rules false ((↑d : ℝ)) (Real.log p.B ^ 4 / 10)).2).2).2).2).2).2;
      let aux1_19 := @Asym.realNLe aux1_13 (p.B ^ 4) premise1;
      let aux1_20 := @chainWS ((0 : ℝ)) (p.B ^ 4) aux1_13 ((@Rules.powEvenRules p.B 4 (@Rules.powEven 2)).1) aux1_19;
      let aux1_21 := @chainSW ((0 : ℝ)) (10 ^ 8) (@Rules.L false p.B) (show (((0 : ℝ)) : ℝ) < (10 ^ 8) from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((10 ^ 8) : ℝ) = (100000000 * 1) from aux1_3)]) h;
      let aux1_22 := @Rules.Scale.right (Real.log p.B ^ 4) 10⁻¹ false 1 10 (@Rules.Scale.inv 10 false 10 1 aux1_2);
      show False from by linarith only [(show (aux1_0 : ℝ) ≤ (@Rules.L false p.B)
          from @liftLe false ((↑p.k : ℝ)) p.B p.k_le aux1_1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 8) : ℝ) ≤ (@Rules.L false p.B) from h), (show ((10 ^ 8) : ℝ) = (100000000 * 1) from aux1_3),
          (show (aux1_4 : ℝ) = aux1_5 from @Rules.compareEq false ((↑(10 * p.k) : ℝ)) ((↑10 * ↑p.k : ℝ)) (@Rules.nat_mul 10 p.k)),
          (show (aux1_6 : ℝ) = (4 * (@Rules.L false p.B)) from aux1_7.2.1), (show (aux1_8 : ℝ) = (4 * aux1_9) from aux1_10.2.1),
          (show (aux1_11 : ℝ) = -aux1_12 from @Rules.Scale.Kinv false 10), (show (aux1_14 : ℝ) = (aux1_15 + aux1_17)
          from aux1_18.2.2.2.2.1 aux1_20), (show ((65536 * aux1_9) : ℝ) < ((@Rules.L false p.B) + (1048576 * 1))
          from ((@Rules.log_rules false (@Rules.L false p.B)).2).1 (@RealTerm.weaken ((0 : ℝ)) (@Rules.L false p.B) aux1_21)),
          (show (aux1_5 : ℝ) = (aux1_0 + aux1_12) from (@Rules.Scale.lift false ((↑10 * ↑p.k : ℝ)) ((↑p.k : ℝ)) false 10 1
          (@Rules.Scale.left ((↑10 : ℝ)) ((↑p.k : ℝ)) false 10 1 (@Rules.Scale.nat 10)) rfl).1 aux1_1),
          (show (aux1_15 : ℝ) ≤ aux1_4 from @liftLe false ((↑d : ℝ)) ((↑(10 * p.k) : ℝ)) (@Asym.natLe d (10 * p.k) hd)
          (@RealTerm.notLe ((↑d : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le ((↑d : ℝ)) ((0 : ℝ))) aux1_13 ((0 : ℝ)) (@skipGuard
          (@RealTerm.le ((↑d : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux1_16) (@RealTerm.le aux1_13 ((0 : ℝ))) aux1_18.1
          (show (((0 : ℝ)) : ℝ) ≤ aux1_16 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (Real.log p.B ^ 4) from
          (@Rules.powEvenRules (Real.log p.B) 4 (@Rules.powEven 2)).1), (show ((10 * aux1_16) : ℝ) = (Real.log p.B ^ 4)
          from @Rules.Scale.linear aux1_16 (Real.log p.B ^ 4) false 1 9 aux1_22)])) aux1_20))),
          (show (aux1_6 : ℝ) < aux1_14 from @liftLt false (p.B ^ 4) aux1_13 aux1_19 (aux1_7.1
          (@chainSW ((0 : ℝ)) (10 ^ 4) p.B (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((10 ^ 4) : ℝ) = (10000 * 1)
          from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 (@Rules.Scale.pow 10 4 10 1 aux1_2))]) p.B_ge))),
          (show (aux1_17 : ℝ) = (aux1_8 + aux1_11) from (@Rules.Scale.lift false aux1_16
          (Real.log p.B ^ 4) false 1 10 aux1_22 rfl).1 (aux1_10.1 aux1_21))]))

end Room

variable (p)

theorem fee_nonneg (n : ℕ) : 0 ≤ fee p n := by
  have := p.B_pos
  unfold fee
  positivity

private theorem fee_branch_of_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (bound : (c * c + 2) * b ≤ a) (n : ℕ) :
    c * c * (n * (1 / a + 1 / a)) ≤
      n * (1 / b + 1 / b) - (n * (1 / a + 1 / a) + n * (1 / a + 1 / a)) := by
  have h : (c * c + 2) / a ≤ 1 / b := by
    rw [div_le_div_iff₀ ha hb, one_mul]
    exact bound
  rw [le_sub_iff_add_le]
  convert mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * n by positivity) using 1 <;> ring

set_option maxRecDepth 80000 in
theorem fee_branch (n : ℕ) :
    (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n ≤
      fee p n - (fanFee p n + fanFee p n) := by
  have hB : 3 ≤ p.B := le_trans (by norm_num) p.B_ge
  have h1 : 1 ≤ p.B := le_trans (by norm_num) hB
  refine fee_branch_of_bound (a := p.W) (b := p.B ^ 160) (c := Fintype.card p.Bin)
    p.W_pos (pow_pos p.B_pos 160) ?_ n
  have hcard : (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin ≤ p.B ^ 762 := by
    exact (mul_self_le_mul_self (Nat.cast_nonneg _) p.card_bin_le).trans (pow_add p.B 381 381).symm.le
  calc
    _ ≤ p.B ^ 763 * p.B ^ 160 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg p.B_pos.le _)
      calc
        _ ≤ p.B ^ 762 * 3 := by linarith [one_le_pow₀ h1 (n := 762)]
        _ ≤ p.B ^ 763 := by
          rw [pow_succ p.B 762]
          exact mul_le_mul_of_nonneg_left hB (pow_nonneg p.B_pos.le _)
    _ ≤ p.W := by
      rw [← pow_add]
      exact pow_le_pow_right₀ h1 (show 763 + 160 ≤ 5000 by decide)

private theorem fee_total_of_bound {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (bound : 6 * k * b ≤ a) (n : ℕ) :
    k * (3 * (n * (1 / a + 1 / a))) ≤ n / b := by
  have h : 6 * k / a ≤ 1 / b := by
    rw [div_le_div_iff₀ ha hb, one_mul]
    exact bound
  convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n) using 1 <;> ring

set_option maxRecDepth 10000 in
theorem fee_total (n : ℕ) : p.k * (3 * fee p n) ≤ n / p.B ^ 120 := by
  refine fee_total_of_bound (k := p.k) (pow_pos p.B_pos 160) (pow_pos p.B_pos 120) ?_ n
  have hB : 6 ≤ p.B := le_trans (by norm_num) p.B_ge
  have h1 : 1 ≤ p.B := le_trans (by norm_num) hB
  calc
    _ ≤ p.B * p.B * p.B ^ 120 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hB p.k_le (Nat.cast_nonneg _) p.B_pos.le)
        (pow_nonneg p.B_pos.le _)
    _ ≤ p.B ^ 160 := by
      rw [← sq, ← pow_add]
      exact pow_le_pow_right₀ h1 (by decide)

/- Log width allowance of `d` units. -/
def allowance (d : ℕ) : ℝ := d * step p

theorem allowance_nonneg (d : ℕ) : 0 ≤ allowance p d :=
  mul_nonneg (Nat.cast_nonneg _) (step_nonneg _)

theorem allowance_mono : Monotone (allowance p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_nonneg _)

theorem allowance_succ (d : ℕ) : allowance p (d + 1) = allowance p d + step p := by
  simp [allowance, add_mul]

variable {n : ℕ} {E R : Type} [Ring R]

/- Width budget for a paired signal. -/
def Width (x : Sig n E (R × R)) (d : ℕ) : Prop :=
  Narrow x (allowance p d)

namespace Width

variable {p} {x y : Sig n E (R × R)} {a b : ℕ}

theorem mono (hx : Width p x a) (hab : a ≤ b) : Width p x b := by
  have e := allowance_mono p hab
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem start (h : Room p) (hx : Narrow x (Real.log p.B)) : Width p x 1 := by
  have e : Real.log p.B ≤ allowance p 1 := by simpa [allowance] using h.log
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem finish (hx : Width p x (10 * p.k)) : Narrow x (p.k * Real.log p.B ^ 4) := by
  have e : allowance p (10 * p.k) = p.k * Real.log p.B ^ 4 := by
    unfold allowance step
    push_cast
    ring
  rwa [← e]

theorem scramble (hx : Width p x a) (π : E → Equiv.Perm (Fin n)) :
    Width p (scramble π x) a :=
  fun i j => hx ((π j).symm i) j

theorem sub (hx : Width p x a) (hy : Width p y a) (h : Room p) :
    Width p (x - y) (a + 1) := by
  have e := add_le_add_right h.two (allowance p a)
  intro i j
  rw [allowance_succ]
  exact ⟨((hx i j).1.sub_same (hy i j).1).mono e,
    ((hx i j).2.sub_same (hy i j).2).mono e⟩

theorem mul (hx : Width p x a) (hy : Width p y b) :
    Width p (x * y) (a + b) := by
  have e : allowance p (a + b) = allowance p a + allowance p b := by simp [allowance, add_mul]
  intro i j
  rw [e]
  exact ⟨(hx i j).1.mul (hy i j).1, (hx i j).2.mul (hy i j).2⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → Sig n E (R × R)}
    (hf : ∀ k ∈ s, Width p (f k) a) (hs : s.card ≤ Real.exp (step p)) :
    Width p (∑ k ∈ s, f k) (a + 1) := by
  intro i j
  simp only [allowance_succ, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  exact ⟨.sum_of_card (fun k hk => (hf k hk i j).1) hs,
    .sum_of_card (fun k hk => (hf k hk i j).2) hs⟩

end Width
end

open Birth

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/- ### Split rules on vectors -/

abbrev Duo (K : Type) [Field K] := 𝓞 K × 𝓞 K

abbrev Vec (K : Type) [Field K] (n : ℕ) := Fin n → Duo K

/- Unpack a packet. -/
def packet {I : Type} (y : E → I → Vec K n) (i : I) : Sig n E (Duo K) :=
  fun l e => y e i l

def vec₁ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).1 l
def vec₂ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).2 l

def pull (f : Hom S T) (x : Sig n S.E (Duo K)) : Sig n T.E (Duo K) := fun l => x l ∘ f

structure Packets (W : Walls p) (S : State) (U : Cell) (x : Sig n S.E (Duo K))
    (d : ℕ) (y : S.E → p.Bin → Vec K n) : Prop where
  total : ∑ i, packet y i = x
  held (i) : Held S.view (U ⊔ W.poly i) (packet y i)
  width (i) : Width p (packet y i) d

/- The two split rules with a common geometry. -/
structure Toolkit (K : Type) [Field K] (W : Walls p) : Prop where
  room : Room p
  fan {S : State} {U n x d} : Held S.view U x → Width p x d → d ≤ 10 * p.k →
    Can S (fanFee p n) fun T f (y : T.E → p.Bin → Vec K n) =>
      Packets W T U (pull f x) (d + 1) y
  gap {S : State} {n x d} : Held S.view p.Kcom x → Width p x d → d ≤ 10 * p.k →
    Can S (fee p n) fun T f (y : T.E → Vec K n × Vec K n) =>
      Gap p T.view (pull f x) (vec₁ y) (vec₂ y) ∧
        Width p (vec₁ y) (d + 1) ∧ Width p (vec₂ y) (d + 1)

set_option maxRecDepth 80000 in
theorem toolkit [NumberField K] (hr : Room p)
    (hf : Fan.Splitting K p.W) (hg : Fan.Splitting K p.B) :
    ∃ W : Walls p, Toolkit K W := by
  have hc : p.count ≤ p.W := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (↑(Fintype.card p.Bin) : ℝ);
                              let aux1_1 : ℝ := @Rules.L true aux1_0;
                              let aux1_2 : ℝ := @Rules.L true (p.B ^ 381);
                              let aux1_3 : ℝ := (↑(p.count + 3) : ℝ);
                              let aux1_4 := @Asym.realNLe ((↑p.count : ℝ)) (p.B ^ 5000) premise1;
                              let aux1_5 := @chainWS ((0 : ℝ)) (p.B ^ 5000) ((↑p.count : ℝ)) ((@Rules.powEvenRules p.B 5000
                                  (@Rules.powEven 2500)).1) aux1_4;
                              let aux1_6 := @Rules.Scale.linear ((↑3 : ℝ)) 1 false 3 0 (@Rules.Scale.nat 3);
                              let aux1_7 := @Rules.nat_add p.count 3;
                              let aux1_8 := @Asym.natEq (Fintype.card p.Bin) (p.count + 3) (Params.card_bin p);
                              let aux1_9 : ℝ := @Rules.L true aux1_3;
                              let aux1_10 : ℝ := @Rules.L true (p.B ^ 5000);
                              let aux1_11 := (@Rules.npowLit true p.B 5000 rfl).2;
                              let aux1_12 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_13 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_14 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_15 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_16 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_17 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_18 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_14)];
                              let aux1_19 : ℝ := @Rules.L true ((↑p.count : ℝ));
                              show False from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_2
                                  from @liftLe true aux1_0 (p.B ^ 381) (Params.card_bin_le p)
                                  (@chainSW ((0 : ℝ)) aux1_3 aux1_0 (show (((0 : ℝ)) : ℝ) < aux1_3 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < ((↑p.count : ℝ)) from aux1_5),
                                  (show (((0 : ℝ)) : ℝ) ≤ ((↑3 : ℝ)) from @RealTerm.weaken ((0 : ℝ)) ((↑3 : ℝ))
                                  (show (((0 : ℝ)) : ℝ) < ((↑3 : ℝ)) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (((↑3 : ℝ)) : ℝ) = (3 * 1) from aux1_6)])),
                                  (show (aux1_3 : ℝ) = (((↑p.count : ℝ)) + ((↑3 : ℝ))) from aux1_7)])
                                  (@RealTerm.eqGe aux1_0 aux1_3 aux1_8))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_1 : ℝ) = aux1_9 from @Rules.compareEq true aux1_0 aux1_3 aux1_8),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_2 : ℝ) = (381 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 381 rfl).2).2).1),
                                  (show (aux1_10 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_11.2.1),
                                  (show (aux1_13 : ℝ) = aux1_12 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_14),
                                  (show (aux1_12 : ℝ) = ((4 * aux1_15) + aux1_16)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_15 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_16 : ℝ) = (4 * aux1_17) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_17) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_13 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_18),
                                  (show (aux1_10 : ℝ) < aux1_19 from @liftLt true (p.B ^ 5000) ((↑p.count : ℝ)) aux1_4 (aux1_11.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_18 p.B_ge))),
                                  (show (aux1_19 : ℝ) ≤ aux1_9 from @Rules.compareLe true false false 0 0
                                  ((↑p.count : ℝ)) aux1_3 aux1_5 (show (((↑p.count : ℝ)) : ℝ) ≤ aux1_3 from by linarith only [
                                  (show (aux1_3 : ℝ) = (((↑p.count : ℝ)) + ((↑3 : ℝ))) from aux1_7),
                                  (show ((-((↑3 : ℝ))) : ℝ) ≤ ((0 : ℝ)) from by linarith only [
                                  (show ((3 * 1) : ℝ) ≤ ((↑3 : ℝ)) from @RealTerm.eqGe ((↑3 : ℝ)) (3 * 1) aux1_6),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))]))
  obtain ⟨wall, hwall, split⟩ := hf.split p.fan hc
  refine ⟨⟨wall, hwall⟩, hr, ?_, ?_⟩
  · intro S U n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.W := (hr.fits hd).trans (by exact (Classical.byContradiction
        (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 5000);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 4);
                              let aux1_2 := (@Rules.npowLit true p.B 5000 rfl).2;
                              let aux1_3 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_4 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_3)];
                              let aux1_5 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_6 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_7 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_8 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_9 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                                  from @liftLt true (p.B ^ 5000) (p.B ^ 4) (@Asym.realNLe (p.B ^ 4) (p.B ^ 5000) premise1)
                                  (aux1_2.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_4 p.B_ge))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_0 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_2.2.1),
                                  (show (aux1_1 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
                                  (show (aux1_6 : ℝ) = aux1_5 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_3),
                                  (show (aux1_5 : ℝ) = ((4 * aux1_7) + aux1_8)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_7 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_8 : ℝ) = (4 * aux1_9) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_9) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_6 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_4)])))
    have inc : allowance p d + 10000 * Real.log p.W ^ 2 ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.fan _
    -- Fan split both components lane by lane.
    have pair (i) :=
      (split S U (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (split S U (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fanFee, mul_add])).map
      (fun _ z j i => ((z i).1 j, (z i).2 j)) ?_
    intro T f z hz
    constructor
    · funext i e
      simp only [Finset.sum_apply]
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact (hz i).1.1 e
      · rw [Prod.snd_sum]
        exact (hz i).2.1 e
    · exact fun j i => ((hz i).1.2.1 j).pair ((hz i).2.2.1 j)
    · exact fun j i e => ⟨((hz i).1.2.2 e j).mono inc, ((hz i).2.2.2 e j).mono inc⟩
  · intro S n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.B ^ 4 := hr.fits hd
    have inc : allowance p d + 1000 * Real.log p.B ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.gap _
    -- Likewise for a gap split.
    have pair (i) :=
      (hg.gap S p.Kcom (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (hg.gap S p.Kcom (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fee, mul_add])).map
      (fun _ z => (fun i => ((z i).1.1, (z i).2.1), fun i => ((z i).1.2, (z i).2.2))) ?_
    intro T f z hz
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · funext i e
      exact Prod.ext ((hz i).1.1 e) ((hz i).2.1 e)
    · exact fun i => (hz i).1.2.1.pair (hz i).2.2.1
    · exact fun i => (hz i).1.2.2.1.pair (hz i).2.2.2.1
    · exact fun i e => ⟨((hz i).1.2.2.2.1 e).mono inc, ((hz i).2.2.2.2.1 e).mono inc⟩
    · exact fun i e => ⟨((hz i).1.2.2.2.2 e).mono inc, ((hz i).2.2.2.2.2 e).mono inc⟩

/- ### One branch -/

variable {W : Walls p} {d : ℕ}

/- Width bound used for the final fork, but we meet it even at earlier stages. -/
def target (p : Params q) : ℝ := p.k * Real.log p.B ^ 4

/- A sum over bins adds one unit of log width. -/
theorem Room.sum (h : Room p) {s : Finset p.Bin} {x : p.Bin → Sig n E (Duo K)}
    (hx : ∀ i, Width p (x i) d) :
    Width p (∑ i ∈ s, x i) (d + 1) :=
  .sum (fun i _ => hx i)
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h.bins)

/- One fee suffices to reach the filtered output of a branch.
At stage `d+1`, inputs have widths at most `2` and `10d`, in step units.
The factor packets have widths `3` and `10d+1`, the packets of
their product `10d+5`, and the branch output `10d+8`. -/
theorem Toolkit.branch (tk : Toolkit K W) (hd : d < p.k)
    {X Y : Sig n S.E (Duo K)} {U : Cell} (hU : p.Kcom ≤ U)
    (hX : Held S.view U X) (hY : Held S.view p.Kup Y)
    (wX : Width p X 2) (wY : Width p Y (10 * d)) :
    Can S (fee p n) fun T f (z : T.E → Vec K n) =>
      Width p (Function.swap z) (10 * d + 8) ∧
      ∃ b : Branch p n T.E (Duo K),
        b.Valid T.view W U (pull f X) (pull f Y) ∧
        b.out (d + 1) = Function.swap z ∧ BranchNarrow b (target p) := by
  -- Split the factors.
  refine ((tk.fan hX wX (by omega)).prod (tk.fan hY wY (by omega))).thenDo ?_
  intro T f xy hxy
  obtain ⟨hx, hy⟩ := hxy T (.id T)
  -- Split each product.
  have prod (ij : p.Bin × p.Bin) := tk.fan
    (((hx.held ij.1).mono (hU.trans le_sup_left)).mul
      ((hy.held ij.2).mono (p.Kcom_le_Kup.trans le_sup_left)))
    (((hx.width ij.1).mul (hy.width ij.2)).mono
      (show _ ≤ 10 * d + 4 by omega))
    (by omega)
  -- Assemble the branch; return the retained sum.
  refine ((Can.pi prod).mono ?_).map
    (fun _ w => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, w (i, j) l) ?_
  · simpa using fee_branch p n
  intro T' g z hz
  obtain ⟨hx', hy'⟩ := hxy T' g
  let b : Branch p n T'.E (Duo K) :=
    ⟨packet (fun e => (xy (g e)).1), packet (fun e => (xy (g e)).2),
      fun i j => packet (fun e => z e (i, j))⟩
  have v : b.Valid T'.view W U (pull (f.trans g) X) (pull (f.trans g) Y) :=
    ⟨hx'.total, hy'.total, fun i j => (hz (i, j)).total,
      hx'.held, hy'.held, fun i j => (hz (i, j)).held⟩
  have out : b.out (d + 1) = Function.swap
      (fun e => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, z e (i, j) l) := by
    funext k e
    simp [b, Branch.out, packet, Function.swap]
  refine ⟨?_, b, v, out, ?_, ?_⟩
  · rw [← out, Branch.out]
    exact tk.room.sum fun i => tk.room.sum fun j => tk.room.sum (hz (i, j)).width
  · exact fun i => ((hx'.width i).mono (by omega)).finish
  · exact fun j => ((hy'.width j).mono (by omega)).finish

/- ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states. -/

/- Setup seen in an extension. -/
def later (s : Setup p S.view n (Duo K)) (f : Hom S T) : Setup p T.view n (Duo K) :=
  ⟨s.walls, s.ctrl ∘ f, pull f s.Y, s.hctrl.pull f.map, fun i => (s.hY i).pull f.map⟩

def CanRun (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n)) fun T f (av : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ av) 2 ∧ Width p (vec₂ av) (10 * d) ∧
      ∃ u, Run (later s f) u (vec₁ av) d (vec₂ av)

def CanEnd (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n) + 2 * fee p n) fun T f (ar : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ ar) 2 ∧ Width p (vec₂ ar) (10 * d + 9) ∧
      ∃ (u v : Sig n T.E (Duo K)) (b : Fork p n T.E (Duo K)),
        Run (later s f) u (vec₁ ar) d v ∧ b.Valid (later s f) (vec₁ ar) v ∧
        b.raw (later s f).ctrl (d + 1) = vec₂ ar ∧
        BranchNarrow b.fst (target p) ∧ BranchNarrow b.snd (target p)

namespace Toolkit
variable {s : Setup p S.view n (Duo K)}

theorem start (tk : Toolkit K s.walls) (w : Width p s.Y 1) :
    CanRun s 1 := by
  refine ((tk.gap s.held_b (w.scramble _) (by have := p.k_pos; omega)).mono ?_).map
    (fun _ z => (z.2, z.1)) ?_
  · push_cast
    linarith [fee_nonneg p n]
  · rintro T f z ⟨hz, w₁, w₂⟩
    exact ⟨w₂, w₁.mono (by decide), _, .start hz⟩

theorem fork (tk : Toolkit K s.walls) (w : Width p s.Y 1) (hd : d < p.k)
    (h : CanRun s d) : CanEnd s d := by
  refine Can.bind h (2 * fee p n) le_rfl ?_
  intro T f av hav
  obtain ⟨wa, wv, _, hr⟩ := hav T (.id T)
  let t := later s f
  have wy : Width p t.Y 1 := fun i e => w i (f e)
  have hc : T.center.HoldsOn p.Kup t.ctrl⁻¹ :=
    fun z hz => t.hctrl_inv z (p.Kup_le_S hz)
  -- Run both branches, and compute the difference.
  have first := tk.branch hd p.Kcom_le_Kin t.hY
    (hr.held.scramble hc) (wy.mono (by decide)) (wv.scramble _)
  have second := tk.branch hd p.Kcom_le_Kdown hr.initial.held_down hr.held wa wv
  rw [two_mul]
  refine (first.prod second).map
    (fun e z => ((av e).1, fun i => z.1 ((t.ctrl e).symm i) - z.2 i)) ?_
  rintro U g z ⟨⟨w₁, b₁, h₁, e₁, n₁⟩, w₂, b₂, h₂, e₂, n₂⟩
  obtain ⟨wa', -, u, hr'⟩ := hav U g
  let π := (later s (f.trans g)).ctrl
  refine ⟨wa', (w₁.scramble π).sub w₂ tk.room, u, _, ⟨b₁, b₂⟩, hr', ⟨h₁, h₂⟩, ?_, n₁, n₂⟩
  change scramble π (b₁.out _) - b₂.out _ = _
  rw [e₁, e₂]
  rfl

theorem split_raw (tk : Toolkit K s.walls) (hd : d < p.k)
    (h : CanEnd s d) : CanRun s (d + 1) := by
  refine Can.bind h (fee p n) (by push_cast; exact le_of_eq (by ring)) ?_
  intro T f ar har
  obtain ⟨-, wr, _, _, _, -, hb, e, -⟩ := har T (.id T)
  have held : Held T.view p.Kcom (vec₂ ar) := e ▸ hb.held_raw (d + 1)
  refine (tk.gap held wr (by omega)).map (fun t z => ((ar t).1, z.1)) ?_
  rintro U g z ⟨hz, w, -⟩
  obtain ⟨wa, -, u, v, b, hr, hb', e', -⟩ := har U g
  refine ⟨wa, w.mono (by omega), u, .step (a' := vec₂ z) hr hb' ?_⟩
  rw [e']
  exact hz

theorem run (tk : Toolkit K s.walls) (w : Width p s.Y 1) (ld : 1 ≤ d) (hd : d ≤ p.k) :
    CanRun s d := by
  induction d, ld using Nat.le_induction with
  | base => exact tk.start w
  | succ d _ ih => exact tk.split_raw hd (tk.fork w hd (ih (by omega)))

end Toolkit
end Build

open Build Birth

/- For large pulse scale (depending on the number field only),
we build a pulse on top of any state with the required input data. -/
set_option maxRecDepth 80000 in
theorem construct (split : Fan.SplittingThm) : Construction := by
  intro K _ _
  obtain ⟨C, splitK⟩ := split K
  refine ⟨max C (Real.exp (10 ^ 8)), ?_⟩
  intro q p hp n S ctrl Y hc hy wy
  have hr : Room p := (Real.le_log_iff_exp_le p.B_pos).mpr ((le_max_right ..).trans hp)
  have hB : C ≤ p.B := (le_max_left ..).trans hp
  have hW : C ≤ p.W := hB.trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 5000);
                              let aux1_1 := (@Rules.npowLit true p.B 5000 rfl).2;
                              let aux1_2 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_3 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_2)];
                              let aux1_4 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_5 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_6 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_7 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_8 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) <
                                  (@Rules.L true p.B) from @liftLt true (p.B ^ 5000) p.B
                                  (@Asym.realNLe p.B (p.B ^ 5000) premise1) (aux1_1.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_3 p.B_ge))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_0 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_1.2.1),
                                  (show (aux1_5 : ℝ) = aux1_4 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_2),
                                  (show (aux1_4 : ℝ) = ((4 * aux1_6) + aux1_7)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_6 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_7 : ℝ) = (4 * aux1_8) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_8) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_5 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_3)])))
  obtain ⟨W, tk⟩ := toolkit hr (splitK _ hW) (splitK _ hB)
  let s : Setup p S.view n (Duo K) := ⟨W, ctrl, Y, hc, hy⟩
  have w : Width p s.Y 1 := .start hr wy
  let d := p.k - 1
  have hk := p.k_ge
  have hd : d < p.k := by omega
  have de : d + 1 = p.k := by omega
  -- Through degree k−1; then a final multiplication.
  have run : CanRun s d := Toolkit.run tk w (by omega) hd.le
  have ending : CanEnd s d := Toolkit.fork tk w hd run
  obtain ⟨T, f, hf, ar, har⟩ := ending
  obtain ⟨-, wr, u, v, b, run', hb, e, n₁, n₂⟩ := har T (.id T)
  refine ⟨T, f, hf.mono ?_, later s f, rfl, rfl, b, ⟨u, _, v, run', hb⟩, ?_, n₁, n₂⟩
  · refine le_trans ?_ (fee_total p n)
    rw [← de]
    push_cast
    linarith only [fee_nonneg p n]
  · rw [de] at e
    rw [← e] at wr
    exact (wr.mono (by omega)).finish

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Localize.lean (part 1) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/- Fan with one middle sector. -/
def fan (I : ClockSector) : Fan 1 where
  x := EuclideanSpace.single 0 1
  y := EuclideanSpace.single 1 1
  x_ne_zero := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 1) h
  cut := ![I.lo, I.hi]
  mono i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [I.sep.le]

theorem mem_inside_fan_mid {I : ClockSector} {p : Plane} :
    p ∈ I.fan.inside (.mid 0) ↔ I.interior p := by
  by_cases h : 0 < p 0
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h,
      lt_div_iff₀ h, div_lt_iff₀ h]
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

/- ## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor

variable {q M : ℝ} {Ix Iy Iw : ClockSector}

theorem gap (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {a : ℝ} (ha : a ∈ Set.Icc Iw.lo Iw.hi) :
    500 ≤ M ^ 2 * (Iy.lo - a) := by
  have mp : 0 < M := by linarith
  have gp : 0 < Iy.lo - Ix.hi := lt_of_lt_of_le (by positivity) t.mg
  have h : (1 / (2 * q)) * (Iy.lo - Ix.hi) ≤ Iy.lo - a := by
    linarith [(div_le_iff₀ gp).mp (t.fw a ha).2]
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (1 * M⁻¹);
      let aux1_1 : ℝ := @Rules.L true (Iy.lo - Ix.hi);
      let aux1_2 := @Rules.inv_rules true M;
      let aux1_3 := @chainSW ((0 : ℝ)) 1 q @Rules.one_rule hq;
      let aux1_4 := @Rules.Scale.left 1000 q false 1000 1 (@Rules.Scale.nat 1000);
      let aux1_5 := show (((0 : ℝ)) : ℝ) < (1000 * q) from by linarith only [(show (((0 : ℝ)) : ℝ) < q from aux1_3),
          (show ((1000 * q) : ℝ) = (1000 * q) from @Rules.Scale.linear (1000 * q) q false 1000 0 aux1_4)];
      let aux1_6 := @chainSW ((0 : ℝ)) (1000 * q) M aux1_5 hM;
      let aux1_7 := @Rules.Scale.linear (1 * M⁻¹) M⁻¹ false 1 0 (@Rules.Scale.left 1 M⁻¹ false 1 1 @Rules.Scale.one);
      let aux1_8 := @chainSW ((0 : ℝ)) M⁻¹ (1 * M⁻¹) (aux1_2.2.1 aux1_6) (@RealTerm.eqGe (1 * M⁻¹) M⁻¹ aux1_7);
      let aux1_9 : ℝ := @Rules.L true ((2 * q)⁻¹);
      let aux1_10 : ℝ := @Rules.L true (1 * (2 * q)⁻¹);
      let aux1_11 := @Rules.Scale.linear (1 * (2 * q)⁻¹) ((2 * q)⁻¹) false 1 0
          (@Rules.Scale.left 1 ((2 * q)⁻¹) false 1 1 @Rules.Scale.one);
      let aux1_12 : ℝ := @Rules.L true (M ^ 2);
      let aux1_13 := (@Rules.npowLit true M 2 rfl).2;
      let aux1_14 : ℝ := @Rules.L true (2 * q);
      let aux1_15 := @Rules.inv_rules true (2 * q);
      let aux1_16 : ℝ := @Rules.Scale.K true 500 1;
      let aux1_17 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_18 : ℝ := @Rules.Scale.K true 125 1;
      let aux1_19 : ℝ := @Rules.Scale.K true 1000 1;
      let aux1_20 : ℝ := @Rules.L true (1000 * q);
      let aux1_21 := @Rules.Scale.left 2 q false 2 1 (@Rules.Scale.nat 2);
      let aux1_22 : ℝ := 1 / (2 * q) * (Iy.lo - Ix.hi);
      let aux1_23 : ℝ := @Rules.L true aux1_22;
      let aux1_24 : ℝ := @Rules.L true (Iy.lo - a);
      let aux1_25 := @Rules.mul_rules true (1 / (2 * q)) (Iy.lo - Ix.hi);
      let aux1_26 := aux1_25.1 (@chainSW ((0 : ℝ)) ((2 * q)⁻¹) (1 * (2 * q)⁻¹) (aux1_15.2.1
          (show (((0 : ℝ)) : ℝ) < (2 * q) from by linarith only [(show (((0 : ℝ)) : ℝ) < q from aux1_3),
          (show ((2 * q) : ℝ) = (2 * q) from @Rules.Scale.linear (2 * q) q false 2 0 aux1_21)]))
          (@RealTerm.eqGe (1 * (2 * q)⁻¹) ((2 * q)⁻¹) aux1_11)) (@chainSW ((0 : ℝ)) (1 * M⁻¹) (Iy.lo - Ix.hi) aux1_8 t.mg);
      let aux1_27 : ℝ := M ^ 2 * (Iy.lo - a);
      let aux1_28 : ℝ := @Rules.L true aux1_27;
      let aux1_29 := @Rules.mul_rules true (M ^ 2) (Iy.lo - a);
      let aux1_30 := aux1_29.1 (aux1_13.1 aux1_6) (@chainSW ((0 : ℝ)) aux1_22 (Iy.lo - a) aux1_26 h);
      show False from by linarith only [(show (aux1_0 : ℝ) ≤ aux1_1 from @liftLe true (1 * M⁻¹) (Iy.lo - Ix.hi) t.mg aux1_8),
          (show (aux1_0 : ℝ) = (@Rules.L true M⁻¹) from @Rules.compareEq true (1 * M⁻¹) M⁻¹ aux1_7),
          (show (aux1_10 : ℝ) = aux1_9 from @Rules.compareEq true (1 * (2 * q)⁻¹) ((2 * q)⁻¹) aux1_11),
          (show ((@Rules.L true M⁻¹) : ℝ) = (-(@Rules.L true M)) from aux1_2.1),
          (show (aux1_12 : ℝ) = (2 * (@Rules.L true M)) from aux1_13.2.1), (show (aux1_9 : ℝ) = (-aux1_14) from aux1_15.1),
          (show ((@Rules.L true 500) : ℝ) = aux1_16 from @Rules.Scale.liftUnit true 500 false 500 1 (@Rules.Scale.nat 500)),
          (show (aux1_19 : ℝ) = ((3 * aux1_17) + aux1_18) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
          (show (aux1_16 : ℝ) = ((2 * aux1_17) + aux1_18) from @Rules.Scale.Kproduct true 500 2 2 125 rfl rfl),
          (show (aux1_20 : ℝ) ≤ (@Rules.L true M) from @liftLe true (1000 * q) M hM aux1_5),
          (show (aux1_14 : ℝ) = ((@Rules.L true q) + aux1_17) from (@Rules.Scale.lift true
          (2 * q) q false 2 1 aux1_21 rfl).1 aux1_3), (show (aux1_20 : ℝ) = ((@Rules.L true q) + aux1_19) from
          (@Rules.Scale.lift true (1000 * q) q false 1000 1 aux1_4 rfl).1 aux1_3),
          (show (aux1_23 : ℝ) ≤ aux1_24 from @liftLe true aux1_22 (Iy.lo - a) h aux1_26),
          (show (aux1_23 : ℝ) = (aux1_10 + aux1_1) from aux1_25.2.2.2.2.2.2.2.2.2.2.1 aux1_26),
          (show (aux1_28 : ℝ) < (@Rules.L true 500) from @liftLt true aux1_27 500 (@Asym.realNLe 500 aux1_27 premise1) aux1_30),
          (show (aux1_28 : ℝ) = (aux1_12 + aux1_24) from aux1_29.2.2.2.2.2.2.2.2.2.2.1 aux1_30)]))

theorem small (h : Iy.MBound M) (hm : 1000 ≤ M) (A : Plane) :
    M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 * (M ^ 10 * ‖A‖) := by
  have ha (i : Fin 2) : |A i| ≤ ‖A‖ := by
    simpa using PiLp.norm_apply_le A i
  have hy : |Iy.lo| ≤ M := abs_le.mpr ⟨h.1, Iy.sep.le.trans h.2⟩
  exact (Classical.byContradiction (fun premise1 => @splitGuard (M ^ 2 * (Iy.lo * A.ofLp 0 - A.ofLp 1)) (2 * (M ^ 2 *
      (Iy.lo * A.ofLp 0))) (fun premise2 => @splitGuard ((0 : ℝ)) Iy.lo (fun premise3
      => let aux3_0 : ℝ := @Rules.L true (2 * (M ^ 10 * ‖A‖));
      let aux3_1 : ℝ := M ^ 2 * (Iy.lo * A.ofLp 0 - A.ofLp 1);
      let aux3_2 : ℝ := @Rules.L true aux3_1;
      let aux3_3 := @Asym.realNLe aux3_1 (2 * (M ^ 10 * ‖A‖)) premise1;
      let aux3_4 := @Rules.mul_rules true (M ^ 10) ‖A‖;
      let aux3_5 := (@Rules.npowLit true M 10 rfl).2;
      let aux3_6 := @Rules.Scale.nat 1000;
      let aux3_7 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux3_6)];
      let aux3_8 := (((((@Rules.mul_rules true Iy.lo (A.ofLp 0)).2).2).2).2).2;
      let aux3_9 : ℝ := M ^ 2 * (Iy.lo * A.ofLp 0);
      let aux3_10 := (((((@Rules.mul_rules true (M ^ 2) (Iy.lo * A.ofLp 0)).2).2).2).2).2;
      let aux3_11 := @Rules.Scale.left 2 (M ^ 10 * ‖A‖) false 2 1 (@Rules.Scale.nat 2);
      let aux3_12 := @Rules.Scale.linear (2 * (M ^ 10 * ‖A‖)) (M ^ 10 * ‖A‖) false 2 0 aux3_11;
      let aux3_13 := @chainWS ((0 : ℝ)) (2 * (M ^ 10 * ‖A‖)) aux3_1 (show (((0 : ℝ)) : ℝ) ≤ (2 * (M ^ 10 * ‖A‖))
          from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (M ^ 10 * ‖A‖) from aux3_4.2.2.2.2.1 ((@Rules.powEvenRules M 10
          (@Rules.powEven 5)).1) (norm_nonneg A)), (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) = (2 * (M ^ 10 * ‖A‖)) from aux3_12)]) aux3_3;
      let aux3_14 := show (((0 : ℝ)) : ℝ) < aux3_9 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_1 from aux3_13),
          (show (aux3_1 : ℝ) ≤ (2 * aux3_9) from premise2)];
      let aux3_15 := (@Rules.abs_rules true (A.ofLp 0)).2;
      let aux3_16 := @chainSW ((0 : ℝ)) (A.ofLp 0) (|A.ofLp 0|) (@RealTerm.notLe (A.ofLp 0) ((0 : ℝ)) (@revLe
          (@RealTerm.le (A.ofLp 0) ((0 : ℝ))) (Iy.lo * A.ofLp 0) ((0 : ℝ)) (aux3_8.1 premise3)
          (@RealTerm.notLe (Iy.lo * A.ofLp 0) ((0 : ℝ)) (@revLe (@RealTerm.le (Iy.lo * A.ofLp 0) ((0 : ℝ))) aux3_9 ((0 : ℝ))
          (aux3_10.1 ((@Rules.powEvenRules M 2 (@Rules.powEven 1)).1)) aux3_14)))) aux3_15.1;
      let aux3_17 := aux3_4.1 (aux3_5.1 (@chainSW ((0 : ℝ)) 1000 M aux3_7 hm)) (@chainSW ((0 : ℝ)) (|A.ofLp 0|) ‖A‖ aux3_16 (ha 0));
      let aux3_18 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux3_19 : ℝ := @Rules.L true Iy.lo;
      let aux3_20 : ℝ := @Rules.L true |Iy.lo|;
      let aux3_21 := @Rules.abs_rules true Iy.lo;
      let aux3_22 : ℝ := @Rules.L true (A.ofLp 0);
      let aux3_23 : ℝ := @Rules.L true (|A.ofLp 0|);
      let aux3_24 : ℝ := @Rules.L true (M ^ 2);
      let aux3_25 : ℝ := @Rules.L true (M ^ 10);
      let aux3_26 : ℝ := @Rules.Scale.K true 1000 1;
      let aux3_27 := @Rules.Scale.liftUnit true 1000 false 1000 1 aux3_6;
      let aux3_28 : ℝ := @Rules.Scale.K true 2 1;
      let aux3_29 : ℝ := @Rules.Scale.K true 125 1;
      let aux3_30 := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
      let aux3_31 := @Rules.Scale.K2 true;
      let aux3_32 : ℝ := @Rules.Scale.K true 5 1;
      let aux3_33 := @Rules.Scale.Kpower true 125 3 5 rfl;
      let aux3_34 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux3_35 := @liftLe true 1000 M hm aux3_7;
      let aux3_36 := @chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe (@Rules.L true 2) 1 aux3_18);
      let aux3_37 : ℝ := @Rules.L true aux3_9;
      let aux3_38 : ℝ := @Rules.L true (Iy.lo * A.ofLp 0);
      let aux3_39 : ℝ := @Rules.L true (M ^ 10 * ‖A‖);
      show False from by
          have normalize0 := (show (aux3_2 : ℝ) ≤ (aux3_37 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux3_1 aux3_9 aux3_13 premise2)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux3_0 : ℝ) < aux3_2 from @liftLt true (2 * (M ^ 10 * ‖A‖)) aux3_1 aux3_3
              (show (((0 : ℝ)) : ℝ) < (2 * (M ^ 10 * ‖A‖)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (M ^ 10 * ‖A‖) from aux3_17), (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) = (2 * (M ^ 10 * ‖A‖))
              from aux3_12)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux3_18),
              (show (aux3_20 : ℝ) = aux3_19 from aux3_21.2.2.2.2.2), (show (aux3_23 : ℝ) = aux3_22 from aux3_15.2.2.2.2),
              (show (aux3_24 : ℝ) = (2 * (@Rules.L true M)) from (((@Rules.npowLit true M 2 rfl).2).2).1),
              (show (aux3_25 : ℝ) = (10 * (@Rules.L true M)) from aux3_5.2.1),
              (show ((@Rules.L true 1000) : ℝ) = aux3_26 from aux3_27), (show (aux3_26 : ℝ) = ((3 * aux3_28) + aux3_29)
              from aux3_30), (show (aux3_28 : ℝ) = (@Rules.L true 2) from aux3_31),
              (show (aux3_29 : ℝ) = (3 * aux3_32) from aux3_33), (show ((594 *
              (@Rules.L true 2)) : ℝ) ≤ (256 * aux3_32) from aux3_34), (show ((@Rules.L true 1000) : ℝ) ≤
              (@Rules.L true M) from aux3_35), (show (aux3_20 : ℝ) ≤ (@Rules.L true M)
              from @Rules.weak_le true |Iy.lo| M hy aux3_21.1 (@RealTerm.weaken ((0 : ℝ)) (@Rules.L true M) (@chainSW ((0 : ℝ))
              (@Rules.L true 1000) (@Rules.L true M) (@chainSW ((0 : ℝ)) aux3_26 (@Rules.L true 1000)
              (show (((0 : ℝ)) : ℝ) < aux3_26 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_28 from @chainSW ((0 : ℝ))
              (@Rules.L true 2) aux3_28 aux3_36 (@RealTerm.eqGe aux3_28 (@Rules.L true 2) aux3_31)),
              (show (((0 : ℝ)) : ℝ) ≤ aux3_29 from @RealTerm.weaken ((0 : ℝ)) aux3_29
              (show (((0 : ℝ)) : ℝ) < aux3_29 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_32 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (@Rules.L true 2) from aux3_36), (show ((594 *
              (@Rules.L true 2)) : ℝ) ≤ (256 * aux3_32) from aux3_34)]), (show (aux3_29 : ℝ) = (3 * aux3_32) from aux3_33)])),
              (show (aux3_26 : ℝ) = ((3 * aux3_28) + aux3_29) from aux3_30)]) (@RealTerm.eqGe
              (@Rules.L true 1000) aux3_26 aux3_27)) aux3_35))), (show (aux3_37 : ℝ) = (aux3_24 + aux3_38)
              from aux3_10.2.2.2.2.2.1 aux3_14), normalize0, (show (aux3_38 : ℝ) = (aux3_19 + aux3_22) from aux3_8.2.2.2.2.2.1
              (@RealTerm.notLe (Iy.lo * A.ofLp 0) ((0 : ℝ)) (@revLe (@RealTerm.le (Iy.lo * A.ofLp 0) ((0 : ℝ))) aux3_9 ((0 : ℝ))
              (aux3_10.1 ((@Rules.powEvenRules M 2 (@Rules.powEven 1)).1)) aux3_14))),
              (show (aux3_23 : ℝ) ≤ (@Rules.L true ‖A‖) from @liftLe true (|A.ofLp 0|) ‖A‖ (ha 0) aux3_16),
              (show (aux3_39 : ℝ) = (aux3_25 + (@Rules.L true ‖A‖)) from aux3_4.2.2.2.2.2.2.2.2.2.2.1 aux3_17),
              (show (aux3_0 : ℝ) = (aux3_39 + aux3_28) from (@Rules.Scale.lift true (2 * (M ^ 10 * ‖A‖))
              (M ^ 10 * ‖A‖) false 2 1 aux3_11 rfl).1 aux3_17)]) (fun premise3
              => let aux3_0 : ℝ := @Rules.L true (2 * (M ^ 10 * ‖A‖));
      let aux3_1 : ℝ := M ^ 2 * (Iy.lo * A.ofLp 0 - A.ofLp 1);
      let aux3_2 : ℝ := @Rules.L true aux3_1;
      let aux3_3 := @Asym.realNLe aux3_1 (2 * (M ^ 10 * ‖A‖)) premise1;
      let aux3_4 := @Rules.mul_rules true (M ^ 10) ‖A‖;
      let aux3_5 := (@Rules.npowLit true M 10 rfl).2;
      let aux3_6 := @Rules.Scale.nat 1000;
      let aux3_7 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux3_6)];
      let aux3_8 := ((((((@Rules.mul_rules true Iy.lo (A.ofLp 0)).2).2).2).2).2).2;
      let aux3_9 : ℝ := M ^ 2 * (Iy.lo * A.ofLp 0);
      let aux3_10 := (((((@Rules.mul_rules true (M ^ 2) (Iy.lo * A.ofLp 0)).2).2).2).2).2;
      let aux3_11 := @Rules.Scale.left 2 (M ^ 10 * ‖A‖) false 2 1 (@Rules.Scale.nat 2);
      let aux3_12 := @Rules.Scale.linear (2 * (M ^ 10 * ‖A‖)) (M ^ 10 * ‖A‖) false 2 0 aux3_11;
      let aux3_13 := @chainWS ((0 : ℝ)) (2 * (M ^ 10 * ‖A‖)) aux3_1 (show (((0 : ℝ)) : ℝ) ≤ (2 * (M ^ 10 * ‖A‖))
          from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (M ^ 10 * ‖A‖) from aux3_4.2.2.2.2.1 ((@Rules.powEvenRules M 10
          (@Rules.powEven 5)).1) (norm_nonneg A)), (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) = (2 * (M ^ 10 * ‖A‖)) from aux3_12)]) aux3_3;
      let aux3_14 := show (((0 : ℝ)) : ℝ) < aux3_9 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_1 from aux3_13),
          (show (aux3_1 : ℝ) ≤ (2 * aux3_9) from premise2)];
      let aux3_15 := ((@Rules.abs_rules true (A.ofLp 0)).2).2;
      let aux3_16 := show (((0 : ℝ)) : ℝ) < (|A.ofLp 0|) from by linarith only [(show ((A.ofLp 0) : ℝ) < ((0 : ℝ))
          from @RealTerm.notLe ((0 : ℝ)) (A.ofLp 0) (@revLe (@RealTerm.le ((0 : ℝ)) (A.ofLp 0)) (Iy.lo * A.ofLp 0) ((0 : ℝ))
          (aux3_8.1 (@RealTerm.weaken Iy.lo ((0 : ℝ)) premise3)) (@RealTerm.notLe (Iy.lo * A.ofLp 0) ((0 : ℝ)) (@revLe
          (@RealTerm.le (Iy.lo * A.ofLp 0) ((0 : ℝ))) aux3_9 ((0 : ℝ)) (aux3_10.1 ((@Rules.powEvenRules M 2
          (@Rules.powEven 1)).1)) aux3_14)))), (show ((-(A.ofLp 0)) : ℝ) ≤ (|A.ofLp 0|) from aux3_15.1)];
      let aux3_17 := aux3_4.1 (aux3_5.1 (@chainSW ((0 : ℝ)) 1000 M aux3_7 hm)) (@chainSW ((0 : ℝ)) (|A.ofLp 0|) ‖A‖ aux3_16 (ha 0));
      let aux3_18 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux3_19 : ℝ := @Rules.L true Iy.lo;
      let aux3_20 : ℝ := @Rules.L true |Iy.lo|;
      let aux3_21 := @Rules.abs_rules true Iy.lo;
      let aux3_22 : ℝ := @Rules.L true (A.ofLp 0);
      let aux3_23 : ℝ := @Rules.L true (|A.ofLp 0|);
      let aux3_24 : ℝ := @Rules.L true (M ^ 2);
      let aux3_25 : ℝ := @Rules.L true (M ^ 10);
      let aux3_26 : ℝ := @Rules.Scale.K true 1000 1;
      let aux3_27 := @Rules.Scale.liftUnit true 1000 false 1000 1 aux3_6;
      let aux3_28 : ℝ := @Rules.Scale.K true 2 1;
      let aux3_29 : ℝ := @Rules.Scale.K true 125 1;
      let aux3_30 := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
      let aux3_31 := @Rules.Scale.K2 true;
      let aux3_32 : ℝ := @Rules.Scale.K true 5 1;
      let aux3_33 := @Rules.Scale.Kpower true 125 3 5 rfl;
      let aux3_34 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux3_35 := @liftLe true 1000 M hm aux3_7;
      let aux3_36 := @chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe (@Rules.L true 2) 1 aux3_18);
      let aux3_37 : ℝ := @Rules.L true aux3_9;
      let aux3_38 : ℝ := @Rules.L true (Iy.lo * A.ofLp 0);
      let aux3_39 : ℝ := @Rules.L true (M ^ 10 * ‖A‖);
      show False from by
          have normalize0 := (show (aux3_2 : ℝ) ≤ (aux3_37 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux3_1 aux3_9 aux3_13 premise2)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux3_0 : ℝ) < aux3_2 from @liftLt true (2 * (M ^ 10 * ‖A‖)) aux3_1 aux3_3
              (show (((0 : ℝ)) : ℝ) < (2 * (M ^ 10 * ‖A‖)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (M ^ 10 * ‖A‖) from aux3_17), (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) = (2 * (M ^ 10 * ‖A‖))
              from aux3_12)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux3_18),
              (show (aux3_20 : ℝ) = aux3_19 from aux3_21.2.2.2.2.2), (show (aux3_23 : ℝ) = aux3_22 from aux3_15.2.2.2),
              (show (aux3_24 : ℝ) = (2 * (@Rules.L true M)) from (((@Rules.npowLit true M 2 rfl).2).2).1),
              (show (aux3_25 : ℝ) = (10 * (@Rules.L true M)) from aux3_5.2.1),
              (show ((@Rules.L true 1000) : ℝ) = aux3_26 from aux3_27), (show (aux3_26 : ℝ) = ((3 * aux3_28) + aux3_29)
              from aux3_30), (show (aux3_28 : ℝ) = (@Rules.L true 2) from aux3_31),
              (show (aux3_29 : ℝ) = (3 * aux3_32) from aux3_33), (show ((594 *
              (@Rules.L true 2)) : ℝ) ≤ (256 * aux3_32) from aux3_34), (show ((@Rules.L true 1000) : ℝ) ≤
              (@Rules.L true M) from aux3_35), (show (aux3_20 : ℝ) ≤ (@Rules.L true M)
              from @Rules.weak_le true |Iy.lo| M hy aux3_21.1 (@RealTerm.weaken ((0 : ℝ)) (@Rules.L true M) (@chainSW ((0 : ℝ))
              (@Rules.L true 1000) (@Rules.L true M) (@chainSW ((0 : ℝ)) aux3_26 (@Rules.L true 1000)
              (show (((0 : ℝ)) : ℝ) < aux3_26 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_28 from @chainSW ((0 : ℝ))
              (@Rules.L true 2) aux3_28 aux3_36 (@RealTerm.eqGe aux3_28 (@Rules.L true 2) aux3_31)),
              (show (((0 : ℝ)) : ℝ) ≤ aux3_29 from @RealTerm.weaken ((0 : ℝ)) aux3_29
              (show (((0 : ℝ)) : ℝ) < aux3_29 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux3_32 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (@Rules.L true 2) from aux3_36), (show ((594 *
              (@Rules.L true 2)) : ℝ) ≤ (256 * aux3_32) from aux3_34)]), (show (aux3_29 : ℝ) = (3 * aux3_32) from aux3_33)])),
              (show (aux3_26 : ℝ) = ((3 * aux3_28) + aux3_29) from aux3_30)]) (@RealTerm.eqGe
              (@Rules.L true 1000) aux3_26 aux3_27)) aux3_35))), (show (aux3_37 : ℝ) = (aux3_24 + aux3_38)
              from aux3_10.2.2.2.2.2.1 aux3_14), normalize0, (show (aux3_38 : ℝ) = (aux3_19 + aux3_22) from aux3_8.2.2.2.2.1
              (@RealTerm.notLe (Iy.lo * A.ofLp 0) ((0 : ℝ)) (@revLe (@RealTerm.le (Iy.lo * A.ofLp 0) ((0 : ℝ))) aux3_9 ((0 : ℝ))
              (aux3_10.1 ((@Rules.powEvenRules M 2 (@Rules.powEven 1)).1)) aux3_14))),
              (show (aux3_23 : ℝ) ≤ (@Rules.L true ‖A‖) from @liftLe true (|A.ofLp 0|) ‖A‖ (ha 0) aux3_16),
              (show (aux3_39 : ℝ) = (aux3_25 + (@Rules.L true ‖A‖)) from aux3_4.2.2.2.2.2.2.2.2.2.2.1 aux3_17),
              (show (aux3_0 : ℝ) = (aux3_39 + aux3_28) from (@Rules.Scale.lift true (2 * (M ^ 10 * ‖A‖))
              (M ^ 10 * ‖A‖) false 2 1 aux3_11 rfl).1 aux3_17)])) (fun premise2
              => let aux2_0 : ℝ := @Rules.L true (2 * (M ^ 10 * ‖A‖));
      let aux2_1 : ℝ := M ^ 2 * (Iy.lo * A.ofLp 0 - A.ofLp 1);
      let aux2_2 : ℝ := @Rules.L true aux2_1;
      let aux2_3 := @Asym.realNLe aux2_1 (2 * (M ^ 10 * ‖A‖)) premise1;
      let aux2_4 := @Rules.mul_rules true (M ^ 10) ‖A‖;
      let aux2_5 := (@Rules.npowLit true M 10 rfl).2;
      let aux2_6 := @Rules.Scale.nat 1000;
      let aux2_7 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux2_6)];
      let aux2_8 := ((((@Rules.mul_rules true (M ^ 2) (A.ofLp 1)).2).2).2).2;
      let aux2_9 := @Rules.Scale.left 2 (M ^ 10 * ‖A‖) false 2 1 (@Rules.Scale.nat 2);
      let aux2_10 := @Rules.Scale.linear (2 * (M ^ 10 * ‖A‖)) (M ^ 10 * ‖A‖) false 2 0 aux2_9;
      let aux2_11 : ℝ := M ^ 2 * (Iy.lo * A.ofLp 0);
      let aux2_12 := @Monomial.Proof.dist (M ^ 2) (Iy.lo * A.ofLp 0 - A.ofLp 1) ((Iy.lo * A.ofLp 0) + (-(A.ofLp 1))) aux2_1
          (aux2_11 + (-(M ^ 2 * A.ofLp 1))) (@Monomial.Proof.rfl' aux2_1) (@Monomial.Proof.add (M ^ 2) (Iy.lo * A.ofLp 0)
          (-(A.ofLp 1)) aux2_11 (-(M ^ 2 * A.ofLp 1)) (@Monomial.Proof.rfl' aux2_11)
          (@Monomial.Proof.neg (M ^ 2) (A.ofLp 1) (M ^ 2 * A.ofLp 1) (@Monomial.Proof.rfl' (M ^ 2 * A.ofLp 1))))
          (@Rules.sub_rule (Iy.lo * A.ofLp 0) (A.ofLp 1));
      let aux2_13 := aux2_4.2.2.2.2.1 ((@Rules.powEvenRules M 10 (@Rules.powEven 5)).1) (norm_nonneg A);
      let aux2_14 := show ((M ^ 2 * A.ofLp 1) : ℝ) < ((0 : ℝ)) from by linarith only [
          (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) < aux2_1 from aux2_3), (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) = (2 * (M ^ 10 * ‖A‖))
          from aux2_10), (show (aux2_1 : ℝ) = (aux2_11 + (-(M ^ 2 * A.ofLp 1))) from aux2_12),
          (show (((0 : ℝ)) : ℝ) ≤ (M ^ 10 * ‖A‖) from aux2_13), (show ((2 * aux2_11) : ℝ) < aux2_1 from premise2)];
      let aux2_15 := ((@Rules.abs_rules true (A.ofLp 1)).2).2;
      let aux2_16 := show (((0 : ℝ)) : ℝ) < (|A.ofLp 1|) from by linarith only [(show ((A.ofLp 1) : ℝ) < ((0 : ℝ))
          from @RealTerm.notLe ((0 : ℝ)) (A.ofLp 1) (@revLe (@RealTerm.le ((0 : ℝ)) (A.ofLp 1)) ((0 : ℝ)) (M ^ 2 * A.ofLp 1)
          (aux2_8.1 ((@Rules.powEvenRules M 2 (@Rules.powEven 1)).1)) aux2_14)),
          (show ((-(A.ofLp 1)) : ℝ) ≤ (|A.ofLp 1|) from aux2_15.1)];
      let aux2_17 := aux2_4.1 (aux2_5.1 (@chainSW ((0 : ℝ)) 1000 M aux2_7 hm)) (@chainSW ((0 : ℝ)) (|A.ofLp 1|) ‖A‖ aux2_16 (ha 1));
      let aux2_18 : ℝ := @Rules.L true (A.ofLp 1);
      let aux2_19 : ℝ := @Rules.L true (|A.ofLp 1|);
      let aux2_20 : ℝ := @Rules.L true (M ^ 2);
      let aux2_21 : ℝ := @Rules.L true (M ^ 10);
      let aux2_22 : ℝ := @Rules.Scale.K true 1000 1;
      let aux2_23 : ℝ := @Rules.Scale.K true 2 1;
      let aux2_24 : ℝ := @Rules.Scale.K true 125 1;
      let aux2_25 : ℝ := @Rules.Scale.K true 5 1;
      let aux2_26 : ℝ := @Rules.L true (M ^ 2 * A.ofLp 1);
      let aux2_27 : ℝ := @Rules.L true (M ^ 10 * ‖A‖);
      show False from by
          have normalize0 := (show (aux2_2 : ℝ) ≤ (aux2_26 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false true 0 1 aux2_1 (M ^ 2 * A.ofLp 1)
              (@chainWS ((0 : ℝ)) (2 * (M ^ 10 * ‖A‖)) aux2_1 (show (((0 : ℝ)) : ℝ) ≤ (2 * (M ^ 10 * ‖A‖)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ (M ^ 10 * ‖A‖) from aux2_13), (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) = (2 * (M ^ 10 * ‖A‖))
              from aux2_10)]) aux2_3) (show (aux2_1 : ℝ) ≤ (2 * (-(M ^ 2 * A.ofLp 1))) from by linarith only [
              (show (aux2_1 : ℝ) = (aux2_11 + (-(M ^ 2 * A.ofLp 1))) from aux2_12),
              (show ((2 * aux2_11) : ℝ) < aux2_1 from premise2)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux2_0 : ℝ) < aux2_2 from @liftLt true (2 * (M ^ 10 * ‖A‖)) aux2_1 aux2_3
              (show (((0 : ℝ)) : ℝ) < (2 * (M ^ 10 * ‖A‖)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (M ^ 10 * ‖A‖) from aux2_17), (show ((2 * (M ^ 10 * ‖A‖)) : ℝ) = (2 * (M ^ 10 * ‖A‖))
              from aux2_10)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
              (show (aux2_19 : ℝ) = aux2_18 from aux2_15.2.2.2), (show (aux2_20 : ℝ) = (2 *
              (@Rules.L true M)) from (((@Rules.npowLit true M 2 rfl).2).2).1),
              (show (aux2_21 : ℝ) = (10 * (@Rules.L true M)) from aux2_5.2.1),
              (show ((@Rules.L true 1000) : ℝ) = aux2_22 from @Rules.Scale.liftUnit true 1000 false 1000 1 aux2_6),
              (show (aux2_22 : ℝ) = ((3 * aux2_23) + aux2_24) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux2_23 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux2_24 : ℝ) = (3 * aux2_25) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_25) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true M) from @liftLe true 1000 M hm aux2_7), normalize0,
              (show (aux2_26 : ℝ) = (aux2_20 + aux2_18) from aux2_8.2.2.2.2.2.2.2 aux2_14),
              (show (aux2_19 : ℝ) ≤ (@Rules.L true ‖A‖) from @liftLe true (|A.ofLp 1|) ‖A‖ (ha 1) aux2_16),
              (show (aux2_27 : ℝ) = (aux2_21 + (@Rules.L true ‖A‖)) from aux2_4.2.2.2.2.2.2.2.2.2.2.1 aux2_17),
              (show (aux2_0 : ℝ) = (aux2_27 + aux2_23) from (@Rules.Scale.lift true (2 * (M ^ 10 * ‖A‖))
              (M ^ 10 * ‖A‖) false 2 1 aux2_9 rfl).1 aux2_17)])))

/- An endpoint in the open sector cannot be the sum of a momentum of norm at most
`M ^ (-10)` (discarded piece) and one which either has comparably small norm or lies in
the anchor's open sector. -/
theorem separate (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {A B : Plane} (hA : M ^ 10 * ‖A‖ ≤ 1)
    (hB : ¬ Iy.interior B → M ^ 10 * ‖B‖ ≤ 1)
    (hs : 0.9 ≤ (A + B) 0) :
    ¬ Iw.interior (A + B) := by
  intro hi
  have m1 : 1000 ≤ M := by linarith
  have ha : M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 := by
    linarith only [small t.My m1 A, hA]
  have hb : M ^ 2 * (Iy.lo * B 0 - B 1) ≤ 2 := by
    by_cases hy : Iy.interior B
    · have : Iy.lo * B 0 - B 1 ≤ 0 := sub_nonpos.mpr ((lt_div_iff₀ hy.1).mp hy.2.1).le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (by norm_num)
    · linarith only [small t.My m1 B, hB hy]
  have gap := t.gap hq hM (Set.Ioo_subset_Icc_self hi.2)
  have : 450 ≤ M ^ 2 * (Iy.lo * (A + B) 0 - (A + B) 1) := calc
    450 = 500 * (0.9 : ℝ) := by norm_num
    _ ≤ _ * _ := mul_le_mul gap hs (by norm_num) ((by norm_num : (0 : ℝ) ≤ 500).trans gap)
    _ = _ := by rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hi.1.ne']
  simp only [PiLp.add_apply] at this
  linarith only [ha, hb, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple

/- ## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor). -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

theorem pass_mul_y
    (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) {x : E → 𝓞 K}
    {U : Cell} (hx : V.center.HoldsOn U x)
    (hw : ∀ p : Plane, S.M ^ 10 * ‖p‖ ≤ U.support p)
    {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} (ht : t.Available V)
    (i : S.W) (j : Fin n) {P : Momentum} (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (x * S.y i j)) P := by
  rw [map_mul]
  intro hprod
  obtain ⟨X, Y, _, _, hs, hx', hy, _⟩ := A.product hprod
  obtain ⟨p, r, hu, hv, hi⟩ := hs.realize
    (ht.eventually_support_le hx hx')
    (ht.eventually_support_le (h.holds_y i j) hy)
    ((S.Iw i).stable_endpoint.eventually hp)
  obtain ⟨⟨h₀, _⟩, hinter⟩ := ClockSector.endpoint_of.mp hi
  have h₁ : (3 : ℝ) / 4 ≤ 1 := by norm_num
  exact (h.sectors i).separate hq h.M_lower
    ((hw p).trans (hu.trans h₁))
    (fun no ↦ (h.y_wall i r no).trans (hv.trans h₁)) h₀ hinter

theorem raw_le_split (hM : 1 ≤ S.M) (hm : 1 ≤ (m : ℝ)) :
    S.M ^ 10 ≤ splitZ m S.M := by
  calc
    S.M ^ 10 ≤ S.M ^ 60 := pow_le_pow_right₀ hM (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      (le_mul_of_one_le_left (by linarith) hm) _

/- Convert a raw payload to a localized one by re-splitting its first packets. -/
theorem resplit (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ (m : ℝ))
    (U : S.X → Fan.Bin 1 → Cell)
    (hU : ∀ i b (p : Plane), p ∉ (S.Ix i).fan.inside b →
      splitZ m S.M * ‖p‖ ≤ (U i b).support p)
    (z : S.X → Fin n → Fan.Bin 1 → E → 𝓞 K)
    (sum : ∀ i j, ∑ b, z i j b = S.x i j)
    (holds : ∀ i j b, V.center.HoldsOn (S.Ux i ⊔ U i b : Cell) (z i j b))
    (width : ∀ i j b e, WidthLE (z i j b e) (Real.log m ^ C)) :
    ∃ S' : SeedBank K n E, S'.Valid q m C V o := by
  classical
  let c : Fan.Bin 1 := .mid 0
  -- Every discarded piece has large support everywhere.
  have large (i : S.X) (b) (hb : b ≠ c) (p : Plane) :
      S.M ^ 10 * ‖p‖ ≤ (S.Ux i ⊔ U i b : Cell).support p := by
    by_cases hi : (S.Ix i).interior p
    · have hc : p ∈ (S.Ix i).fan.inside c := ClockSector.mem_inside_fan_mid.mpr hi
      have hZ := raw_le_split (show 1 ≤ S.M by linarith [h.M_lower]) hm
      apply (mul_le_mul_of_nonneg_right hZ (norm_nonneg p)).trans
      apply (hU i b p ?_).trans (Cell.support_mono le_sup_right p)
      exact fun h' ↦ hb (Fan.unique _ h' (Fan.inside_subset_cover _ _ hc))
    · exact (h.x_wall i p hi).trans (Cell.support_mono le_sup_left p)
  -- Keep only the middle sector.
  let S' : SeedBank K n E :=
    { S with
      x i j := z i j c
      Ux i := S.Ux i ⊔ U i c }
  refine ⟨S', { h with
    width_x i j := width i j c
    holds_x i j := holds i j c
    x_wall i p hp := ?_
    agree := ?_ }⟩
  · exact (hU i c p (hp <| ClockSector.mem_inside_fan_mid.mp ·)).trans
      (Cell.support_mono le_sup_right p)
  · intro k _ A t ht i j P hp
    have hd : ∑ b ∈ Finset.univ.erase c, z (S.key i) j b = S.x (S.key i) j - z (S.key i) j c := by
      rw [← sum]
      exact Finset.sum_erase_eq_sub (Finset.mem_univ _)
    have hw :
        S'.w i j - S'.x (S'.key i) j * S'.y i j =
        (S.w i j - S.x (S.key i) j * S.y i j) +
          ∑ b ∈ Finset.univ.erase c, z (S.key i) j b * S.y i j := by
      rw [← Finset.sum_mul, hd, sub_mul, ← add_sub_assoc, sub_add_cancel]
    rw [hw, map_add, map_sum]
    refine (h.agree t ht i j P hp).add (A.pass_sum (fun b hb ↦ ?_))
    exact pass_mul_y h hq (holds _ j b) (large _ b (Finset.mem_erase.mp hb).1) ht i j hp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

end

end

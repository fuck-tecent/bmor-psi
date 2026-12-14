import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ClockBitsResult

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Result.lean (part 2) -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical
namespace Bits.Build

/- ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

private def pads (Q : DigitPrime K) {I : Type} [Finite I] (sites : I → Finset Plane) :
    View Plane (I → ZMod Q.q) :=
  View.pi (fun i => View.copies (sites i) id)

-- If the residue recovers the pad coordinate, putting in low copies
-- is simply tensoring with the enhanced pad view instead.
private lemma pads_withLows {I E : Type} [Finite I] {Q : DigitPrime K} (V : View Plane E)
    (L : I → Low Q (E × (I → ZMod Q.q)))
    (hr : ∀ k e, (L k).res e = e.2 k) :
    (V.prod (pads Q (fun k => (L k).cell.vertices))).withLows L =
      V.prod (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) := by
  refine View.ext fun _ _ _ => ?_
  simp only [pads, View.rel_withLows, View.rel_prod, View.rel_pi,
    View.rel_copies, id_eq, hr, Finset.mem_insert,
    or_imp, forall_and, and_assoc]
  exact and_congr_right fun _ => and_comm

-- Pad prices themselves are sums of widths times log q. The difference
-- due to the extra copies at each destination is exactly the low charge.
private lemma price {I E : Type} [Fintype I]
    {Q : DigitPrime K} (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (L : I → Low Q E) :
    J.center (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) =
      H.center (pads Q (fun k => (L k).cell.vertices)) + charge L := by
  unfold pads charge
  rw [Price.center_pi, Price.center_pi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Price.center_copies, Price.center_copies, Nat.card_zmod,
    ← Cell.width_hull, ← Cell.width_hull, Cell.hull_insert,
    Cell.hull_vertices, Low.charge_eq, sup_comm]
  ring

/- ### Width-cost estimates -/

variable {p : Params} {Q : DigitPrime K}

private def height (Q : DigitPrime K) (p : Params) : ℝ := (p.B : ℝ) ^ 2 + p.r * Q.c

private lemma low_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B)
    {b : 𝓞 K} (hb : b = 0 ∨ b = 1) (x : ZMod Q.q) :
    WidthLE (Q.β p.r * b + Q.repOne x) (height Q p) := by
  have wb : WidthLE b 0 := by
    rcases hb with rfl | rfl
    · exact .zero
    · exact .one
  refine ((Q.width_β p.r).mul wb).add_of_le (Q.width_repOne x) ?_
  exact (Classical.byContradiction (fun premise1 => @splitGuard ((Real.exp ((↑p.B : ℝ) ^ 2 + (↑p.r : ℝ) * Q.c) : ℝ)) (2 *
      ((Real.exp ((↑p.r : ℝ) * Q.c + Q.C + 0) : ℝ))) (fun premise2 => let aux2_0 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux2_1 := @Rules.log_two_false;
      let aux2_2 : ℝ := ((↑p.B : ℝ) ^ 2 + (↑p.r : ℝ) * Q.c : ℝ);
      let aux2_3 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 2 + (↑p.r : ℝ) * Q.c) : ℝ);
      let aux2_4 : ℝ := @Rules.L false aux2_3;
      let aux2_5 := @Rules.exp_false aux2_2;
      let aux2_6 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
      let aux2_7 : ℝ := ((↑p.r : ℝ) * Q.c : ℝ);
      let aux2_8 := @Rules.add_rule aux2_6 aux2_7;
      let aux2_9 : ℝ := (Real.exp ((↑p.r : ℝ) * Q.c + Q.C + 0) : ℝ);
      let aux2_10 : ℝ := @Rules.L false aux2_9;
      let aux2_11 : ℝ := ((↑p.r : ℝ) * Q.c + Q.C + 0 : ℝ);
      let aux2_12 := (@Rules.exp_false aux2_11).2;
      let aux2_13 : ℝ := ((↑p.r : ℝ) * Q.c + Q.C : ℝ);
      let aux2_14 := @Rules.add_rule aux2_13 0;
      let aux2_15 := @Rules.add_rule aux2_7 Q.C;
      let aux2_16 : ℝ := @Rules.L false aux2_6;
      let aux2_17 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 2 rfl).2;
      let aux2_18 := aux2_17.1 (@chainSW ((0 : ℝ)) Q.c (((↑p.B : ℝ) : ℝ)) (DigitPrime.c_pos Q) hq.2);
      let aux2_19 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux2_20 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_21 : ℝ := @Rules.L false aux2_20;
      let aux2_22 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_23 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_24 := @Rules.Scale.K2 false;
      let aux2_25 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_26 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_27 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux2_28 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux2_29 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux2_30 := @Rules.Scale.nat 1000000;
      let aux2_31 := @Rules.Scale.liftUnit false aux2_20 false 1000000 1 aux2_30;
      let aux2_32 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux2_33 := show (((0 : ℝ)) : ℝ) < aux2_20 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_20 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_20 1 false 1000000 0 aux2_30)];
      let aux2_34 := @liftLe false aux2_20 (((↑p.q : ℝ) : ℝ)) aux2_32 aux2_33;
      let aux2_35 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) (@Asym.natLe p.q p.B (((Params.lower p).2).1))
          (@chainSW ((0 : ℝ)) aux2_20 (((↑p.q : ℝ) : ℝ)) aux2_33 aux2_32);
      let aux2_36 := @Rules.compareLe false false false 0 1 aux2_3 aux2_9 aux2_5.1 premise2;
      show False from by
          have normalize0 := (show (aux2_16 : ℝ) ≤ ((@Rules.L false Q.C) + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux2_6 Q.C aux2_18
              (show (aux2_6 : ℝ) ≤ (2 * Q.C) from by
              have normalize0 := (show (aux2_4 : ℝ) ≤ (aux2_10 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux2_36)
              simp only [Nat.cast_zero, Nat.cast_one] at normalize0
              linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_1.2), (show (aux2_4 : ℝ) = aux2_2 from aux2_5.2),
                  (show (aux2_2 : ℝ) = (aux2_6 + aux2_7) from aux2_8), (show (aux2_10 : ℝ) = aux2_11 from aux2_12),
                  (show (aux2_11 : ℝ) = (aux2_13 + ((0 : ℝ))) from aux2_14), (show (aux2_13 : ℝ) = (aux2_7 + Q.C) from aux2_15),
                  (show ((549755813888 * 1) : ℝ) < aux2_6 from @RealTerm.notLe aux2_6 (549755813888 * 1) (@revLe
                  (@RealTerm.le aux2_6 (549755813888 * 1)) aux2_16 ((@Rules.L false 1) + (39 * (@Rules.L false 2)))
                  (@Rules.compareLe false false false 0 39 aux2_6 1 aux2_18)
                  (show (((@Rules.L false 1) + (39 * (@Rules.L false 2))) : ℝ) < aux2_16 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                  (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_1.2)]),
                  (show ((3519 * 1) : ℝ) < (128 * aux2_16) from by linarith only [
                  (show ((3519 * 1) : ℝ) < (256 * aux2_0) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_19)
                  from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_21) from by linarith only [
                  (show ((3519 * 1) : ℝ) < (256 * aux2_22) from by linarith only [
                  (show ((69 * 1) : ℝ) < (100 * aux2_23) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
                  (@Rules.L false 2)) from aux2_1.1), (show (aux2_23 : ℝ) = (@Rules.L false 2) from aux2_24)]),
                  (show ((61479 * 1) : ℝ) < (6400 * aux2_25) from by linarith only [
                  (show ((20493 * 1) : ℝ) < (12800 * aux2_26) from by linarith only [
                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_1.1),
                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_26) from aux2_27)]),
                  (show (aux2_25 : ℝ) = (6 * aux2_26) from aux2_28)]), (show (aux2_22 : ℝ) = ((6 * aux2_23) + aux2_25)
                  from aux2_29)]), (show (aux2_21 : ℝ) = aux2_22 from aux2_31)]), (show (aux2_21 : ℝ) ≤ aux2_19 from aux2_34)]),
                  (show (aux2_19 : ℝ) ≤ aux2_0 from aux2_35)]), (show (aux2_16 : ℝ) = (2 * aux2_0) from aux2_17.2.1)]),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((@Rules.L false Q.C) : ℝ) ≤ aux2_0 from @liftLe false Q.C (((↑p.B : ℝ) : ℝ)) hq.1
              (show (((0 : ℝ)) : ℝ) < Q.C from by
              have normalize0 := (show (aux2_4 : ℝ) ≤ (aux2_10 + ((↑(1 : ℕ) : ℝ) * (@Rules.L false 2))) from aux2_36)
              simp only [Nat.cast_zero, Nat.cast_one] at normalize0
              linarith only [(show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_1.2),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux2_4 : ℝ) = aux2_2 from aux2_5.2),
                  (show (aux2_2 : ℝ) = (aux2_6 + aux2_7) from aux2_8), (show (aux2_10 : ℝ) = aux2_11 from aux2_12),
                  (show (aux2_11 : ℝ) = (aux2_13 + ((0 : ℝ))) from aux2_14), (show (aux2_13 : ℝ) = (aux2_7 + Q.C) from aux2_15),
                  (show ((549755813888 * 1) : ℝ) < aux2_6 from @RealTerm.notLe aux2_6 (549755813888 * 1) (@revLe
                  (@RealTerm.le aux2_6 (549755813888 * 1)) aux2_16 ((@Rules.L false 1) + (39 * (@Rules.L false 2)))
                  (@Rules.compareLe false false false 0 39 aux2_6 1 aux2_18)
                  (show (((@Rules.L false 1) + (39 * (@Rules.L false 2))) : ℝ) < aux2_16 from by linarith only [
                  (show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ))
                  (@Rules.log_one_rule false)), (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
                  (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_1.2)]),
                  (show ((3519 * 1) : ℝ) < (128 * aux2_16) from by linarith only [
                  (show ((3519 * 1) : ℝ) < (256 * aux2_0) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_19)
                  from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_21) from by linarith only [
                  (show ((3519 * 1) : ℝ) < (256 * aux2_22) from by linarith only [
                  (show ((69 * 1) : ℝ) < (100 * aux2_23) from by linarith only [(show ((69 * 1) : ℝ) < (100 *
                  (@Rules.L false 2)) from aux2_1.1), (show (aux2_23 : ℝ) = (@Rules.L false 2) from aux2_24)]),
                  (show ((61479 * 1) : ℝ) < (6400 * aux2_25) from by linarith only [
                  (show ((20493 * 1) : ℝ) < (12800 * aux2_26) from by linarith only [
                  (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_1.1),
                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_26) from aux2_27)]),
                  (show (aux2_25 : ℝ) = (6 * aux2_26) from aux2_28)]), (show (aux2_22 : ℝ) = ((6 * aux2_23) + aux2_25)
                  from aux2_29)]), (show (aux2_21 : ℝ) = aux2_22 from aux2_31)]), (show (aux2_21 : ℝ) ≤ aux2_19 from aux2_34)]),
                  (show (aux2_19 : ℝ) ≤ aux2_0 from aux2_35)]), (show (aux2_16 : ℝ) = (2 * aux2_0) from aux2_17.2.1)]),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0])),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
                  (@Rules.L false 2)) from aux2_1.1), (show (aux2_16 : ℝ) = (2 * aux2_0) from aux2_17.2.1),
                  (show (aux2_21 : ℝ) = aux2_22 from aux2_31), (show (aux2_22 : ℝ) = ((6 * aux2_23) + aux2_25) from aux2_29),
                  (show (aux2_23 : ℝ) = (@Rules.L false 2) from aux2_24), (show (aux2_25 : ℝ) = (6 * aux2_26) from aux2_28),
                  (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_26) from aux2_27),
                  (show (aux2_21 : ℝ) ≤ aux2_19 from aux2_34), (show (aux2_19 : ℝ) ≤ aux2_0
                  from aux2_35), normalize0]) (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K false 5 1;
      let aux2_1 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
      let aux2_2 := @Rules.log_two_false;
      let aux2_3 : ℝ := @Rules.L false (((↑p.B : ℝ) : ℝ));
      let aux2_4 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
      let aux2_5 : ℝ := @Rules.L false aux2_4;
      let aux2_6 := (@Rules.npowLit false (((↑p.B : ℝ) : ℝ)) 2 rfl).2;
      let aux2_7 : ℝ := @Rules.Scale.K false 1000000 1;
      let aux2_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux2_9 : ℝ := @Rules.L false aux2_8;
      let aux2_10 := @Rules.Scale.nat 1000000;
      let aux2_11 := @Rules.Scale.liftUnit false aux2_8 false 1000000 1 aux2_10;
      let aux2_12 : ℝ := @Rules.Scale.K false 2 1;
      let aux2_13 : ℝ := @Rules.Scale.K false 15625 1;
      let aux2_14 := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
      let aux2_15 := @Rules.Scale.K2 false;
      let aux2_16 := @Rules.Scale.Kpower false 15625 6 5 rfl;
      let aux2_17 : ℝ := @Rules.L false (((↑p.q : ℝ) : ℝ));
      let aux2_18 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux2_19 := show (((0 : ℝ)) : ℝ) < aux2_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux2_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_8 1 false 1000000 0 aux2_10)];
      let aux2_20 := @liftLe false aux2_8 (((↑p.q : ℝ) : ℝ)) aux2_18 aux2_19;
      let aux2_21 := @liftLe false (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) (@Asym.natLe p.q p.B (((Params.lower p).2).1))
          (@chainSW ((0 : ℝ)) aux2_8 (((↑p.q : ℝ) : ℝ)) aux2_19 aux2_18);
      let aux2_22 := aux2_6.1 (@chainSW ((0 : ℝ)) Q.c (((↑p.B : ℝ) : ℝ)) (DigitPrime.c_pos Q) hq.2);
      let aux2_23 : ℝ := (Real.exp ((↑p.B : ℝ) ^ 2 + (↑p.r : ℝ) * Q.c) : ℝ);
      let aux2_24 : ℝ := @Rules.L false aux2_23;
      let aux2_25 : ℝ := (Real.exp ((↑p.r : ℝ) * Q.c + Q.C + 0) + Real.exp (Q.c + Q.C) : ℝ);
      let aux2_26 : ℝ := @Rules.L false aux2_25;
      let aux2_27 := @Asym.realNLe aux2_25 aux2_23 premise1;
      let aux2_28 : ℝ := ((↑p.B : ℝ) ^ 2 + (↑p.r : ℝ) * Q.c : ℝ);
      let aux2_29 := @Rules.exp_false aux2_28;
      let aux2_30 := @liftLt false aux2_23 aux2_25 aux2_27 aux2_29.1;
      let aux2_31 : ℝ := ((↑p.r : ℝ) * Q.c : ℝ);
      let aux2_32 := @Rules.add_rule aux2_4 aux2_31;
      let aux2_33 : ℝ := Real.exp (Q.c + Q.C);
      let aux2_34 : ℝ := @Rules.L false aux2_33;
      let aux2_35 := (@Rules.exp_false (Q.c + Q.C)).2;
      let aux2_36 := @Rules.add_rule Q.c Q.C;
      let aux2_37 := (((((@Rules.mul_rules false (((↑p.r : ℝ) : ℝ)) Q.c).2).2).2).2).1 ((@Rules.nat_rules p.r).1)
          (@RealTerm.weaken ((0 : ℝ)) Q.c (DigitPrime.c_pos Q));
      let aux2_38 := @chainWS ((0 : ℝ)) aux2_23 aux2_25 (@RealTerm.weaken ((0 : ℝ)) aux2_23 aux2_29.1) aux2_27;
      let aux2_39 : ℝ := (Real.exp ((↑p.r : ℝ) * Q.c + Q.C + 0) : ℝ);
      let aux2_40 := @Rules.add_rule aux2_39 aux2_33;
      show False from by linarith only [(show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
          (show (aux2_5 : ℝ) = (2 * aux2_3) from aux2_6.2.1), (show (aux2_9 : ℝ) = aux2_7 from aux2_11),
          (show (aux2_7 : ℝ) = ((6 * aux2_12) + aux2_13) from aux2_14), (show (aux2_12 : ℝ) = (@Rules.L false 2) from aux2_15),
          (show (aux2_13 : ℝ) = (6 * aux2_0) from aux2_16), (show (aux2_9 : ℝ) ≤ aux2_17 from aux2_20),
          (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_21), (show (aux2_5 : ℝ) ≤ ((@Rules.L false Q.C) + (2 *
          (@Rules.L false 2))) from @Rules.compareLe false false false 0 2 aux2_4 Q.C aux2_22 (show (aux2_4 : ℝ) ≤ (4 * Q.C) from by
          have normalize0 := (show (aux2_26 : ℝ) ≤ (aux2_34 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLe false false false 0 1 aux2_25 aux2_33 aux2_38
              (show (aux2_25 : ℝ) ≤ (2 * aux2_33) from by linarith only [(show (aux2_23 : ℝ) < aux2_25 from aux2_27),
              (show (aux2_25 : ℝ) = (aux2_39 + aux2_33) from aux2_40), (show ((2 * aux2_39) : ℝ) < aux2_23 from premise2)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux2_24 : ℝ) < aux2_26 from aux2_30), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2), (show (aux2_24 : ℝ) = aux2_28 from aux2_29.2),
              (show (aux2_28 : ℝ) = (aux2_4 + aux2_31) from aux2_32), (show (aux2_34 : ℝ) = (Q.c + Q.C) from aux2_35),
              (show ((Q.c + Q.C) : ℝ) = (Q.c + Q.C) from aux2_36), (show (((0 : ℝ)) : ℝ) ≤ aux2_31 from aux2_37),
              (show ((549755813888 * 1) : ℝ) < aux2_4 from @RealTerm.notLe aux2_4 (549755813888 * 1) (@revLe
              (@RealTerm.le aux2_4 (549755813888 * 1)) aux2_5 ((@Rules.L false 1) + (39 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 39 aux2_4 1 aux2_22) (show (((@Rules.L false 1) + (39 *
              (@Rules.L false 2))) : ℝ) < aux2_5 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2)]),
              (show ((3519 * 1) : ℝ) < (128 * aux2_5) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_3)
              from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_17) from by linarith only [
              (show ((3519 * 1) : ℝ) < (256 * aux2_9) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_7)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux2_12) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show (aux2_12 : ℝ) = (@Rules.L false 2) from aux2_15)]), (show ((61479 * 1) : ℝ) < (6400 * aux2_13)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux2_0) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1)]),
              (show (aux2_13 : ℝ) = (6 * aux2_0) from aux2_16)]), (show (aux2_7 : ℝ) = ((6 * aux2_12) + aux2_13) from aux2_14)]),
              (show (aux2_9 : ℝ) = aux2_7 from aux2_11)]), (show (aux2_9 : ℝ) ≤ aux2_17 from aux2_20)]),
              (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_21)]), (show (aux2_5 : ℝ) = (2 * aux2_3) from aux2_6.2.1)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), normalize0,
              (show ((4 * Q.c) : ℝ) < aux2_4 from @RealTerm.notLe aux2_4 (4 * Q.c) (@revLe
              (@RealTerm.le aux2_4 (4 * Q.c)) aux2_5 ((@Rules.L false Q.c) + (2 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 2 aux2_4 Q.c aux2_22) (show (((@Rules.L false Q.c) + (2 *
              (@Rules.L false 2))) : ℝ) < aux2_5 from by linarith only [(show ((594 *
              (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show (aux2_5 : ℝ) = (2 * aux2_3) from aux2_6.2.1), (show (aux2_9 : ℝ) = aux2_7 from aux2_11),
              (show (aux2_7 : ℝ) = ((6 * aux2_12) + aux2_13) from aux2_14),
              (show (aux2_12 : ℝ) = (@Rules.L false 2) from aux2_15), (show (aux2_13 : ℝ) = (6 * aux2_0) from aux2_16),
              (show ((@Rules.L false Q.c) : ℝ) ≤ aux2_3 from @liftLe false Q.c (((↑p.B : ℝ) : ℝ)) hq.2 (DigitPrime.c_pos Q)),
              (show (aux2_9 : ℝ) ≤ aux2_17 from aux2_20), (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_21)])))])),
              (show ((@Rules.L false Q.C) : ℝ) ≤ aux2_3 from @Rules.compareLe false false false 0 0 Q.C (((↑p.B : ℝ) : ℝ))
              (show (((0 : ℝ)) : ℝ) < Q.C from by
          have normalize0 := (show (aux2_26 : ℝ) < (aux2_34 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L false 2))) from @Rules.compareLt false false false 0 1 aux2_25 aux2_33 aux2_38
              (show (aux2_25 : ℝ) < (2 * aux2_33) from by linarith only [(show (aux2_23 : ℝ) < aux2_25 from aux2_27),
              (show (aux2_25 : ℝ) = (aux2_39 + aux2_33) from aux2_40), (show ((2 * aux2_39) : ℝ) < aux2_23 from premise2)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux2_24 : ℝ) < aux2_26 from aux2_30), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2), (show (aux2_24 : ℝ) = aux2_28 from aux2_29.2),
              (show (aux2_28 : ℝ) = (aux2_4 + aux2_31) from aux2_32), (show (aux2_34 : ℝ) = (Q.c + Q.C) from aux2_35),
              (show ((Q.c + Q.C) : ℝ) = (Q.c + Q.C) from aux2_36), (show (((0 : ℝ)) : ℝ) ≤ aux2_31 from aux2_37),
              (show ((549755813888 * 1) : ℝ) < aux2_4 from @RealTerm.notLe aux2_4 (549755813888 * 1) (@revLe
              (@RealTerm.le aux2_4 (549755813888 * 1)) aux2_5 ((@Rules.L false 1) + (39 * (@Rules.L false 2)))
              (@Rules.compareLe false false false 0 39 aux2_4 1 aux2_22) (show (((@Rules.L false 1) + (39 *
              (@Rules.L false 2))) : ℝ) < aux2_5 from by linarith only [(show ((@Rules.L false 1) : ℝ) ≤ ((0 : ℝ))
              from @RealTerm.eqLe (@Rules.L false 1) ((0 : ℝ)) (@Rules.log_one_rule false)),
              (show ((10 * (@Rules.L false 2)) : ℝ) < (7 * 1) from by linarith only [
              (show ((100 * (@Rules.L false 2)) : ℝ) < (70 * 1) from aux2_2.2)]),
              (show ((3519 * 1) : ℝ) < (128 * aux2_5) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_3)
              from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_17) from by linarith only [
              (show ((3519 * 1) : ℝ) < (256 * aux2_9) from by linarith only [(show ((3519 * 1) : ℝ) < (256 * aux2_7)
              from by linarith only [(show ((69 * 1) : ℝ) < (100 * aux2_12) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show (aux2_12 : ℝ) = (@Rules.L false 2) from aux2_15)]), (show ((61479 * 1) : ℝ) < (6400 * aux2_13)
              from by linarith only [(show ((20493 * 1) : ℝ) < (12800 * aux2_0) from by linarith only [
              (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1)]),
              (show (aux2_13 : ℝ) = (6 * aux2_0) from aux2_16)]), (show (aux2_7 : ℝ) = ((6 * aux2_12) + aux2_13) from aux2_14)]),
              (show (aux2_9 : ℝ) = aux2_7 from aux2_11)]), (show (aux2_9 : ℝ) ≤ aux2_17 from aux2_20)]),
              (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_21)]), (show (aux2_5 : ℝ) = (2 * aux2_3) from aux2_6.2.1)]),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((4 * Q.c) : ℝ) < aux2_4
              from @RealTerm.notLe aux2_4 (4 * Q.c) (@revLe (@RealTerm.le aux2_4 (4 * Q.c)) aux2_5 ((@Rules.L false Q.c) + (2 *
              (@Rules.L false 2))) (@Rules.compareLe false false false 0 2 aux2_4 Q.c aux2_22)
              (show (((@Rules.L false Q.c) + (2 * (@Rules.L false 2))) : ℝ) < aux2_5 from by linarith only [
              (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux2_2.1),
              (show (aux2_5 : ℝ) = (2 * aux2_3) from aux2_6.2.1), (show (aux2_9 : ℝ) = aux2_7 from aux2_11),
              (show (aux2_7 : ℝ) = ((6 * aux2_12) + aux2_13) from aux2_14),
              (show (aux2_12 : ℝ) = (@Rules.L false 2) from aux2_15), (show (aux2_13 : ℝ) = (6 * aux2_0) from aux2_16),
              (show ((@Rules.L false Q.c) : ℝ) ≤ aux2_3 from @liftLe false Q.c (((↑p.B : ℝ) : ℝ)) hq.2 (DigitPrime.c_pos Q)),
              (show (aux2_9 : ℝ) ≤ aux2_17 from aux2_20), (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_21)]))), normalize0]) hq.1)])))

private lemma pad_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) (x : ZMod Q.q) :
    WidthLE (Q.repOne x) ((p.B : ℝ) ^ 2) :=
  (Q.width_repOne x).mono (by exact (Classical.byContradiction (fun premise1 => @splitGuard (((↑p.B : ℝ) ^ 2 : ℝ)) (2 * Q.c)
      (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K true 5 1;
                              let aux2_1 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                              let aux2_2 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
                              let aux2_3 : ℝ := @Rules.L true aux2_2;
                              let aux2_4 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 2 rfl).2;
                              let aux2_5 : ℝ := @Rules.Scale.K true 1000000 1;
                              let aux2_6 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux2_7 : ℝ := @Rules.L true aux2_6;
                              let aux2_8 := @Rules.Scale.nat 1000000;
                              let aux2_9 : ℝ := @Rules.Scale.K true 2 1;
                              let aux2_10 : ℝ := @Rules.Scale.K true 15625 1;
                              let aux2_11 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                              let aux2_12 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux2_13 := show (((0 : ℝ)) : ℝ) < aux2_6 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux2_6 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_6 1 false 1000000 0 aux2_8)];
                              let aux2_14 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                              let aux2_15 := @chainSW ((0 : ℝ)) aux2_6 (((↑p.q : ℝ) : ℝ)) aux2_13 aux2_12;
                              let aux2_16 := aux2_4.1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_15 aux2_14);
                              show False from by
                                  have normalize0 := (show (aux2_3 : ℝ) ≤ ((@Rules.L true Q.c) + ((↑(1 : ℕ) : ℝ) *
                                      (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux2_2 Q.c aux2_16 premise2)
                                  simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                                  linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_0) from
                                      (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                      (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                      (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                      (show (aux2_3 : ℝ) = (2 * aux2_1) from aux2_4.2.1),
                                      (show (aux2_7 : ℝ) = aux2_5 from @Rules.Scale.liftUnit true aux2_6 false 1000000 1 aux2_8),
                                      (show (aux2_5 : ℝ) = ((6 * aux2_9) + aux2_10)
                                      from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                                      (show (aux2_9 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                      (show (aux2_10 : ℝ) = (6 * aux2_0) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                                      (show (aux2_7 : ℝ) ≤ aux2_11 from @liftLe true aux2_6 (((↑p.q : ℝ) : ℝ)) aux2_12 aux2_13),
                                      (show (aux2_11 : ℝ) ≤ aux2_1 from @liftLe true (((↑p.q : ℝ) : ℝ))
                                      (((↑p.B : ℝ) : ℝ)) aux2_14 aux2_15), (show ((@Rules.L true Q.c) : ℝ) ≤ aux2_1
                                      from @liftLe true Q.c (((↑p.B : ℝ) : ℝ)) hq.2
                                      (show (((0 : ℝ)) : ℝ) < Q.c from by linarith only [
                                      (show (((0 : ℝ)) : ℝ) < aux2_2 from aux2_16),
                                      (show (aux2_2 : ℝ) ≤ (2 * Q.c) from premise2)])), normalize0])
                                      (fun premise2 => let aux2_0 : ℝ := @Rules.Scale.K true 5 1;
                              let aux2_1 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
                              let aux2_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                              let aux2_3 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
                              let aux2_4 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
                              let aux2_5 : ℝ := @Rules.L true aux2_4;
                              let aux2_6 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 2 rfl).2;
                              let aux2_7 : ℝ := @Rules.Scale.K true 1000000 1;
                              let aux2_8 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux2_9 : ℝ := @Rules.L true aux2_8;
                              let aux2_10 := @Rules.Scale.nat 1000000;
                              let aux2_11 := @Rules.Scale.liftUnit true aux2_8 false 1000000 1 aux2_10;
                              let aux2_12 : ℝ := @Rules.Scale.K true 2 1;
                              let aux2_13 : ℝ := @Rules.Scale.K true 15625 1;
                              let aux2_14 := @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl;
                              let aux2_15 := @Rules.Scale.K2 true;
                              let aux2_16 := @Rules.Scale.Kpower true 15625 6 5 rfl;
                              let aux2_17 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
                              let aux2_18 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
                              let aux2_19 := show (((0 : ℝ)) : ℝ) < aux2_8 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux2_8 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux2_8 1 false 1000000 0 aux2_10)];
                              let aux2_20 := @liftLe true aux2_8 (((↑p.q : ℝ) : ℝ)) aux2_18 aux2_19;
                              let aux2_21 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
                              let aux2_22 := @chainSW ((0 : ℝ)) aux2_8 (((↑p.q : ℝ) : ℝ)) aux2_19 aux2_18;
                              let aux2_23 := @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_21 aux2_22;
                              let aux2_24 : ℝ := @Rules.L true (Q.c + Q.C);
                              let aux2_25 := @Asym.realNLe (Q.c + Q.C) aux2_4 premise1;
                              let aux2_26 := aux2_6.1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux2_22 aux2_21);
                              let aux2_27 := @Rules.add_rule Q.c Q.C;
                              show False from by
                                  have normalize0 := (show (aux2_24 : ℝ) ≤ ((@Rules.L true Q.C) + ((↑(1 : ℕ) : ℝ) *
                                      (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (Q.c + Q.C) Q.C
                                      (@chainWS ((0 : ℝ)) aux2_4 (Q.c + Q.C) ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 2
                                      (@Rules.powEven 1)).1) aux2_25) (show ((Q.c + Q.C) : ℝ) ≤ (2 * Q.C) from by linarith only [
                                      (show (aux2_4 : ℝ) < (Q.c + Q.C) from aux2_25),
                                      (show ((Q.c + Q.C) : ℝ) = (Q.c + Q.C) from aux2_27),
                                      (show ((2 * Q.c) : ℝ) < aux2_4 from premise2)]))
                                  simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                                  linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                      (show ((@Rules.L true 2) : ℝ) = 1 from aux2_2),
                                      (show (aux2_5 : ℝ) = (2 * aux2_3) from aux2_6.2.1),
                                      (show (aux2_9 : ℝ) = aux2_7 from aux2_11),
                                      (show (aux2_7 : ℝ) = ((6 * aux2_12) + aux2_13) from aux2_14),
                                      (show (aux2_12 : ℝ) = (@Rules.L true 2) from aux2_15),
                                      (show (aux2_13 : ℝ) = (6 * aux2_0) from aux2_16),
                                      (show (aux2_9 : ℝ) ≤ aux2_17 from aux2_20), (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_23),
                                      (show (aux2_5 : ℝ) < aux2_24 from @liftLt true aux2_4
                                      (Q.c + Q.C) aux2_25 aux2_26), normalize0,
                                      (show ((@Rules.L true Q.C) : ℝ) ≤ aux2_3
                                      from @Rules.compareLe true false false 0 0 Q.C (((↑p.B : ℝ) : ℝ))
                                      (show (((0 : ℝ)) : ℝ) < Q.C from by linarith only [
                                      (show (aux2_4 : ℝ) < (Q.c + Q.C) from aux2_25),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                      (show ((Q.c + Q.C) : ℝ) = (Q.c + Q.C) from aux2_27),
                                      (show ((549755813888 * 1) : ℝ) < aux2_4 from @RealTerm.notLe aux2_4 (549755813888 * 1)
                                      (@revLe (@RealTerm.le aux2_4 (549755813888 * 1)) aux2_5 ((@Rules.L true 1) + (39 *
                                      (@Rules.L true 2))) (@Rules.compareLe true false false 0 39 aux2_4 1 aux2_26)
                                      (show (((@Rules.L true 1) + (39 * (@Rules.L true 2))) : ℝ) < aux2_5 from by linarith only [
                                      (show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L true 1) ((0 : ℝ))
                                      (@Rules.log_one_rule true)), (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe
                                      (@Rules.L true 2) 1 aux2_2), (show ((1275 * 1) : ℝ) ≤ (32 * aux2_5) from by linarith only [
                                      (show ((1275 * 1) : ℝ) ≤ (64 * aux2_3) from by linarith only [
                                      (show ((1275 * 1) : ℝ) ≤ (64 * aux2_17) from by linarith only [
                                      (show ((1275 * 1) : ℝ) ≤ (64 * aux2_9) from by linarith only [
                                      (show ((1275 * 1) : ℝ) ≤ (64 * aux2_7) from by linarith only [
                                      (show (1 : ℝ) ≤ aux2_12 from @chainWW 1 (@Rules.L true 2) aux2_12 (@RealTerm.eqGe
                                      (@Rules.L true 2) 1 aux2_2) (@RealTerm.eqGe aux2_12 (@Rules.L true 2) aux2_15)),
                                      (show ((891 * 1) : ℝ) ≤ (64 * aux2_13) from by linarith only [
                                      (show ((297 * 1) : ℝ) ≤ (128 * aux2_0) from by linarith only [
                                      (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux2_2),
                                      (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_0) from aux2_1)]),
                                      (show (aux2_13 : ℝ) = (6 * aux2_0) from aux2_16)]),
                                      (show (aux2_7 : ℝ) = ((6 * aux2_12) + aux2_13) from aux2_14)]),
                                      (show (aux2_9 : ℝ) = aux2_7 from aux2_11)]), (show (aux2_9 : ℝ) ≤ aux2_17 from aux2_20)]),
                                      (show (aux2_17 : ℝ) ≤ aux2_3 from aux2_23)]),
                                      (show (aux2_5 : ℝ) = (2 * aux2_3) from aux2_6.2.1)]),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                                      (show ((2 * Q.c) : ℝ) < aux2_4 from premise2)]) hq.1)]))))

set_option maxRecDepth 10000 in
private lemma basic_bounds (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) {u : ℕ} (hu : p.B ^ 500 ≤ u) :
    0 < p.V ∧ 0 < (u : ℝ) ∧ 0 < p.r ∧
    p.r * Q.c ≤ (p.B : ℝ) ^ 402 ∧ 0 ≤ height Q p ∧ height Q p ≤ (p.B : ℝ) ^ 403 := by
  exact (⟨Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.m : ℝ) * p.M : ℝ);
      let aux1_1 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
      let aux1_2 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_3 := ((Params.lower p).2).2;
      let aux1_4 : ℝ := (((↑p.m : ℝ) * p.M) ^ 40 : ℝ);
      let aux1_5 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      let aux1_6 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      show False from by linarith only [(show ((((↑p.m : ℝ) : ℝ)) : ℝ) ≤ ((0 : ℝ))
          from @RealTerm.notLt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ)) (@revLt (@RealTerm.lt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ))) ((0 : ℝ)) aux1_0
          (@skipGuard (@RealTerm.lt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ))) (@RealTerm.lt ((0 : ℝ)) p.M)
          (@RealTerm.lt ((0 : ℝ)) aux1_0) ((@Rules.mul_rules true (((↑p.m : ℝ) : ℝ)) p.M).1) (@chainSW ((0 : ℝ)) aux1_1 p.M
          (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ))
          from @chainSW ((0 : ℝ)) aux1_2 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_2 : ℝ) = (1000000 * 1)
          from @Rules.Scale.linear aux1_2 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
          (@Asym.natLe 1000000 p.q ((Params.lower p).1))), (show (aux1_1 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ)))
          from @Rules.Scale.linear aux1_1 (((↑p.q : ℝ) : ℝ)) false 1000 0 (@Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1
          (@Rules.Scale.nat 1000)))]) aux1_3.2)) (@RealTerm.notLt ((0 : ℝ)) aux1_0 (@revLt
          (@RealTerm.lt ((0 : ℝ)) aux1_0) ((0 : ℝ)) aux1_4 (((@Rules.npowLit true aux1_0 40 rfl).2).1)
          (@Asym.realNLt 0 aux1_4 premise1))))), (show (((0 : ℝ)) : ℝ) < aux1_5
          from @chainSW ((0 : ℝ)) aux1_6 aux1_5 (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1
          (@chainSW ((0 : ℝ)) Q.c (((↑p.B : ℝ) : ℝ)) (DigitPrime.c_pos Q) hq.2)) (@RealTerm.eqGe aux1_5 aux1_6
          (@Rules.nat_pow p.B 500))), (show (aux1_5 : ℝ) ≤ (((↑p.m : ℝ) : ℝ))
          from @Asym.natLe (p.B ^ 500) p.m aux1_3.1)]), ⟨Classical.byContradiction
          (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
      let aux1_1 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
      show False from by linarith only [(show (aux1_0 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_0 aux1_1 ((0 : ℝ))
          (@RealTerm.eqGe aux1_1 aux1_0 (@Rules.nat_pow p.B 500)) (@chainWW aux1_1 (((↑u : ℝ) : ℝ)) ((0 : ℝ))
          (@Asym.natLe (p.B ^ 500) u hu) (@Asym.realNLt 0 (((↑u : ℝ) : ℝ)) premise1))),
          (show (((0 : ℝ)) : ℝ) < aux1_0 from ((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1
          (@chainSW ((0 : ℝ)) Q.c (((↑p.B : ℝ) : ℝ)) (DigitPrime.c_pos Q) hq.2))]), ⟨Classical.byContradiction
          (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) ^ 400 : ℝ);
      let aux1_1 : ℝ := ((Nat.cast (p.B ^ 400) : ℝ) : ℝ);
      show False from by linarith only [(show (aux1_0 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_0 aux1_1 ((0 : ℝ))
          (@RealTerm.eqGe aux1_1 aux1_0 (@Rules.nat_pow p.B 400)) (@chainWW aux1_1 (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ))
          (@Asym.natNLt 0 (p.B ^ 400) premise1) (@RealTerm.eqLe (((Nat.cast 0 : ℝ) : ℝ)) ((0 : ℝ))
          (@Rules.Scale.zeroLinear (((Nat.cast 0 : ℝ) : ℝ)) 1 false 1 (@Rules.Scale.nat 0))))),
          (show (((0 : ℝ)) : ℝ) < aux1_0 from ((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 400 rfl).2).1
          (@chainSW ((0 : ℝ)) Q.c (((↑p.B : ℝ) : ℝ)) (DigitPrime.c_pos Q) hq.2))]), ⟨Classical.byContradiction
          (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
      let aux1_1 : ℝ := ((↑p.B : ℝ) ^ 402 : ℝ);
      let aux1_2 : ℝ := @Rules.L true aux1_1;
      let aux1_3 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 402 rfl).2;
      let aux1_4 : ℝ := ((Nat.cast (p.B ^ 400) : ℝ) : ℝ);
      let aux1_5 : ℝ := @Rules.L true aux1_4;
      let aux1_6 : ℝ := ((↑p.B : ℝ) ^ 400 : ℝ);
      let aux1_7 : ℝ := @Rules.L true aux1_6;
      let aux1_8 : ℝ := @Rules.Scale.K true 1000000 1;
      let aux1_9 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_10 : ℝ := @Rules.L true aux1_9;
      let aux1_11 := @Rules.Scale.nat 1000000;
      let aux1_12 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_13 : ℝ := @Rules.Scale.K true 15625 1;
      let aux1_14 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_15 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
      let aux1_16 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux1_17 := show (((0 : ℝ)) : ℝ) < aux1_9 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_9 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_9 1 false 1000000 0 aux1_11)];
      let aux1_18 : ℝ := ((Nat.cast (p.B ^ 400) : ℝ) * Q.c : ℝ);
      let aux1_19 : ℝ := @Rules.L true aux1_18;
      let aux1_20 := @Asym.realNLe aux1_18 aux1_1 premise1;
      show False from by linarith only [(show ((@Rules.L true Q.c) : ℝ) ≤ aux1_0
          from @liftLe true Q.c (((↑p.B : ℝ) : ℝ)) hq.2 (DigitPrime.c_pos Q)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_2 : ℝ) = (402 * aux1_0) from aux1_3.2.1), (show (aux1_5 : ℝ) = aux1_7
          from @Rules.compareEq true aux1_4 aux1_6 (@Rules.nat_pow p.B 400)),
          (show (aux1_7 : ℝ) = (400 * aux1_0) from (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 400 rfl).2).2).1),
          (show (aux1_10 : ℝ) = aux1_8 from @Rules.Scale.liftUnit true aux1_9 false 1000000 1 aux1_11),
          (show (aux1_8 : ℝ) = ((6 * aux1_12) + aux1_13) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
          (show (aux1_12 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_13 : ℝ) = (6 * aux1_14) from @Rules.Scale.Kpower true 15625 6 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_14) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_10 : ℝ) ≤ aux1_15 from @liftLe true aux1_9 (((↑p.q : ℝ) : ℝ)) aux1_16 aux1_17),
          (show (aux1_15 : ℝ) ≤ aux1_0 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ))
          (@Asym.natLe p.q p.B (((Params.lower p).2).1)) (@chainSW ((0 : ℝ)) aux1_9 (((↑p.q : ℝ) : ℝ)) aux1_17 aux1_16)),
          (show (aux1_19 : ℝ) = (aux1_5 + (@Rules.L true Q.c)) from (((((((((((@Rules.mul_rules true aux1_4
          Q.c).2).2).2).2).2).2).2).2).2).2).1 (@chainWS ((0 : ℝ)) aux1_1 aux1_18 ((@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 402
          (@Rules.powEven 201)).1) aux1_20)), (show (aux1_2 : ℝ) < aux1_19 from @liftLt true aux1_1 aux1_18 aux1_20 (aux1_3.1
          (@chainSW ((0 : ℝ)) Q.c (((↑p.B : ℝ) : ℝ)) (DigitPrime.c_pos Q) hq.2)))]), ⟨Classical.byContradiction
          (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (p.B ^ 400) : ℝ) * Q.c : ℝ);
      let aux1_1 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
      let aux1_2 : ℝ := ((↑p.B : ℝ) ^ 2 + (Nat.cast (p.B ^ 400) : ℝ) * Q.c : ℝ);
      show False from by linarith only [(show (aux1_0 : ℝ) < ((0 : ℝ)) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux1_1 from (@Rules.powEvenRules (((↑p.B : ℝ) : ℝ)) 2 (@Rules.powEven 1)).1),
          (show (aux1_2 : ℝ) < ((0 : ℝ)) from @Asym.realNLe 0 aux1_2 premise1),
          (show (aux1_2 : ℝ) = (aux1_1 + aux1_0) from @Rules.add_rule aux1_1 aux1_0)]),
          (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from (((((@Rules.mul_rules true (((Nat.cast (p.B ^ 400) : ℝ) : ℝ)) Q.c).2).2).2).2).1
          ((@Rules.nat_rules (p.B ^ 400)).1) (@RealTerm.weaken ((0 : ℝ)) Q.c (DigitPrime.c_pos Q)))]), Classical.byContradiction
          (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_1 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux1_3 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
      let aux1_4 : ℝ := ((↑p.B : ℝ) ^ 403 : ℝ);
      let aux1_5 : ℝ := @Rules.L true aux1_4;
      let aux1_6 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 403 rfl).2;
      let aux1_7 : ℝ := ((↑p.B : ℝ) ^ 2 : ℝ);
      let aux1_8 : ℝ := @Rules.L true aux1_7;
      let aux1_9 : ℝ := @Rules.Scale.K true 1000000 1;
      let aux1_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
      let aux1_11 : ℝ := @Rules.L true aux1_10;
      let aux1_12 := @Rules.Scale.nat 1000000;
      let aux1_13 := @Rules.Scale.liftUnit true aux1_10 false 1000000 1 aux1_12;
      let aux1_14 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_15 : ℝ := @Rules.Scale.K true 15625 1;
      let aux1_16 := @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl;
      let aux1_17 := @Rules.Scale.K2 true;
      let aux1_18 := @Rules.Scale.Kpower true 15625 6 5 rfl;
      let aux1_19 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
      let aux1_20 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
      let aux1_21 := show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_10 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_10 1 false 1000000 0 aux1_12)];
      let aux1_22 := @liftLe true aux1_10 (((↑p.q : ℝ) : ℝ)) aux1_20 aux1_21;
      let aux1_23 := @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) (@Asym.natLe p.q p.B (((Params.lower p).2).1))
          (@chainSW ((0 : ℝ)) aux1_10 (((↑p.q : ℝ) : ℝ)) aux1_21 aux1_20);
      let aux1_24 := @chainSW ((0 : ℝ)) Q.c (((↑p.B : ℝ) : ℝ)) (DigitPrime.c_pos Q) hq.2;
      let aux1_25 : ℝ := ((↑p.B : ℝ) ^ 2 + (Nat.cast (p.B ^ 400) : ℝ) * Q.c : ℝ);
      let aux1_26 : ℝ := ((Nat.cast (p.B ^ 400) : ℝ) * Q.c : ℝ);
      let aux1_27 : ℝ := (Q.c * (↑p.B : ℝ) ^ 400 : ℝ);
      let aux1_28 : ℝ := ((Nat.cast (p.B ^ 400) : ℝ) : ℝ);
      let aux1_29 : ℝ := ((↑p.B : ℝ) ^ 400 : ℝ);
      let aux1_30 : ℝ := (Q.c * ((Nat.cast (p.B ^ 400) : ℝ) * 1) : ℝ);
      let aux1_31 : ℝ := ((Nat.cast (p.B ^ 400) : ℝ) * 1 : ℝ);
      let aux1_32 := @Monomial.Proof.single Q.c;
      let aux1_33 := @Monomial.Proof.single aux1_28;
      let aux1_34 : ℝ := @Rules.L true aux1_27;
      let aux1_35 : ℝ := @Rules.L true aux1_29;
      let aux1_36 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 400 rfl).2;
      let aux1_37 := @Rules.mul_rules true Q.c aux1_29;
      show False from by
          have normalize0 := (show (aux1_5 : ℝ) ≤ (aux1_8 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux1_4 aux1_7 (aux1_6.1 aux1_24)
              (show (aux1_4 : ℝ) ≤ (2 * aux1_7) from by linarith only [(show (aux1_4 : ℝ) < aux1_25
              from @Asym.realNLe aux1_25 aux1_4 premise1), (show (aux1_25 : ℝ) = (aux1_7 + aux1_26)
              from @Rules.add_rule aux1_7 aux1_26), (show (aux1_26 : ℝ) = aux1_27
              from @Monomial.Proof.dist Q.c aux1_28 aux1_29 aux1_26 aux1_27
              (@Monomial.Proof.join ((Q.c * (Nat.cast (p.B ^ 400) : ℝ) : ℝ)) aux1_26 aux1_30
              (@Monomial.Proof.merge Q.c aux1_28 (Q.c * 1) aux1_31 aux1_30 aux1_32 aux1_33
              (@Monomial.Proof.takeL Q.c 1 aux1_31 aux1_31 (@Monomial.Proof.left aux1_31)))
              (@Monomial.Proof.merge aux1_28 Q.c aux1_31 (Q.c * 1) aux1_30 aux1_33 aux1_32
              (@Monomial.Proof.takeR Q.c aux1_31 1 aux1_31 (@Monomial.Proof.right aux1_31)))) (@Monomial.Proof.rfl' aux1_27)
              (@Rules.nat_pow p.B 400)), (show ((2 * aux1_27) : ℝ) < aux1_4 from @RealTerm.notLe aux1_4 (2 * aux1_27) (@revLe
              (@RealTerm.le aux1_4 (2 * aux1_27)) aux1_5 (aux1_34 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2)))
              (@Rules.compareLe true false false 0 1 aux1_4 aux1_27 (aux1_6.1 aux1_24))
              (show ((aux1_34 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux1_5 from by
              simp only [Nat.cast_zero, Nat.cast_one]
              linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                  (show (aux1_5 : ℝ) = (403 * aux1_3) from aux1_6.2.1), (show (aux1_35 : ℝ) = (400 * aux1_3) from aux1_36.2.1),
                  (show (aux1_11 : ℝ) = aux1_9 from aux1_13), (show (aux1_9 : ℝ) = ((6 * aux1_14) + aux1_15) from aux1_16),
                  (show (aux1_14 : ℝ) = (@Rules.L true 2) from aux1_17), (show (aux1_15 : ℝ) = (6 * aux1_0) from aux1_18),
                  (show ((@Rules.L true Q.c) : ℝ) ≤ aux1_3 from @liftLe true Q.c (((↑p.B : ℝ) : ℝ)) hq.2 (DigitPrime.c_pos Q)),
                  (show (aux1_11 : ℝ) ≤ aux1_19 from aux1_22), (show (aux1_19 : ℝ) ≤ aux1_3 from aux1_23),
                  (show (aux1_34 : ℝ) = ((@Rules.L true Q.c) + aux1_35) from aux1_37.2.2.2.2.2.2.2.2.2.2.1 (aux1_37.1
                  (DigitPrime.c_pos Q) (aux1_36.1 aux1_24)))])))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
              (show (aux1_5 : ℝ) = (403 * aux1_3) from aux1_6.2.1), (show (aux1_8 : ℝ) = (2 * aux1_3)
              from (((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 2 rfl).2).2).1), (show (aux1_11 : ℝ) = aux1_9 from aux1_13),
              (show (aux1_9 : ℝ) = ((6 * aux1_14) + aux1_15) from aux1_16), (show (aux1_14 : ℝ) = (@Rules.L true 2) from aux1_17),
              (show (aux1_15 : ℝ) = (6 * aux1_0) from aux1_18), (show (aux1_11 : ℝ) ≤ aux1_19 from aux1_22),
              (show (aux1_19 : ℝ) ≤ aux1_3 from aux1_23), normalize0])⟩⟩⟩⟩⟩)

end Bits.Build

/- ### Construction -/

open Bits Build in
/- Prepare the bits, pad extension and low signals. -/
theorem bits_thm : BitsThm := by
  intro K _ _ Q
  have hlarge : ∀ᶠ B : ℕ in atTop, Q.C ≤ B ∧ Q.c ≤ B := by exact (let aux0_0 := @Internal.Event.empty ℕ atTop;
                              let aux0_1 : ℝ := @Asym.costOf 1048576 2;
                              let aux0_2 := @Asym.idTendsto ℕ atTop;
                              let aux0_3 := @Internal.Event.merge ℕ atTop aux0_0 aux0_0;
                              let aux0_4 := @Internal.Event.merge ℕ atTop aux0_3 aux0_3;
                                                               @Internal.enter ℕ atTop (fun premise1 => Q.C ≤
                                                                   (↑premise1 : ℝ) ∧ Q.c ≤ (↑premise1 : ℝ))
                                                                   (@Internal.Event.merge ℕ atTop aux0_0
                                                                   (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop
                                                                   (@Internal.Event.merge ℕ atTop (@Internal.Event.merge ℕ atTop
                                                                   (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide true
                                                                   (@Asym.envelope (@Asym.costOf 1048576 2)
                                                                   (@Asym.costOf 1048576 Q.C)) 3 (((↑premise1 : ℝ) : ℝ)))
                                                                   (@Asym.natTop true (@Asym.envelope aux0_1
                                                                   (@Asym.costOf 1048576 Q.C)) 3 ℕ atTop
                                                                   (fun premise1 => premise1) aux0_2))
                                                                   (@Internal.Event.mk ℕ atTop (fun premise1 => @Asym.Wide true
                                                                   (@Asym.envelope (@Asym.costOf 1048576 2)
                                                                   (@Asym.costOf 1048576 Q.c)) 3 (((↑premise1 : ℝ) : ℝ)))
                                                                   (@Asym.natTop true (@Asym.envelope aux0_1
                                                                   (@Asym.costOf 1048576 Q.c)) 3 ℕ atTop
                                                                   (fun premise1 => premise1) aux0_2))) aux0_3) aux0_4)
                                                                   (@Internal.Event.merge ℕ atTop aux0_4 aux0_4)))
                                                                   (fun premise1 => fun premise2 => ⟨Classical.byContradiction
                                                                   (fun premise3 => let aux3_0 : ℝ := @Asym.costOf 1048576 2;
                              let aux3_1 : ℝ := @Asym.costOf 1048576 Q.C;
                              let aux3_2 : ℝ := @Asym.envelope aux3_0 aux3_1;
                              let aux3_3 : ℝ := ((↑premise1 : ℝ) : ℝ);
                              show False from by linarith only [(show ((1048576 * Q.C) : ℝ) ≤ aux3_2 from
                                  (@Asym.costSpecs aux3_2 1048576 Q.C (@Asym.envelopeRight aux3_2 aux3_0 aux3_1
                                  (@RealTerm.reflex aux3_2))).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux3_3 : ℝ) < Q.C from @Asym.realNLe Q.C aux3_3 premise3),
                                  (show (aux3_2 : ℝ) < aux3_3 from @Asym.wideHead true aux3_2 3 aux3_3
                                  (@Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.envelope
                                  (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 Q.C)) 3 (((↑premise4 : ℝ) : ℝ)))
                                  (@Asym.natTop true aux3_2 3 ℕ atTop (fun premise4 => premise4)
                                  (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.1)),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)),
                                  (show ((1048576 * 2) : ℝ) ≤ aux3_2 from (@Asym.costSpecs aux3_2 1048576 2
                                  (@Asym.envelopeLeft aux3_2 aux3_0 aux3_1 (@RealTerm.reflex aux3_2))).1)]),
                                  Classical.byContradiction (fun premise3 => let aux3_0 : ℝ := @Asym.costOf 1048576 2;
                              let aux3_1 : ℝ := @Asym.costOf 1048576 Q.c;
                              let aux3_2 : ℝ := @Asym.envelope aux3_0 aux3_1;
                              let aux3_3 : ℝ := ((↑premise1 : ℝ) : ℝ);
                              show False from by linarith only [(show ((1048576 * Q.c) : ℝ) ≤ aux3_2 from
                                  (@Asym.costSpecs aux3_2 1048576 Q.c (@Asym.envelopeRight aux3_2 aux3_0 aux3_1
                                  (@RealTerm.reflex aux3_2))).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux3_3 : ℝ) < Q.c from @Asym.realNLe Q.c aux3_3 premise3),
                                  (show (aux3_2 : ℝ) < aux3_3 from @Asym.wideHead true aux3_2 3 aux3_3
                                  (@Internal.here ℕ atTop (fun premise4 => @Asym.Wide true (@Asym.envelope
                                  (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 Q.c)) 3 (((↑premise4 : ℝ) : ℝ)))
                                  (@Asym.natTop true aux3_2 3 ℕ atTop (fun premise4 => premise4)
                                  (@Asym.idTendsto ℕ atTop)) premise1 premise2.1.2.1.1.1.2)),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)),
                                  (show ((1048576 * 2) : ℝ) ≤ aux3_2 from (@Asym.costSpecs aux3_2 1048576 2
                                  (@Asym.envelopeLeft aux3_2 aux3_0 aux3_1 (@RealTerm.reflex aux3_2))).1)])⟩))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlarge.and (expansion K))
  refine ⟨B₀, ?_⟩
  intro p hp heq C u hu hu' hM E _ V n X _ hX x U wx hx hwall
  obtain ⟨hq, ⟨d⟩⟩ := hB₀ p.B hp
  obtain ⟨hv, hu₀, hr, heta, hh₀, hh⟩ := basic_bounds hq hu
  have hq₁ : (1 : ℝ) < Q.q := by exact_mod_cast Q.prime_q.one_lt
  -- One pad per entry/lane/bit/chunk.
  let I := Idx X n d.Idx p
  let Fresh := I → ZMod Q.q
  let fresh : View Plane Fresh := pads Q (fun k : I => (U k.1).vertices)
  let bit a j b (e : E × Fresh) := d.bit b (x a j e.1)
  let pad (k : I) (e : E × Fresh) := Q.repOne (e.2 k)
  have bit_held a j b : (V.prod fresh).center.HoldsOn (U a) (bit a j b) :=
    ((hx a j).map (d.bit b)).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1)
  have pad_held k : (V.prod fresh).center.HoldsOn (U k.1) (pad k) := by
    rw [← (U k.1).convexHull_vertices]
    exact View.HoldsOn.convexHull fun _ hvtx =>
      .actual fun _ _ h => congrArg Q.repOne (h.1.2 k hvtx)
  -- Mask bit with pad.
  have F (i) := freq_pos p hu₀ i
  have F' (i) := lt_mul_of_one_lt_left (F i) hq₁
  let band (i) := Band.single (F i) (F' i)
  let L (k : I) : Low Q (E × Fresh) :=
    { x := fun e => Q.β p.r * bit k.1 k.2.1 k.2.2.1 e + pad k e
      h := height Q p
      cell := U k.1
      S := band k.2.2.2
      s := freq p u k.2.2.2
      v := p.V
      h_nonneg := hh₀
      width := fun _ => Build.low_width hq (d.bits _ _) _
      fundamental := Band.fundamental_single (F _) (F' _) hq₁ rfl
      s_pos := F _
      s_le := by simp only [band, Band.carrier_single]; exact fun {_} h => h.1
      v_pos := hv }
  have res (k e) : (L k).res e = e.2 k := by
    simp only [Low.res, L, pad, Function.comp_apply, map_add, map_mul,
      Q.res_eq_zero.mpr (Q.α_dvd_β hr), zero_mul, zero_add, Q.res_repOne]
  -- Assemble, applying the pricing and budget lemmas above.
  refine ⟨{
    Fresh := Fresh
    fresh := fresh
    freshPlus := pads Q (fun k => insert (L k).dest (L k).cell.vertices)
    Bit := d.Idx
    bit := bit
    c := d.c
    card_le := d.card_le
    rep := fun _ _ _ => d.rep _ (wx _ _ _)
    c_width := d.width
    bit_idem := fun _ _ _ _ => d.bits _ _
    bit_held := bit_held
    pad := fun a j b i => pad (a, j, b, i)
    pad_width := fun _ _ _ _ _ => Build.pad_width hq _
    pad_held := fun a j b i => pad_held (a, j, b, i)
    pad_at := ?_
    low := L
    lowOK := ?_
    low_x := fun _ _ _ _ _ => rfl
    low_width := fun k => (L k).width
    eta_le := heta
    low_cell := fun _ => rfl
    low_v := fun _ => rfl
    cover := ?_
    withLows_eq := pads_withLows V L res
    price := fun H J => Build.price H J L }⟩
  · intro a j b i e e' h
    exact congrArg Q.repOne (h.1.2 (a, j, b, i) (Finset.mem_insert_self ..))
  · exact Build.lowOK hu hu' hM hX d.card_le hwall L (fun _ => hh)
      (fun _ => rfl) (fun _ => rfl) (fun _ => inv_freq_le p hu₀ _)
      (fun _ => Band.card_single (F _) (F' _))
      (fun k => (bit_held k.1 k.2.1 k.2.2.1).map₂ (pad_held k)
        (fun b a => Q.β p.r * b + a))
  · intro l hl hl'
    obtain ⟨i, hi⟩ := exists_good_freq p hu₀ (by exact_mod_cast hu') hl hl'
    refine ⟨i, fun s hs hs' => ?_⟩
    obtain ⟨hlo, hhi, h⟩ := hi s hs hs'
    refine ⟨fun _ _ _ => ?_, h⟩
    change l * s ∈ interior (band i).carrier
    unfold band
    rw [Band.carrier_single, interior_Icc, heq]
    exact ⟨hlo, hhi⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Digit.lean -/
section

/- # Full digits

Putting together all the pieces of the clock upgrade: given the split theorem, the pulse theorem
and read results, get full digits at all indices. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Primes

/- Full digit theorem (given splitting, pulse and read results). -/
theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit bits_thm (jobThm split) hq lo seeds

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

end

end

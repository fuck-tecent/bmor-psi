import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangent2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Extract.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

noncomputable section

/- ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

/- Scale for the seed slope bounds. -/
def seedM := p.B ^ 210

set_option maxRecDepth 10000 in
theorem seedM_lower : 1000 * (q : ℝ) ≤ p.seedM := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (100 * (↑q : ℝ) : ℝ);
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
          (@Rules.Scale.nat 2))]) (@Asym.natLe 2 q p.q_ge);
      let aux1_3 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
      let aux1_4 : ℝ := @Rules.L true (p.B ^ 210);
      let aux1_5 := (@Rules.npowLit true p.B 210 rfl).2;
      let aux1_6 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_7 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_8 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_9 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_10 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_11 : ℝ := @Rules.Scale.K true 25 1;
      let aux1_12 : ℝ := @Rules.Scale.K true 100 1;
      let aux1_13 : ℝ := @Rules.Scale.K true 1000 1;
      let aux1_14 : ℝ := @Rules.Scale.K true 125 1;
      let aux1_15 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_16 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_8)];
      let aux1_17 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
      let aux1_18 : ℝ := (1000 * (↑q : ℝ) : ℝ);
      let aux1_19 : ℝ := @Rules.L true aux1_18;
      show False from by linarith only [(show (aux1_1 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_0 p.B p.q_bound
          (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_2),
          (show (aux1_0 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_0 (((↑q : ℝ) : ℝ)) false 100 0 aux1_3)])),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
          (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_4 : ℝ) = (210 * (@Rules.L true p.B)) from aux1_5.2.1),
          (show (aux1_7 : ℝ) = aux1_6 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_8),
          (show (aux1_6 : ℝ) = ((4 * aux1_9) + aux1_10) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_12 : ℝ) = ((2 * aux1_9) + aux1_11) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
          (show (aux1_13 : ℝ) = ((3 * aux1_9) + aux1_14) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
          (show (aux1_9 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_10 : ℝ) = (4 * aux1_15) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show (aux1_11 : ℝ) = (2 * aux1_15) from @Rules.Scale.Kpower true 25 2 5 rfl),
          (show (aux1_14 : ℝ) = (3 * aux1_15) from @Rules.Scale.Kpower true 125 3 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_15) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_7 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_16),
          (show (aux1_1 : ℝ) = (aux1_17 + aux1_12) from (@Rules.Scale.lift true aux1_0
          (((↑q : ℝ) : ℝ)) false 100 1 aux1_3 rfl).1 aux1_2), (show (aux1_19 : ℝ) = (aux1_17 + aux1_13) from
          (@Rules.Scale.lift true aux1_18 (((↑q : ℝ) : ℝ)) false 1000 1 (@Rules.Scale.left 1000 (((↑q : ℝ) : ℝ)) false 1000 1
          (@Rules.Scale.nat 1000)) rfl).1 aux1_2), (show (aux1_4 : ℝ) < aux1_19 from @liftLt true (p.B ^ 210) aux1_18
          (@Asym.realNLe aux1_18 (p.B ^ 210) premise1) (aux1_5.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_16 p.B_ge)))]))

set_option maxRecDepth 80000 in
theorem seedM_le : p.seedM ≤ p.B ^ 2000 := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 2000);
      let aux1_1 : ℝ := @Rules.L true (p.B ^ 210);
      let aux1_2 := (@Rules.npowLit true p.B 2000 rfl).2;
      let aux1_3 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_4 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_3)];
      let aux1_5 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_6 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_7 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_8 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_9 : ℝ := @Rules.Scale.K true 5 1;
      show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1 from @liftLt true (p.B ^ 2000) (p.B ^ 210)
          (@Asym.realNLe (p.B ^ 210) (p.B ^ 2000) premise1) (aux1_2.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_4 p.B_ge))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
          (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_0 : ℝ) = (2000 * (@Rules.L true p.B)) from aux1_2.2.1),
          (show (aux1_1 : ℝ) = (210 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 210 rfl).2).2).1),
          (show (aux1_6 : ℝ) = aux1_5 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_3),
          (show (aux1_5 : ℝ) = ((4 * aux1_7) + aux1_8) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_7 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_8 : ℝ) = (4 * aux1_9) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_9) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_6 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_4)]))

set_option maxRecDepth 80000 in
theorem seedM_pow_le : p.seedM ^ 10 ≤ p.W := by
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 5000);
      let aux1_1 : ℝ := @Rules.L true ((p.B ^ 210) ^ 10);
      let aux1_2 := (@Rules.npowLit true p.B 5000 rfl).2;
      let aux1_3 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_4 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_3)];
      let aux1_5 : ℝ := @Rules.L true (p.B ^ 210);
      let aux1_6 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_7 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_8 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_9 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_10 : ℝ := @Rules.Scale.K true 5 1;
      show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1 from @liftLt true (p.B ^ 5000) ((p.B ^ 210) ^ 10)
          (@Asym.realNLe ((p.B ^ 210) ^ 10) (p.B ^ 5000) premise1) (aux1_2.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_4 p.B_ge))),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
          (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_0 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_2.2.1),
          (show (aux1_1 : ℝ) = (10 * aux1_5) from (((@Rules.npowLit true (p.B ^ 210) 10 rfl).2).2).1),
          (show (aux1_5 : ℝ) = (210 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 210 rfl).2).2).1),
          (show (aux1_7 : ℝ) = aux1_6 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_3),
          (show (aux1_6 : ℝ) = ((4 * aux1_8) + aux1_9) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_8 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_9 : ℝ) = (4 * aux1_10) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_10) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_7 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_4)]))

set_option maxRecDepth 10000 in
theorem ratio {u v a : ℝ} (hg : p.g ≤ v - u)
    (h : |(v - a) / (v - u) - 1 / q| ≤ 2 * p.chi) :
    (a - u) / (v - u) ∈ Set.Icc (1 - 2 / (q : ℝ)) (1 - 1 / (2 * q)) := by
  have hsum : (a - u) / (v - u) = 1 - (v - a) / (v - u) := by
    field_simp [(p.g_pos.trans_le hg).ne']
    ring
  rw [hsum]
  rw [abs_le] at h
  rw [Set.mem_Icc]
  exact (⟨Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (100 * (↑q : ℝ) : ℝ);
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
          (@Rules.Scale.nat 2))]) (@Asym.natLe 2 q p.q_ge);
      let aux1_3 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
      let aux1_4 : ℝ := @Rules.L true ((p.B ^ 12)⁻¹);
      let aux1_5 : ℝ := @Rules.L true (p.B ^ 12);
      let aux1_6 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_7 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
      let aux1_8 : ℝ := @Rules.L true (((↑q : ℝ)⁻¹ : ℝ));
      let aux1_9 := @Rules.inv_rules true (((↑q : ℝ) : ℝ));
      let aux1_10 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_11 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_12 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_13 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_14 : ℝ := @Rules.Scale.K true 25 1;
      let aux1_15 : ℝ := @Rules.Scale.K true 100 1;
      let aux1_16 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_17 : ℝ := ((v - a) / (v - u) - 1 / (↑q : ℝ) : ℝ);
      let aux1_18 : ℝ := 1 - (v - a) / (v - u);
      let aux1_19 : ℝ := (1 - 2 / (↑q : ℝ) : ℝ);
      let aux1_20 : ℝ := (v - a) * (v - u)⁻¹;
      let aux1_21 : ℝ := (1 * (↑q : ℝ)⁻¹ : ℝ);
      let aux1_22 : ℝ := (2 * (↑q : ℝ)⁻¹ : ℝ);
      show False from by
          have normalize0 := (show (aux1_8 : ℝ) ≤ (aux1_4 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (((↑q : ℝ)⁻¹ : ℝ)) ((p.B ^ 12)⁻¹) (aux1_9.2.1 aux1_2)
              (show ((((↑q : ℝ)⁻¹ : ℝ)) : ℝ) ≤ (2 * ((p.B ^ 12)⁻¹)) from by linarith only [
              (show (aux1_17 : ℝ) ≤ (2 * (p.B ^ 12)⁻¹) from h.2), (show (aux1_18 : ℝ) < aux1_19
              from @Asym.realNLe aux1_19 aux1_18 premise1), (show (aux1_17 : ℝ) = (aux1_20 + (-aux1_21))
              from @Rules.sub_rule ((v - a) / (v - u)) ((1 / (↑q : ℝ) : ℝ))),
              (show ((2 * (p.B ^ 12)⁻¹) : ℝ) = (2 * ((p.B ^ 12)⁻¹)) from @Rules.Scale.linear (2 * (p.B ^ 12)⁻¹)
              ((p.B ^ 12)⁻¹) false 2 0 (@Rules.Scale.left 2 ((p.B ^ 12)⁻¹) false 2 1 (@Rules.Scale.nat 2))),
              (show (aux1_18 : ℝ) = (1 + (-aux1_20)) from @Rules.sub_rule 1 ((v - a) / (v - u))),
              (show (aux1_19 : ℝ) = (1 + (-aux1_22)) from @Rules.sub_rule 1 ((2 / (↑q : ℝ) : ℝ))),
              (show (aux1_21 : ℝ) = (((↑q : ℝ)⁻¹ : ℝ)) from @Rules.Scale.linear aux1_21 (((↑q : ℝ)⁻¹ : ℝ)) false 1 0
              (@Rules.Scale.left 1 (((↑q : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one)),
              (show (aux1_22 : ℝ) = (2 * (((↑q : ℝ)⁻¹ : ℝ))) from @Rules.Scale.linear aux1_22 (((↑q : ℝ)⁻¹ : ℝ)) false 2 0
              (@Rules.Scale.left 2 (((↑q : ℝ)⁻¹ : ℝ)) false 2 1 (@Rules.Scale.nat 2)))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux1_1 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_0 p.B p.q_bound
              (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_2),
              (show (aux1_0 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_0
              (((↑q : ℝ) : ℝ)) false 100 0 aux1_3)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
              (show (aux1_4 : ℝ) = (-aux1_5) from (@Rules.inv_rules true (p.B ^ 12)).1),
              (show (aux1_6 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true), (show (aux1_8 : ℝ) = (-aux1_7) from aux1_9.1),
              (show (aux1_5 : ℝ) = (12 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 12 rfl).2).2).1),
              (show (aux1_11 : ℝ) = aux1_10 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_12),
              (show (aux1_10 : ℝ) = ((4 * aux1_6) + aux1_13) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
              (show (aux1_15 : ℝ) = ((2 * aux1_6) + aux1_14) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
              (show (aux1_13 : ℝ) = (4 * aux1_16) from @Rules.Scale.Kpower true 625 4 5 rfl),
              (show (aux1_14 : ℝ) = (2 * aux1_16) from @Rules.Scale.Kpower true 25 2 5 rfl),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_16) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show (aux1_11 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge
              (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_12)])),
              (show (aux1_1 : ℝ) = (aux1_7 + aux1_15) from (@Rules.Scale.lift true aux1_0
              (((↑q : ℝ) : ℝ)) false 100 1 aux1_3 rfl).1 aux1_2), normalize0]), Classical.byContradiction
              (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑q : ℝ)⁻¹ : ℝ));
      let aux1_1 : ℝ := ((2 * (↑q : ℝ))⁻¹ : ℝ);
      let aux1_2 : ℝ := @Rules.L true aux1_1;
      let aux1_3 := @Rules.inv_rules true (((↑q : ℝ) : ℝ));
      let aux1_4 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
          (@Rules.Scale.nat 2))]) (@Asym.natLe 2 q p.q_ge);
      let aux1_5 : ℝ := -(2 * (p.B ^ 12)⁻¹);
      let aux1_6 : ℝ := ((v - a) / (v - u) - 1 / (↑q : ℝ) : ℝ);
      let aux1_7 : ℝ := (1 - 1 / (2 * (↑q : ℝ)) : ℝ);
      let aux1_8 : ℝ := 1 - (v - a) / (v - u);
      let aux1_9 : ℝ := (v - a) * (v - u)⁻¹;
      let aux1_10 : ℝ := (1 * (↑q : ℝ)⁻¹ : ℝ);
      let aux1_11 : ℝ := (1 * (2 * (↑q : ℝ))⁻¹ : ℝ);
      let aux1_12 := @Rules.inv_rules true (p.B ^ 12);
      let aux1_13 := (@Rules.npowLit true p.B 12 rfl).2;
      let aux1_14 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_15 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_14)];
      let aux1_16 : ℝ := @Rules.L true ((p.B ^ 12)⁻¹);
      let aux1_17 : ℝ := (100 * (↑q : ℝ) : ℝ);
      let aux1_18 : ℝ := @Rules.L true aux1_17;
      let aux1_19 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
      let aux1_20 : ℝ := @Rules.L true (p.B ^ 12);
      let aux1_21 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_22 := @Rules.Scale.K2 true;
      let aux1_23 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
      let aux1_24 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_25 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_26 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_27 : ℝ := @Rules.Scale.K true 25 1;
      let aux1_28 : ℝ := @Rules.Scale.K true 100 1;
      let aux1_29 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_30 : ℝ := @Rules.L true ((2 * (↑q : ℝ) : ℝ));
      show False from by
          have normalize0 := (show (aux1_0 : ℝ) < (aux1_2 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLt true false false 0 1 (((↑q : ℝ)⁻¹ : ℝ)) aux1_1 (aux1_3.2.1 aux1_4)
              (show ((((↑q : ℝ)⁻¹ : ℝ)) : ℝ) < (2 * aux1_1) from by linarith only [(show (aux1_5 : ℝ) ≤ aux1_6 from h.1),
              (show (aux1_7 : ℝ) < aux1_8 from @Asym.realNLe aux1_8 aux1_7 premise1),
              (show (aux1_5 : ℝ) = (-(2 * (p.B ^ 12)⁻¹)) from @Rules.neg_rule (2 * (p.B ^ 12)⁻¹)),
              (show (aux1_6 : ℝ) = (aux1_9 + (-aux1_10)) from @Rules.sub_rule ((v - a) / (v - u)) ((1 / (↑q : ℝ) : ℝ))),
              (show ((2 * (p.B ^ 12)⁻¹) : ℝ) = (2 * ((p.B ^ 12)⁻¹)) from @Rules.Scale.linear (2 * (p.B ^ 12)⁻¹)
              ((p.B ^ 12)⁻¹) false 2 0 (@Rules.Scale.left 2 ((p.B ^ 12)⁻¹) false 2 1 (@Rules.Scale.nat 2))),
              (show (aux1_7 : ℝ) = (1 + (-aux1_11)) from @Rules.sub_rule 1 ((1 / (2 * (↑q : ℝ)) : ℝ))),
              (show (aux1_8 : ℝ) = (1 + (-aux1_9)) from @Rules.sub_rule 1 ((v - a) / (v - u))),
              (show (aux1_10 : ℝ) = (((↑q : ℝ)⁻¹ : ℝ)) from @Rules.Scale.linear aux1_10 (((↑q : ℝ)⁻¹ : ℝ)) false 1 0
              (@Rules.Scale.left 1 (((↑q : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one)),
              (show (aux1_11 : ℝ) = aux1_1 from @Rules.Scale.linear aux1_11 aux1_1 false 1 0
              (@Rules.Scale.left 1 aux1_1 false 1 1 @Rules.Scale.one)), (show (((0 : ℝ)) : ℝ) < ((p.B ^ 12)⁻¹)
              from aux1_12.2.1 (aux1_13.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_15 p.B_ge))),
              (show ((8 * ((p.B ^ 12)⁻¹)) : ℝ) < (((↑q : ℝ)⁻¹ : ℝ)) from @RealTerm.notLe (((↑q : ℝ)⁻¹ : ℝ)) (8 * ((p.B ^ 12)⁻¹))
              (@revLe (@RealTerm.le (((↑q : ℝ)⁻¹ : ℝ)) (8 * ((p.B ^ 12)⁻¹))) aux1_0 (aux1_16 + (3 * (@Rules.L true 2)))
              (@Rules.compareLe true false false 0 3 (((↑q : ℝ)⁻¹ : ℝ)) ((p.B ^ 12)⁻¹) (aux1_3.2.1 aux1_4))
              (show ((aux1_16 + (3 * (@Rules.L true 2))) : ℝ) < aux1_0 from by linarith only [
              (show (aux1_18 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_17 p.B p.q_bound
              (show (((0 : ℝ)) : ℝ) < aux1_17 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_4),
              (show (aux1_17 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_17
              (((↑q : ℝ) : ℝ)) false 100 0 aux1_19)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
              (show (aux1_16 : ℝ) = (-aux1_20) from aux1_12.1), (show (aux1_21 : ℝ) = (@Rules.L true 2) from aux1_22),
              (show (aux1_0 : ℝ) = (-aux1_23) from aux1_3.1), (show (aux1_20 : ℝ) = (12 * (@Rules.L true p.B)) from aux1_13.2.1),
              (show (aux1_25 : ℝ) = aux1_24 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_14),
              (show (aux1_24 : ℝ) = ((4 * aux1_21) + aux1_26) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
              (show (aux1_28 : ℝ) = ((2 * aux1_21) + aux1_27) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
              (show (aux1_26 : ℝ) = (4 * aux1_29) from @Rules.Scale.Kpower true 625 4 5 rfl),
              (show (aux1_27 : ℝ) = (2 * aux1_29) from @Rules.Scale.Kpower true 25 2 5 rfl),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_29) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show (aux1_25 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_15),
              (show (aux1_18 : ℝ) = (aux1_23 + aux1_28) from (@Rules.Scale.lift true aux1_17
              (((↑q : ℝ) : ℝ)) false 100 1 aux1_19 rfl).1 aux1_4)])))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [normalize0, (show (aux1_21 : ℝ) = (@Rules.L true 2) from aux1_22),
              (show (aux1_0 : ℝ) = (-aux1_23) from aux1_3.1), (show (aux1_2 : ℝ) = (-aux1_30) from
              (@Rules.inv_rules true ((2 * (↑q : ℝ) : ℝ))).1), (show (aux1_30 : ℝ) = (aux1_23 + aux1_21) from
              (@Rules.Scale.lift true ((2 * (↑q : ℝ) : ℝ)) (((↑q : ℝ) : ℝ)) false 2 1
              (@Rules.Scale.left 2 (((↑q : ℝ) : ℝ)) false 2 1 (@Rules.Scale.nat 2)) rfl).1 aux1_4)])⟩)

variable {p}

namespace Bin

/- Clock slope interval of a regular bin. -/
def reg.clockSector {i : p.Bin} (hi : i.reg) : ClockSector where
  lo := i.lo
  hi := i.hi
  sep := hi.lo_lt_hi

theorem reg.clockSector_iff {i : p.Bin} (hi : i.reg) {P : Plane} :
    hi.clockSector.interior P ↔ P ∈ i.sector :=
  hi.sector_iff.symm

set_option maxRecDepth 10000 in
theorem reg.seedBound {i : p.Bin} (hi : i.reg) :
    hi.clockSector.MBound p.seedM := by
  have hU : p.U ≤ p.seedM := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 210);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 130);
                              let aux1_2 := (@Rules.npowLit true p.B 210 rfl).2;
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
                                  from @liftLt true (p.B ^ 210) (p.B ^ 130)
                                  (@Asym.realNLe (p.B ^ 130) (p.B ^ 210) premise1) (aux1_2.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_4 p.B_ge))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_0 : ℝ) = (210 * (@Rules.L true p.B)) from aux1_2.2.1),
                                  (show (aux1_1 : ℝ) = (130 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 130 rfl).2).2).1),
                                  (show (aux1_6 : ℝ) = aux1_5 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_3),
                                  (show (aux1_5 : ℝ) = ((4 * aux1_7) + aux1_8)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_7 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_8 : ℝ) = (4 * aux1_9) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_9) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_6 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_4)]))
  exact ⟨(neg_le_neg hU).trans hi.neg_U_le_lo, hi.hi_le_U.trans hU⟩

/- A retained triple gives a clock triple. -/
set_option maxRecDepth 10000 in
theorem Retain.toClock {x y w : p.Bin} (h : x.Retain y w p.k) (hk : p.k = q) :
    ClockTriple q p.seedM h.regX.clockSector h.regY.clockSector h.regW.clockSector := by
  have hx : x.hi ∈ x.I := ⟨h.regX.lo_lt_hi.le, le_rfl⟩
  have hy : y.lo ∈ y.I := ⟨le_rfl, h.regY.lo_lt_hi.le⟩
  have hg : p.g ≤ y.lo - x.hi := gap h.1 h.2.1 hx hy
  have hlen : p.mesh ≤ (y.lo - x.hi) / (q : ℝ) ^ 2 := by
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (100 * (↑q : ℝ) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
            (@Rules.Scale.nat 2))]) (@Asym.natLe 2 q p.q_ge);
        let aux1_3 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
        let aux1_4 : ℝ := @Rules.L true (p.B ^ 200);
        let aux1_5 : ℝ := @Rules.L true ((p.B ^ 200)⁻¹);
        let aux1_6 := @Rules.inv_rules true (p.B ^ 200);
        let aux1_7 : ℝ := @Rules.L true ((p.B ^ 250)⁻¹);
        let aux1_8 : ℝ := @Rules.L true (p.B ^ 250);
        let aux1_9 := (@Rules.npowLit true p.B 200 rfl).2;
        let aux1_10 : ℝ := @Rules.L true (((↑q : ℝ) ^ 2 : ℝ));
        let aux1_11 : ℝ := (((↑q : ℝ) ^ 2)⁻¹ : ℝ);
        let aux1_12 : ℝ := @Rules.L true aux1_11;
        let aux1_13 := @Rules.inv_rules true (((↑q : ℝ) ^ 2 : ℝ));
        let aux1_14 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
        let aux1_15 := (@Rules.npowLit true (((↑q : ℝ) : ℝ)) 2 rfl).2;
        let aux1_16 : ℝ := @Rules.Scale.K true 10000 1;
        let aux1_17 : ℝ := @Rules.L true (10 ^ 4);
        let aux1_18 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux1_19 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_20 : ℝ := @Rules.Scale.K true 625 1;
        let aux1_21 : ℝ := @Rules.Scale.K true 25 1;
        let aux1_22 : ℝ := @Rules.Scale.K true 100 1;
        let aux1_23 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_24 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_18)];
        let aux1_25 : ℝ := @Rules.L true (y.lo - x.hi);
        let aux1_26 := aux1_6.2.1 (aux1_9.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_24 p.B_ge));
        let aux1_27 : ℝ := @Rules.L true p.mesh;
        let aux1_28 : ℝ := ((y.lo - x.hi) * ((↑q : ℝ) ^ 2)⁻¹ : ℝ);
        let aux1_29 := @Rules.mul_rules true (y.lo - x.hi) aux1_11;
        let aux1_30 := @Asym.realNLe p.mesh (((y.lo - x.hi) / (↑q : ℝ) ^ 2 : ℝ)) premise1;
        let aux1_31 : ℝ := @Rules.L true aux1_28;
        let aux1_32 := aux1_29.1 (@chainSW ((0 : ℝ)) ((p.B ^ 200)⁻¹) (y.lo - x.hi) aux1_26 hg) (aux1_13.2.1 (aux1_15.1 aux1_2));
        show False from by linarith only [(show (aux1_1 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_0 p.B p.q_bound
            (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_2),
            (show (aux1_0 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_0 (((↑q : ℝ) : ℝ)) false 100 0 aux1_3)])),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
            (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_5 : ℝ) = (-aux1_4) from aux1_6.1),
            (show (aux1_7 : ℝ) = (-aux1_8) from (@Rules.inv_rules true (p.B ^ 250)).1),
            (show (aux1_4 : ℝ) = (200 * (@Rules.L true p.B)) from aux1_9.2.1),
            (show (aux1_8 : ℝ) = (250 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 250 rfl).2).2).1),
            (show (aux1_12 : ℝ) = (-aux1_10) from aux1_13.1), (show (aux1_10 : ℝ) = (2 * aux1_14) from aux1_15.2.1),
            (show (aux1_17 : ℝ) = aux1_16 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_18),
            (show (aux1_16 : ℝ) = ((4 * aux1_19) + aux1_20) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
            (show (aux1_22 : ℝ) = ((2 * aux1_19) + aux1_21) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
            (show (aux1_19 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
            (show (aux1_20 : ℝ) = (4 * aux1_23) from @Rules.Scale.Kpower true 625 4 5 rfl),
            (show (aux1_21 : ℝ) = (2 * aux1_23) from @Rules.Scale.Kpower true 25 2 5 rfl),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_23) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
            (show (aux1_17 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_24),
            (show (aux1_1 : ℝ) = (aux1_14 + aux1_22) from (@Rules.Scale.lift true aux1_0
            (((↑q : ℝ) : ℝ)) false 100 1 aux1_3 rfl).1 aux1_2), (show (aux1_5 : ℝ) ≤ aux1_25
            from @liftLe true ((p.B ^ 200)⁻¹) (y.lo - x.hi) hg aux1_26), (show (aux1_27 : ℝ) ≤ aux1_7
            from @liftLe true p.mesh ((p.B ^ 250)⁻¹) (mesh_le p) (@chainWS ((0 : ℝ)) aux1_28 p.mesh (aux1_29.2.2.2.2.1
            (@chainWW ((0 : ℝ)) ((p.B ^ 200)⁻¹) (y.lo - x.hi) (aux1_6.2.2.2.1 ((@Rules.powEvenRules p.B 200
            (@Rules.powEven 100)).1)) hg) (aux1_13.2.2.2.1 ((@Rules.powEvenRules (((↑q : ℝ) : ℝ)) 2
            (@Rules.powEven 1)).1))) aux1_30)), (show (aux1_31 : ℝ) < aux1_27 from @liftLt true aux1_28 p.mesh aux1_30 aux1_32),
            (show (aux1_31 : ℝ) = (aux1_25 + aux1_12) from aux1_29.2.2.2.2.2.2.2.2.2.2.1 aux1_32)]))
  refine ⟨h.regX.seedBound, h.regY.seedBound, h.regW.seedBound, ?_,
    h.regX.length.le.trans hlen, h.regY.length.le.trans hlen, fun a ha ↦ ?_⟩
  · apply le_trans _ hg
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 200)⁻¹);
        let aux1_1 : ℝ := @Rules.L true (1 * (p.B ^ 210)⁻¹);
        let aux1_2 := @Rules.inv_rules true (p.B ^ 200);
        let aux1_3 := (@Rules.npowLit true p.B 200 rfl).2;
        let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
        let aux1_6 : ℝ := @Rules.L true (p.B ^ 200);
        let aux1_7 : ℝ := @Rules.L true ((p.B ^ 210)⁻¹);
        let aux1_8 : ℝ := @Rules.L true (p.B ^ 210);
        let aux1_9 : ℝ := @Rules.Scale.K true 10000 1;
        let aux1_10 : ℝ := @Rules.L true (10 ^ 4);
        let aux1_11 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_12 : ℝ := @Rules.Scale.K true 625 1;
        let aux1_13 : ℝ := @Rules.Scale.K true 5 1;
        show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1 from @liftLt true ((p.B ^ 200)⁻¹) (1 * (p.B ^ 210)⁻¹)
            (@Asym.realNLe (1 / p.B ^ 210) ((p.B ^ 200)⁻¹) premise1) (aux1_2.2.1 (aux1_3.1
            (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge)))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
            (show (aux1_0 : ℝ) = (-aux1_6) from aux1_2.1), (show (aux1_1 : ℝ) = aux1_7
            from @Rules.compareEq true (1 * (p.B ^ 210)⁻¹) ((p.B ^ 210)⁻¹) (@Rules.Scale.linear (1 * (p.B ^ 210)⁻¹)
            ((p.B ^ 210)⁻¹) false 1 0 (@Rules.Scale.left 1 ((p.B ^ 210)⁻¹) false 1 1 @Rules.Scale.one))),
            (show (aux1_6 : ℝ) = (200 * (@Rules.L true p.B)) from aux1_3.2.1),
            (show (aux1_7 : ℝ) = (-aux1_8) from (@Rules.inv_rules true (p.B ^ 210)).1),
            (show (aux1_8 : ℝ) = (210 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 210 rfl).2).2).1),
            (show (aux1_10 : ℝ) = aux1_9 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
            (show (aux1_9 : ℝ) = ((4 * aux1_11) + aux1_12) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
            (show (aux1_11 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
            (show (aux1_12 : ℝ) = (4 * aux1_13) from @Rules.Scale.Kpower true 625 4 5 rfl),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
            (show (aux1_10 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5)]))
  · have hr := h.stable hx hy ha
    rw [hk] at hr
    exact ratio p hg hr

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/- ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

namespace Extract

/- First factors: at most two per sector (one per branch). -/
abbrev Keys (p : Params q) := Bool × {i : p.Bin // i.reg}

/- Slope sector for a key. -/
noncomputable def sector (a : Keys p) : ClockSector :=
  a.2.2.clockSector

theorem overlap (P : Plane) :
    Nat.card {a : Keys p // (sector a).interior P} ≤ 2 := by
  let f (a : {a : Keys p // (sector a).interior P}) := a.val.1
  have inj : Function.Injective f := by
    rintro ⟨⟨b, i, hi⟩, hiP⟩ ⟨⟨c, j, hj⟩, hjP⟩ h
    refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
    exact Params.Bin.eq_of_sector (hi.clockSector_iff.mp hiP) (hj.clockSector_iff.mp hjP)
  simpa using Nat.card_le_card_of_injective f inj

/- Output packets: one per retained triple, per branch. -/
abbrev Triples (p : Params q) :=
  {t : p.Bin × p.Bin × p.Bin // t.1.Retain t.2.1 t.2.2 p.k}

open scoped Classical in
set_option maxRecDepth 80000 in
theorem card_le (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    Fintype.card (Keys p) ≤ m ^ C ∧ Fintype.card (Bool × Triples p) ≤ m ^ C := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑(Fintype.card p.Bin) : ℝ) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := @Rules.L true (p.B ^ 381);
        let aux1_3 : ℝ := ((↑2 : ℝ) * (↑(Fintype.card p.Bin) : ℝ) : ℝ);
        let aux1_4 : ℝ := ((↑(2 * Fintype.card p.Bin) : ℝ) : ℝ);
        let aux1_5 : ℝ := ((↑(m ^ C) : ℝ) : ℝ);
        let aux1_6 := (@Asym.natNLe (2 * Fintype.card p.Bin) (m ^ C) premise1).1;
        let aux1_7 := @Rules.nat_mul 2 (Fintype.card p.Bin);
        let aux1_8 := @Rules.Scale.left (((↑2 : ℝ) : ℝ)) aux1_0 false 2 1 (@Rules.Scale.nat 2);
        let aux1_9 := show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_3
            from @chainSW ((0 : ℝ)) aux1_4 aux1_3 (@chainWS ((0 : ℝ)) aux1_5 aux1_4 ((@Rules.nat_rules (m ^ C)).1) aux1_6)
            (@RealTerm.eqLe aux1_4 aux1_3 aux1_7)), (show (aux1_3 : ℝ) = (2 * aux1_0)
            from @Rules.Scale.linear aux1_3 aux1_0 false 2 0 aux1_8)];
        let aux1_10 : ℝ := @Rules.L true (p.B ^ 2000);
        let aux1_11 := (@Rules.npowLit true p.B 2000 rfl).2;
        let aux1_12 : ℝ := @Rules.L true (((↑m : ℝ) ^ C : ℝ));
        let aux1_13 : ℝ := @Rules.L true aux1_5;
        let aux1_14 : ℝ := @Rules.L true aux1_4;
        let aux1_15 : ℝ := @Rules.L true aux1_3;
        let aux1_16 : ℝ := @Rules.Scale.K true 10000 1;
        let aux1_17 : ℝ := @Rules.L true (10 ^ 4);
        let aux1_18 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux1_19 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_20 : ℝ := @Rules.Scale.K true 625 1;
        let aux1_21 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_22 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_18)];
        let aux1_23 := aux1_11.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_22 p.B_ge);
        show False from by linarith only [(show (aux1_1 : ℝ) ≤ aux1_2 from @liftLe true aux1_0 (p.B ^ 381)
            (Params.card_bin_le p) aux1_9), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
            (show (aux1_10 : ℝ) = (2000 * (@Rules.L true p.B)) from aux1_11.2.1),
            (show (aux1_2 : ℝ) = (381 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 381 rfl).2).2).1),
            (show (aux1_13 : ℝ) = aux1_12 from @Rules.compareEq true aux1_5 (((↑m : ℝ) ^ C : ℝ)) (@Rules.nat_pow m C)),
            (show (aux1_14 : ℝ) = aux1_15 from @Rules.compareEq true aux1_4 aux1_3 aux1_7),
            (show (aux1_17 : ℝ) = aux1_16 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_18),
            (show (aux1_16 : ℝ) = ((4 * aux1_19) + aux1_20) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
            (show (aux1_19 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
            (show (aux1_20 : ℝ) = (4 * aux1_21) from @Rules.Scale.Kpower true 625 4 5 rfl),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_21) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
            (show (aux1_17 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_22),
            (show (aux1_15 : ℝ) = (aux1_1 + aux1_19) from (@Rules.Scale.lift true aux1_3 aux1_0 false 2 1 aux1_8 rfl).1 aux1_9),
            (show (aux1_10 : ℝ) ≤ aux1_12 from @liftLe true (p.B ^ 2000) (((↑m : ℝ) ^ C : ℝ)) hsize aux1_23),
            (show (aux1_13 : ℝ) < aux1_14 from @liftLt true aux1_5 aux1_4 aux1_6 (@chainSW ((0 : ℝ)) (((↑m : ℝ) ^ C : ℝ)) aux1_5
            (@chainSW ((0 : ℝ)) (p.B ^ 2000) (((↑m : ℝ) ^ C : ℝ)) aux1_23 hsize) (@RealTerm.eqGe aux1_5 (((↑m : ℝ) ^ C : ℝ))
            (@Rules.nat_pow m C))))]))
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [Fintype.card_prod, Fintype.card_prod]
    exact (Classical.byContradiction (fun premise1
        => let aux1_0 : ℝ := ((↑(Fintype.card p.Bin) : ℝ) * (↑(Fintype.card p.Bin) : ℝ) : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := ((↑(Fintype.card p.Bin) : ℝ) : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 : ℝ := ((↑(Fintype.card p.Bin) : ℝ) * ((↑(Fintype.card p.Bin) : ℝ) * (↑(Fintype.card p.Bin) : ℝ)) : ℝ);
        let aux1_5 : ℝ := ((↑(Fintype.card p.Bin) : ℝ) * (↑(Fintype.card p.Bin * Fintype.card p.Bin) : ℝ) : ℝ);
        let aux1_6 : ℝ := ((↑(Fintype.card p.Bin * (Fintype.card p.Bin * Fintype.card p.Bin)) : ℝ) : ℝ);
        let aux1_7 : ℝ := ((↑2 : ℝ) * (↑(Fintype.card p.Bin * (Fintype.card p.Bin * Fintype.card p.Bin)) : ℝ) : ℝ);
        let aux1_8 : ℝ := ((↑(2 * (Fintype.card p.Bin * (Fintype.card p.Bin * Fintype.card p.Bin))) : ℝ) : ℝ);
        let aux1_9 : ℝ := ((↑(m ^ C) : ℝ) : ℝ);
        let aux1_10 := (@Asym.natNLe (2 * (Fintype.card p.Bin * (Fintype.card p.Bin * Fintype.card p.Bin))) (m ^ C) premise1).1;
        let aux1_11 := @Rules.nat_mul 2 (Fintype.card p.Bin * (Fintype.card p.Bin * Fintype.card p.Bin));
        let aux1_12 := @Rules.Scale.left (((↑2 : ℝ) : ℝ)) aux1_6 false 2 1 (@Rules.Scale.nat 2);
        let aux1_13 := show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_7
            from @chainSW ((0 : ℝ)) aux1_8 aux1_7 (@chainWS ((0 : ℝ)) aux1_9 aux1_8 ((@Rules.nat_rules (m ^ C)).1) aux1_10)
            (@RealTerm.eqLe aux1_8 aux1_7 aux1_11)), (show (aux1_7 : ℝ) = (2 * aux1_6)
            from @Rules.Scale.linear aux1_7 aux1_6 false 2 0 aux1_12)];
        let aux1_14 : ℕ := Fintype.card p.Bin * Fintype.card p.Bin;
        let aux1_15 := @Rules.nat_mul (Fintype.card p.Bin) aux1_14;
        let aux1_16 := @chainSW ((0 : ℝ)) aux1_6 aux1_5 aux1_13 (@RealTerm.eqLe aux1_6 aux1_5 aux1_15);
        let aux1_17 : ℝ := ((↑(Fintype.card p.Bin * Fintype.card p.Bin) : ℝ) : ℝ);
        let aux1_18 := @Rules.nat_mul (Fintype.card p.Bin) (Fintype.card p.Bin);
        let aux1_19 : ℝ := @Rules.L true (p.B ^ 2000);
        let aux1_20 := (@Rules.npowLit true p.B 2000 rfl).2;
        let aux1_21 : ℝ := @Rules.L true (p.B ^ 381);
        let aux1_22 : ℝ := @Rules.L true (((↑m : ℝ) ^ C : ℝ));
        let aux1_23 : ℝ := @Rules.L true aux1_9;
        let aux1_24 : ℝ := @Rules.L true aux1_8;
        let aux1_25 : ℝ := @Rules.L true aux1_7;
        let aux1_26 : ℝ := @Rules.L true aux1_6;
        let aux1_27 : ℝ := @Rules.L true aux1_5;
        let aux1_28 : ℝ := @Rules.L true aux1_17;
        let aux1_29 : ℝ := @Rules.Scale.K true 10000 1;
        let aux1_30 : ℝ := @Rules.L true (10 ^ 4);
        let aux1_31 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux1_32 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_33 : ℝ := @Rules.Scale.K true 625 1;
        let aux1_34 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_35 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_31)];
        let aux1_36 := ((((((@Rules.mul_rules true aux1_2 aux1_17).2).2).2).2).2).2;
        let aux1_37 := aux1_20.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_35 p.B_ge);
        show False from by linarith only [(show (aux1_1 : ℝ) = (aux1_3 + aux1_3)
            from (((((((((((@Rules.mul_rules true aux1_2 aux1_2).2).2).2).2).2).2).2).2).2).2).1
            (@RealTerm.notLe aux1_0 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_0 ((0 : ℝ))) aux1_4 ((0 : ℝ))
            (((((((@Rules.mul_rules true aux1_2 aux1_0).2).2).2).2).2).1 ((@Rules.nat_rules (Fintype.card p.Bin)).1))
            (@chainSW ((0 : ℝ)) aux1_5 aux1_4 aux1_16 (@RealTerm.eqLe aux1_5 aux1_4
            (@Monomial.Proof.dist aux1_2 aux1_17 aux1_0 aux1_5 aux1_4 (@Monomial.Proof.rfl' aux1_5)
            (@Monomial.Proof.rfl' aux1_4) aux1_18)))))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
            (show (aux1_19 : ℝ) = (2000 * (@Rules.L true p.B)) from aux1_20.2.1),
            (show (aux1_21 : ℝ) = (381 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 381 rfl).2).2).1),
            (show (aux1_23 : ℝ) = aux1_22 from @Rules.compareEq true aux1_9 (((↑m : ℝ) ^ C : ℝ)) (@Rules.nat_pow m C)),
            (show (aux1_24 : ℝ) = aux1_25 from @Rules.compareEq true aux1_8 aux1_7 aux1_11),
            (show (aux1_26 : ℝ) = aux1_27 from @Rules.compareEq true aux1_6 aux1_5 aux1_15),
            (show (aux1_28 : ℝ) = aux1_1 from @Rules.compareEq true aux1_17 aux1_0 aux1_18),
            (show (aux1_30 : ℝ) = aux1_29 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_31),
            (show (aux1_29 : ℝ) = ((4 * aux1_32) + aux1_33) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
            (show (aux1_32 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
            (show (aux1_33 : ℝ) = (4 * aux1_34) from @Rules.Scale.Kpower true 625 4 5 rfl),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_34) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
            (show (aux1_30 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_35),
            (show (aux1_27 : ℝ) = (aux1_3 + aux1_28) from aux1_36.2.2.2.2.1 aux1_16),
            (show (aux1_25 : ℝ) = (aux1_26 + aux1_32) from (@Rules.Scale.lift true aux1_7 aux1_6 false 2 1 aux1_12 rfl).1 aux1_13),
            (show (aux1_19 : ℝ) ≤ aux1_22 from @liftLe true (p.B ^ 2000) (((↑m : ℝ) ^ C : ℝ)) hsize aux1_37),
            (show (aux1_3 : ℝ) ≤ aux1_21 from @liftLe true aux1_2 (p.B ^ 381) (Params.card_bin_le p)
            (@RealTerm.notLe aux1_2 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_2 ((0 : ℝ))) aux1_5 ((0 : ℝ)) (@skipGuard
            (@RealTerm.le aux1_2 ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux1_17)
            (@RealTerm.le aux1_5 ((0 : ℝ))) aux1_36.1 ((@Rules.nat_rules aux1_14).1)) aux1_16))),
            (show (aux1_23 : ℝ) < aux1_24 from @liftLt true aux1_9 aux1_8 aux1_10 (@chainSW ((0 : ℝ)) (((↑m : ℝ) ^ C : ℝ)) aux1_9
            (@chainSW ((0 : ℝ)) (p.B ^ 2000) (((↑m : ℝ) ^ C : ℝ)) aux1_37 hsize) (@RealTerm.eqGe aux1_9 (((↑m : ℝ) ^ C : ℝ))
            (@Rules.nat_pow m C))))]))

variable {walls : Walls p}

/- Seed wall bound from the pulse wall bound. -/
theorem wall (walls : Walls p) {i : p.Bin} (hi : i.reg)
    (P : Plane) (hp : ¬ hi.clockSector.interior P) :
    p.seedM ^ 10 * ‖P‖ ≤ (walls.poly i).support P :=
  (mul_le_mul_of_nonneg_right p.seedM_pow_le (norm_nonneg _)).trans
    (walls.wall i P (hp <| hi.clockSector_iff.mpr ·))

section Projection

open Filter

variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}

/- In the horizontal strip, a packet passes if rigidly outside its sector. -/
theorem pass (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hh : P.ClockHoriz)
    (hout : ∀ᶠ r in P.rigid, r ∉ i.sector) :
    A.Pass m (t.eval z) P := by
  intro hp
  obtain ⟨r, hsup, hr, hr'⟩ :=
    ((ht.eventually_support_le hz hp).and
      ((Momentum.stable_clockHoriz.eventually hh).and hout)).exists
  have heta : p.eta ≤ 0.9 := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 2);
                              let aux1_2 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_3 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                              let aux1_4 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_5 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_6 : ℝ := @Rules.Scale.K true 9 10;
                              let aux1_7 : ℝ := @Rules.Scale.K true 9 1;
                              let aux1_8 : ℝ := @Rules.Scale.K true 3 1;
                              let aux1_9 : ℝ := @Rules.Scale.K true 10 1;
                              let aux1_10 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_11 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_12 := @Rules.Scale.decimal 9 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) ≤ (-(2 * 1)) from by linarith only [
                                  (show ((2 * 1) : ℝ) ≤ aux1_1 from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true p.B) from @chainWW 1 aux1_2 (@Rules.L true p.B) (@chainWW 1
                                  (@Rules.L true 2) aux1_2 (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_3)
                                  (@liftLe true 2 (((↑p.k : ℝ) : ℝ)) aux1_4 aux1_5)) (@liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_5 aux1_4))),
                                  (show (aux1_1 : ℝ) = (2 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 2 rfl).2).2).1)]),
                                  (show (aux1_0 : ℝ) = (-aux1_1) from (@Rules.inv_rules true (p.B ^ 2)).1)]),
                                  (show ((-(41 * 1)) : ℝ) ≤ (256 * (@Rules.L true 0.9)) from by linarith only [
                                  (show ((-(41 * 1)) : ℝ) ≤ (256 * aux1_6) from by linarith only [
                                  (show ((405 * 1) : ℝ) ≤ (128 * aux1_7) from by linarith only [
                                  (show ((405 * 1) : ℝ) ≤ (256 * aux1_8) from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_3),
                                  (show ((405 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_8) from
                                  (@Rules.Scale.enclose true 3 256 405 406 rfl rfl).1)]),
                                  (show (aux1_7 : ℝ) = (2 * aux1_8) from @Rules.Scale.Kpower true 9 2 3 rfl)]),
                                  (show ((256 * aux1_9) : ℝ) ≤ (851 * 1) from by
                                  have normalize0 := (show (aux1_9 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_10) + aux1_11)
                                      from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
                                  simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                                  linarith only [(show (aux1_10 : ℝ) ≤ 1 from @chainWW aux1_10 (@Rules.L true 2) 1
                                      (@RealTerm.eqLe aux1_10 (@Rules.L true 2) (@Rules.Scale.K2 true)) (@RealTerm.eqLe
                                      (@Rules.L true 2) 1 aux1_3)), (show ((256 * aux1_11) : ℝ) ≤ (595 * 1) from by linarith only [
                                      (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_3),
                                      (show ((256 * aux1_11) : ℝ) ≤ (595 * (@Rules.L true 2)) from
                                      (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).2)]), normalize0]),
                                      (show (aux1_6 : ℝ) = (aux1_7 + (-aux1_9)) from @Rules.Scale.Kdiv true 9 10 rfl)]),
                                      (show ((@Rules.L true 0.9) : ℝ) = aux1_6
                                      from @Rules.Scale.liftUnit true 0.9 false 9 10 aux1_12)]),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                      (show ((@Rules.L true 0.9) : ℝ) < aux1_0 from @liftLt true 0.9 ((p.B ^ 2)⁻¹)
                                      (@Asym.realNLe ((p.B ^ 2)⁻¹) 0.9 premise1) (show (((0 : ℝ)) : ℝ) < 0.9 from by linarith only [
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                      (show ((10 * 0.9) : ℝ) = (9 * 1) from @Rules.Scale.linear 0.9 1 false 9 9 aux1_12)]))]))
  exact hr' <| (walls.wall i).sector
    (heta.trans (Momentum.clockHoriz_of.mp hr).1)
    (hsup.trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
                        let aux1_1 := @Asym.natLe 2 q p.q_ge;
                        let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                            (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                        let aux1_3 : ℝ := @Rules.Scale.K true 100 1;
                        let aux1_4 : ℝ := @Rules.Scale.K true 2 1;
                        let aux1_5 : ℝ := @Rules.Scale.K true 25 1;
                        let aux1_6 : ℝ := @Rules.Scale.K true 5 1;
                        let aux1_7 : ℝ := (100 * (↑q : ℝ) : ℝ);
                        let aux1_8 : ℝ := @Rules.L true aux1_7;
                        let aux1_9 : ℝ := @Rules.L true (p.B ^ 4);
                        let aux1_10 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_2 aux1_1;
                        let aux1_11 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
                        show False from by linarith only [(show (1 : ℝ) ≤ aux1_0 from @chainWW 1 (@Rules.L true 2) aux1_0
                            (@RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                            (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)) (@liftLe true 2 (((↑q : ℝ) : ℝ)) aux1_1 aux1_2)),
                            (show ((425 * 1) : ℝ) ≤ (64 * aux1_3) from by linarith only [
                            (show (1 : ℝ) ≤ aux1_4 from @chainWW 1 (@Rules.L true 2) aux1_4 (@RealTerm.eqGe (@Rules.L true 2) 1
                            (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)) (@RealTerm.eqGe aux1_4
                            (@Rules.L true 2) (@Rules.Scale.K2 true))), (show ((297 * 1) : ℝ) ≤ (64 * aux1_5)
                            from by linarith only [(show ((297 * 1) : ℝ) ≤ (128 * aux1_6) from by linarith only [
                            (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                            (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)),
                            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_6) from
                            (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)]),
                            (show (aux1_5 : ℝ) = (2 * aux1_6) from @Rules.Scale.Kpower true 25 2 5 rfl)]),
                            (show (aux1_3 : ℝ) = ((2 * aux1_4) + aux1_5) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl)]),
                            (show ((1048576 * aux1_8) : ℝ) < (4194307 * 1) from by linarith only [
                            (show ((1048576 * (@Rules.L true p.B)) : ℝ) < (4194307 * 1) from by linarith only [
                            (show ((262144 * aux1_9) : ℝ) < (4194307 * 1) from by linarith only [
                            (show ((4 * (p.B ^ 4)) : ℝ) < (3 * 1) from by linarith only [
                            (show ((4 * (3 * 4⁻¹)) : ℝ) ≤ (3 * 1) from @RealTerm.eqLe (4 * (3 * 4⁻¹)) (3 * 1)
                            (@Rules.Scale.linear (3 * 4⁻¹) 1 false 3 3 (@Rules.Scale.mul 3 4⁻¹ false 3 1 false 1 4
                            (@Rules.Scale.nat 3) (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4))))),
                            (show ((p.B ^ 4) : ℝ) < (3 * 4⁻¹) from @Asym.realNLe (3 / 4) (p.B ^ 4) premise1)]),
                            (show ((65536 * aux1_9) : ℝ) < ((p.B ^ 4) + (1048576 * 1))
                            from ((@Rules.log_rules true (p.B ^ 4)).2).1 ((@Rules.powEvenRules p.B 4 (@Rules.powEven 2)).1))]),
                            (show (aux1_9 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1)]),
                            (show (aux1_8 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_7 p.B p.q_bound
                            (show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [
                            (show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_10),
                            (show (aux1_7 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_7
                            (((↑q : ℝ) : ℝ)) false 100 0 aux1_11)]))]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                            (show (aux1_8 : ℝ) = (aux1_0 + aux1_3) from (@Rules.Scale.lift true aux1_7
                            (((↑q : ℝ) : ℝ)) false 100 1 aux1_11 rfl).1 aux1_10)]))))

/- In particular, packet localization. -/
theorem localize (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hi : i.reg) (hh : P.ClockHoriz)
    (hp : ¬ hi.clockSector.Endpoint P) :
    A.Pass m (t.eval z) P := by
  apply pass ht hz hh
  filter_upwards [Momentum.stable_clockHoriz.eventually hh,
    hi.clockSector.stable_endpoint.not.eventually hp] with r hr hr' hr''
  exact hr' (ClockSector.endpoint_of.mpr
    ⟨Momentum.clockHoriz_of.mp hr, hi.clockSector_iff.mpr hr''⟩)

/- Projected product rule, for any such splitting. -/
theorem agree (ht : t.Available V)
    {z : p.Bin → Sig n E (𝓞 K)} {x y : Sig n E (𝓞 K)}
    (hs : ∑ i, z i = x * y) (hz : ∀ i, Held V (walls.poly i) (z i))
    {i : p.Bin} (hi : i.reg)
    (j : Fin n) (hp : hi.clockSector.Endpoint P) :
    A.Pass m (t.eval (z i j - x j * y j)) P := by
  classical
  have he : z i j - x j * y j = -(∑ l ∈ Finset.univ.erase i, z l j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), neg_sub, ← Finset.sum_apply, hs]
    rfl
  rw [he, map_neg, map_sum]
  refine SpectralAlgebra.Pass.neg (A.pass_sum (fun l hl ↦ pass ht (hz l j) hp.1 ?_))
  filter_upwards [hi.clockSector.stable_endpoint.eventually hp] with r hr hr'
  exact (Finset.mem_erase.mp hl).1 (Params.Bin.eq_of_sector hr'
    (hi.clockSector_iff.mp (ClockSector.endpoint_of.mp hr).2))

end Projection

open scoped Classical in
/- Write the output as a sum over triples. -/
theorem out_eq {R : Type} [CommRing R] (g : Branch p n E R) :
    g.out p.k = ∑ a : Triples p, g.w a.val.1 a.val.2.1 a.val.2.2 := by
  let s : Finset (p.Bin × p.Bin × p.Bin) := {a | a.1.Retain a.2.1 a.2.2 p.k}
  refine Eq.trans ?_ (Finset.sum_subtype s (by simp [s]) (fun a ↦ g.w a.1 a.2.1 a.2.2))
  simp only [s, Branch.out, retained, Finset.sum_filter, Fintype.sum_prod_type]

/- Extraction given packets meeting the splitting conditions.
Here `b : Bool` is the branch. We suppose any minus signs have already
been absorbed into `y` and `w`. -/
theorem of_packets
    (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    (walls : Walls p)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (hx : ∀ b i, Held V (walls.poly i) ((g b).x i))
    (hy : ∀ b i, Held V (walls.poly i) ((g b).y i))
    (hw : ∀ b i i' i'', Held V (walls.poly i'') ((g b).w i i' i''))
    (hπ : ∀ b, V.center.HoldsOn p.S (π b))
    (hs : ∀ b i i', ∑ i'', (g b).w i i' i'' = (g b).x i * (g b).y i')
    (width_x : ∀ b i j e, WidthLE ((g b).x i j e) (Real.log m ^ C))
    (width_y : ∀ b i j e, WidthLE ((g b).y i j e) (Real.log m ^ C))
    {o : Sig n E (𝓞 K)}
    (heq : o = ∑ b, scramble (π b) ((g b).out p.k)) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V o := by
  classical
  let bank : SeedBank K n E := {
    M := p.seedM
    X := Keys p
    W := Bool × Triples p
    key a := (a.1, ⟨a.2.val.1, a.2.prop.regX⟩)
    Ix := sector
    Iy a := a.2.prop.regY.clockSector
    Iw a := a.2.prop.regW.clockSector
    Ux a := walls.poly a.2.val
    Uy a := walls.poly a.2.val.2.1
    x a := (g a.1).x a.2.val
    y a := (g a.1).y a.2.val.2.1
    w a := (g a.1).w a.2.val.1 a.2.val.2.1 a.2.val.2.2
    perm a := π a.1 }
  refine ⟨bank, {
    M_lower := p.seedM_lower
    M_upper := p.seedM_le.trans hsize
    card_X := (card_le hsize).1
    card_W := (card_le hsize).2
    sectors a := a.2.prop.toClock hk
    ix_bound a := a.2.prop.seedBound
    overlap := overlap
    width_x a := width_x _ _
    width_y a := width_y _ _
    holds_x a := hx _ _
    holds_y a := hy _ _
    x_wall a := wall walls a.2.prop
    y_wall a := wall walls a.2.prop.regY
    perm_pos a := hπ _ _ p.smul_axis_mem_S
    perm_neg a := hπ _ _ p.neg_smul_axis_mem_S
    eq := ?_
    agree t ht a j P hp :=
      agree ht (hs _ _ _) (hw _ _ _) a.2.prop.regW j hp
    localize t ht a j P hh hp :=
      localize ht (hw _ _ _ _ j) a.2.prop.regW hh hp }⟩
  rw [heq]
  dsimp only [bank]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [out_eq]
  funext j e
  simp only [scramble_apply, Finset.sum_apply]

variable {R : Type} [CommRing R]

/- Fold a minus sign into a branch. -/
def flipY (g : Branch p n E R) : Branch p n E R where
  x := g.x
  y i := -g.y i
  w i j l := -g.w i j l

theorem flipY_out (g : Branch p n E R) :
    (flipY g).out p.k = -g.out p.k := by
  simp [flipY, Branch.out, Finset.sum_neg_distrib]

end Extract

open Extract

/- There is a raw seed bank for the leading output of the last multiplication. -/
theorem Fork.Final.seed
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V (lead (f.raw s.ctrl p.k)) := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  -- True = permuted branch, false = subtracted branch.
  let g : Bool → Branch p n E (𝓞 K) := fun b ↦ cond b F.fst (flipY F.snd)
  refine of_packets hk hsize s.walls g (fun b ↦ cond b s.ctrl 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|_) i
    · exact (hv.snd.held_x i).mono le_sup_right
    · exact (hv.fst.held_x i).mono le_sup_right
  · rintro (_|_) i
    · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_y i).mono le_sup_right
  · rintro (_|_) i j l
    · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_w i j l).mono le_sup_right
  · rintro (_|_)
    · exact fun z _ ↦ V.center.holds_const z 1
    · exact s.hctrl
  · rintro (_|_) i j
    · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
      rw [Finset.sum_neg_distrib, hv.snd.sum_w, mul_neg]
      rfl
    · exact hv.fst.sum_w _ _
  · rintro (_|_) i j e
    · exact (hsnd.1 i j e).1.mono hwidth
    · exact (hfst.1 i j e).1.mono hwidth
  · rintro (_|_) i j e
    · exact (hsnd.2 i j e).1.neg.mono hwidth
    · exact (hfst.2 i j e).1.mono hwidth
  · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
    exact congrArg (_ + ·) (flipY_out F.snd).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/LowBand.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

/- Use this window for both Tag and Peel. -/
def lowWindow (p : Params q) : Window p where
  left := 1 / p.k - (p.B ^ 4)⁻¹
  right := 1 / p.k + (p.B ^ 4)⁻¹
  left_bound := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                       let aux1_1 := @chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))])
                           (@Asym.natLe 2 p.k p.k_ge);
                       let aux1_2 := @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux1_1;
                       let aux1_3 := @Rules.log_one_rule true;
                       let aux1_4 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                       let aux1_5 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                       let aux1_6 : ℝ := @Rules.L true (p.B ^ 2);
                       let aux1_7 := (@Rules.inv_rules true (p.B ^ 2)).1;
                       let aux1_8 := (((@Rules.npowLit true p.B 2 rfl).2).2).1;
                       let aux1_9 : ℝ := @Rules.L true (((↑p.k : ℝ)⁻¹ : ℝ));
                       let aux1_10 := @Rules.inv_rules true (((↑p.k : ℝ) : ℝ));
                       let aux1_11 : ℝ := (1 * (↑p.k : ℝ)⁻¹ : ℝ);
                       let aux1_12 : ℝ := @Rules.L true ((p.B ^ 4)⁻¹);
                       let aux1_13 : ℝ := @Rules.L true (p.B ^ 4);
                       let aux1_14 : ℝ := @Rules.L true (10 ^ 4);
                       let aux1_15 : ℝ := @Rules.Scale.K true 10000 1;
                       let aux1_16 : ℝ := @Rules.Scale.K true 2 1;
                       let aux1_17 : ℝ := @Rules.Scale.K true 625 1;
                       let aux1_18 : ℝ := @Rules.Scale.K true 5 1;
                       let aux1_19 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                       let aux1_20 := show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (32 * aux1_14) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (32 * aux1_15) from by linarith only [
                           (show (1 : ℝ) ≤ aux1_16 from @chainWW 1 (@Rules.L true 2) aux1_16 (@RealTerm.eqGe
                           (@Rules.L true 2) 1 aux1_4) (@RealTerm.eqGe aux1_16 (@Rules.L true 2) (@Rules.Scale.K2 true))),
                           (show ((297 * 1) : ℝ) ≤ (32 * aux1_17) from by linarith only [
                           (show ((297 * 1) : ℝ) ≤ (128 * aux1_18) from by linarith only [
                           (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_4),
                           (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_18) from
                           (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)]),
                           (show (aux1_17 : ℝ) = (4 * aux1_18) from @Rules.Scale.Kpower true 625 4 5 rfl)]),
                           (show (aux1_15 : ℝ) = ((4 * aux1_16) + aux1_17) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl
                           rfl)]), (show (aux1_14 : ℝ) = aux1_15 from @Rules.Scale.liftUnit true
                           (10 ^ 4) false 10000 1 aux1_19)]), (show (aux1_14 : ℝ) ≤
                           (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge
                           (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_19)]))];
                       let aux1_21 := (((@Rules.npowLit true p.B 4 rfl).2).2).1;
                       let aux1_22 := (@Rules.inv_rules true (p.B ^ 4)).1;
                       let aux1_23 : ℝ := (1 / (↑p.k : ℝ) - (p.B ^ 4)⁻¹ : ℝ);
                       let aux1_24 := @Asym.realNLe ((p.B ^ 2)⁻¹) aux1_23 premise1;
                       let aux1_25 := @Rules.sub_rule ((1 / (↑p.k : ℝ) : ℝ)) ((p.B ^ 4)⁻¹);
                       let aux1_26 := @Rules.Scale.linear aux1_11 (((↑p.k : ℝ)⁻¹ : ℝ)) false 1 0
                           (@Rules.Scale.left 1 (((↑p.k : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one);
                       let aux1_27 := @chainSW (25 * 1) aux1_0 (@Rules.L true p.B)
                           (show ((25 * 1) : ℝ) < aux1_0 from by linarith only [(show (aux1_9 : ℝ) < (-(25 * 1))
                           from by linarith only [(show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe
                           (@Rules.L true 1) ((0 : ℝ)) aux1_3), (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe
                           (@Rules.L true 2) 1 aux1_4), (show ((aux1_9 + (25 * (@Rules.L true 2))) : ℝ) <
                           (@Rules.L true 1) from @Rules.compareLt true false false 25 0 (((↑p.k : ℝ)⁻¹ : ℝ)) 1
                           (aux1_10.2.1 aux1_1) (show ((33554432 * (((↑p.k : ℝ)⁻¹ : ℝ))) : ℝ) < 1 from by linarith only [
                           (show ((9007199254740992 * (((↑p.k : ℝ)⁻¹ : ℝ))) : ℝ) < (134217729 * 1) from by linarith only [
                           (show ((9007199254740992 * aux1_11) : ℝ) < (134217729 * 1) from by linarith only [
                           (show ((9007199254740992 * ((p.B ^ 4)⁻¹)) : ℝ) < 1
                           from @RealTerm.notLe 1 (9007199254740992 * ((p.B ^ 4)⁻¹)) (@revLe
                           (@RealTerm.le 1 (9007199254740992 * ((p.B ^ 4)⁻¹))) (@Rules.L true 1) (aux1_12 + (53 *
                           (@Rules.L true 2))) (@Rules.compareLe true false false 0 53 1 ((p.B ^ 4)⁻¹) @Rules.one_rule)
                           (show ((aux1_12 + (53 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                           (show ((8 * aux1_12) : ℝ) ≤ (-(425 * 1)) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (8 * aux1_13) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_20),
                           (show (aux1_13 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_21)]),
                           (show (aux1_12 : ℝ) = (-aux1_13) from aux1_22)]),
                           (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_4),
                           (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) aux1_3),
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                           (show ((67108864 * aux1_23) : ℝ) < 1 from by linarith only [
                           (show ((67108864 * ((p.B ^ 2)⁻¹)) : ℝ) < 1 from @RealTerm.notLe 1 (67108864 * ((p.B ^ 2)⁻¹)) (@revLe
                           (@RealTerm.le 1 (67108864 * ((p.B ^ 2)⁻¹))) (@Rules.L true 1) (aux1_5 + (26 * (@Rules.L true 2)))
                           (@Rules.compareLe true false false 0 26 1 ((p.B ^ 2)⁻¹) @Rules.one_rule)
                           (show ((aux1_5 + (26 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                           (show ((16 * aux1_5) : ℝ) ≤ (-(425 * 1)) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (16 * aux1_6) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_20),
                           (show (aux1_6 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_8)]),
                           (show (aux1_5 : ℝ) = (-aux1_6) from aux1_7)]), (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe
                           (@Rules.L true 2) 1 aux1_4), (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe
                           (@Rules.L true 1) ((0 : ℝ)) aux1_3), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                           (show (aux1_23 : ℝ) < ((p.B ^ 2)⁻¹) from aux1_24)]),
                           (show (aux1_23 : ℝ) = (aux1_11 + (-((p.B ^ 4)⁻¹))) from aux1_25)]),
                           (show (aux1_11 : ℝ) = (((↑p.k : ℝ)⁻¹ : ℝ)) from aux1_26)]),
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]),
                           (show (aux1_9 : ℝ) = (-aux1_0) from aux1_10.1)]) aux1_2;
                       let aux1_28 := @Rules.compareLt true false false 63 0 (((↑p.k : ℝ)⁻¹ : ℝ)) 1 (aux1_10.2.1 aux1_1)
                           (show ((9223372036854775808 * (((↑p.k : ℝ)⁻¹ : ℝ))) : ℝ) < 1 from by linarith only [
                           (show ((9223372036854775808 * aux1_11) : ℝ) < 1 from by linarith only [
                           (show ((18446744073709551616 * ((p.B ^ 4)⁻¹)) : ℝ) < 1
                           from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 4)⁻¹)) (@revLe
                           (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 4)⁻¹))) (@Rules.L true 1) (aux1_12 + (64 *
                           (@Rules.L true 2))) (@Rules.compareLe true false false 0 64 1 ((p.B ^ 4)⁻¹) @Rules.one_rule)
                           (show ((aux1_12 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                           (show (aux1_12 : ℝ) < (-(100 * 1)) from by linarith only [
                           (show ((100 * 1) : ℝ) < aux1_13 from by linarith only [
                           (show ((25 * 1) : ℝ) < (@Rules.L true p.B) from aux1_27),
                           (show (aux1_13 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_21)]),
                           (show (aux1_12 : ℝ) = (-aux1_13) from aux1_22)]),
                           (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_4),
                           (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) aux1_3),
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                           (show ((18446744073709551616 * aux1_23) : ℝ) < 1 from by linarith only [
                           (show ((18446744073709551616 * ((p.B ^ 2)⁻¹)) : ℝ) < 1
                           from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 2)⁻¹)) (@revLe
                           (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 2)⁻¹))) (@Rules.L true 1) (aux1_5 + (64 *
                           (@Rules.L true 2))) (@Rules.compareLe true false false 0 64 1 ((p.B ^ 2)⁻¹) @Rules.one_rule)
                           (show ((aux1_5 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                           (show (aux1_5 : ℝ) < (-(98 * 1)) from by linarith only [
                           (show ((98 * 1) : ℝ) < aux1_6 from by linarith only [(show ((49 * 1) : ℝ) <
                           (@Rules.L true p.B) from @chainSW (49 * 1) aux1_0 (@Rules.L true p.B)
                           (show ((49 * 1) : ℝ) < aux1_0 from by linarith only [(show (aux1_9 : ℝ) < (-(49 * 1))
                           from by linarith only [(show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe
                           (@Rules.L true 1) ((0 : ℝ)) aux1_3), (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe
                           (@Rules.L true 2) 1 aux1_4), (show ((aux1_9 + (49 * (@Rules.L true 2))) : ℝ) <
                           (@Rules.L true 1) from @Rules.compareLt true false false 49 0 (((↑p.k : ℝ)⁻¹ : ℝ)) 1
                           (aux1_10.2.1 aux1_1) (show ((562949953421312 * (((↑p.k : ℝ)⁻¹ : ℝ))) : ℝ) < 1 from by linarith only [
                           (show ((18446744073709551616 * (((↑p.k : ℝ)⁻¹ : ℝ))) : ℝ) < (16385 * 1) from by linarith only [
                           (show ((18446744073709551616 * aux1_11) : ℝ) < (16385 * 1) from by linarith only [
                           (show ((18446744073709551616 * ((p.B ^ 4)⁻¹)) : ℝ) < 1
                           from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 4)⁻¹)) (@revLe
                           (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 4)⁻¹))) (@Rules.L true 1) (aux1_12 + (64 *
                           (@Rules.L true 2))) (@Rules.compareLe true false false 0 64 1 ((p.B ^ 4)⁻¹) @Rules.one_rule)
                           (show ((aux1_12 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                           (show (aux1_12 : ℝ) < (-(100 * 1)) from by linarith only [
                           (show ((100 * 1) : ℝ) < aux1_13 from by linarith only [
                           (show ((25 * 1) : ℝ) < (@Rules.L true p.B) from aux1_27),
                           (show (aux1_13 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_21)]),
                           (show (aux1_12 : ℝ) = (-aux1_13) from aux1_22)]),
                           (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_4),
                           (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) aux1_3),
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                           (show ((1125899906842624 * aux1_23) : ℝ) < 1 from by linarith only [
                           (show ((1125899906842624 * ((p.B ^ 2)⁻¹)) : ℝ) < 1
                           from @RealTerm.notLe 1 (1125899906842624 * ((p.B ^ 2)⁻¹)) (@revLe
                           (@RealTerm.le 1 (1125899906842624 * ((p.B ^ 2)⁻¹))) (@Rules.L true 1) (aux1_5 + (50 *
                           (@Rules.L true 2))) (@Rules.compareLe true false false 0 50 1 ((p.B ^ 2)⁻¹) @Rules.one_rule)
                           (show ((aux1_5 + (50 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                           (show (aux1_5 : ℝ) < (-(50 * 1)) from by linarith only [
                           (show ((50 * 1) : ℝ) < aux1_6 from by linarith only [(show ((25 * 1) : ℝ) <
                           (@Rules.L true p.B) from aux1_27), (show (aux1_6 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_8)]),
                           (show (aux1_5 : ℝ) = (-aux1_6) from aux1_7)]), (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe
                           (@Rules.L true 2) 1 aux1_4), (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe
                           (@Rules.L true 1) ((0 : ℝ)) aux1_3)]))), (show (aux1_23 : ℝ) < ((p.B ^ 2)⁻¹) from aux1_24)]),
                           (show (aux1_23 : ℝ) = (aux1_11 + (-((p.B ^ 4)⁻¹))) from aux1_25)]),
                           (show (aux1_11 : ℝ) = (((↑p.k : ℝ)⁻¹ : ℝ)) from aux1_26)]),
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]),
                           (show (aux1_9 : ℝ) = (-aux1_0) from aux1_10.1)]) aux1_2),
                           (show (aux1_6 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_8)]),
                           (show (aux1_5 : ℝ) = (-aux1_6) from aux1_7)]), (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe
                           (@Rules.L true 2) 1 aux1_4), (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe
                           (@Rules.L true 1) ((0 : ℝ)) aux1_3), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                           (show (aux1_23 : ℝ) < ((p.B ^ 2)⁻¹) from aux1_24)]),
                           (show (aux1_23 : ℝ) = (aux1_11 + (-((p.B ^ 4)⁻¹))) from aux1_25)]),
                           (show (aux1_11 : ℝ) = (((↑p.k : ℝ)⁻¹ : ℝ)) from aux1_26)]);
                       show False from by
                           have normalize0 := (show (aux1_9 : ℝ) ≤ (aux1_5 + ((↑(1 : ℕ) : ℝ) *
                               (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (((↑p.k : ℝ)⁻¹ : ℝ)) ((p.B ^ 2)⁻¹)
                               (aux1_10.2.1 aux1_1) (show ((((↑p.k : ℝ)⁻¹ : ℝ)) : ℝ) ≤ (2 * ((p.B ^ 2)⁻¹)) from by linarith only [
                               (show (aux1_23 : ℝ) < ((p.B ^ 2)⁻¹) from aux1_24),
                               (show (aux1_23 : ℝ) = (aux1_11 + (-((p.B ^ 4)⁻¹))) from aux1_25),
                               (show (aux1_11 : ℝ) = (((↑p.k : ℝ)⁻¹ : ℝ)) from aux1_26),
                               (show ((2 * ((p.B ^ 4)⁻¹)) : ℝ) < (((↑p.k : ℝ)⁻¹ : ℝ))
                               from @RealTerm.notLe (((↑p.k : ℝ)⁻¹ : ℝ)) (2 * ((p.B ^ 4)⁻¹)) (@revLe
                               (@RealTerm.le (((↑p.k : ℝ)⁻¹ : ℝ)) (2 * ((p.B ^ 4)⁻¹))) aux1_9 (aux1_12 + ((↑(1 : ℕ) : ℝ) *
                               (@Rules.L true 2))) (@Rules.compareLe true false false 0 1 (((↑p.k : ℝ)⁻¹ : ℝ)) ((p.B ^ 4)⁻¹)
                               (aux1_10.2.1 aux1_1)) (show ((aux1_12 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux1_9 from by
                               simp only [Nat.cast_zero, Nat.cast_one]
                               linarith only [(show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_2),
                                   (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                   (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ)) from aux1_3),
                                   (show ((@Rules.L true 2) : ℝ) = 1 from aux1_4), (show (aux1_12 : ℝ) = (-aux1_13) from aux1_22),
                                   (show (aux1_9 : ℝ) = (-aux1_0) from aux1_10.1),
                                   (show (aux1_13 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_21),
                                   (show ((aux1_9 + (63 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from aux1_28)])))]))
                           simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                           linarith only [(show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_2),
                               (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                               (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ)) from aux1_3),
                               (show ((@Rules.L true 2) : ℝ) = 1 from aux1_4), (show (aux1_5 : ℝ) = (-aux1_6) from aux1_7),
                               (show (aux1_6 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_8),
                               (show (aux1_9 : ℝ) = (-aux1_0) from aux1_10.1),
                               (show ((aux1_9 + (63 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from aux1_28), normalize0]))
  right_bound := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ)⁻¹ : ℝ));
                        let aux1_1 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                        let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                        let aux1_3 := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
                        let aux1_4 : ℝ := (1 * (↑p.k : ℝ)⁻¹ : ℝ);
                        let aux1_5 : ℝ := @Rules.L true ((p.B ^ 4)⁻¹);
                        let aux1_6 : ℝ := @Rules.L true (p.B ^ 4);
                        let aux1_7 : ℝ := @Rules.L true (10 ^ 4);
                        let aux1_8 : ℝ := @Rules.Scale.K true 10000 1;
                        let aux1_9 : ℝ := @Rules.Scale.K true 2 1;
                        let aux1_10 : ℝ := @Rules.Scale.K true 625 1;
                        let aux1_11 : ℝ := @Rules.Scale.K true 5 1;
                        let aux1_12 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                        let aux1_13 : ℝ := (1 / (↑p.k : ℝ) + (p.B ^ 4)⁻¹ : ℝ);
                        show False from by linarith only [(show ((2 * (((↑p.k : ℝ)⁻¹ : ℝ))) : ℝ) ≤ 1
                            from @RealTerm.notLt 1 (2 * (((↑p.k : ℝ)⁻¹ : ℝ))) (@revLt (@RealTerm.lt 1 (2 * (((↑p.k : ℝ)⁻¹ : ℝ))))
                            (@Rules.L true 1) (aux1_0 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2)))
                            (@Rules.compareLt true false false 0 1 1 (((↑p.k : ℝ)⁻¹ : ℝ)) @Rules.one_rule)
                            (show ((aux1_0 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) ≤ (@Rules.L true 1) from by
                            simp only [Nat.cast_zero, Nat.cast_one]
                            linarith only [(show (aux1_0 : ℝ) ≤ (-1) from by linarith only [
                                (show (1 : ℝ) ≤ aux1_1 from @chainWW 1 (@Rules.L true 2) aux1_1 (@RealTerm.eqGe
                                (@Rules.L true 2) 1 aux1_2) (@liftLe true 2 (((↑p.k : ℝ) : ℝ)) (@Asym.natLe 2 p.k p.k_ge)
                                (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                (show (2 : ℝ) = (2 * 1) from aux1_3)]))), (show (aux1_0 : ℝ) = (-aux1_1) from
                                (@Rules.inv_rules true (((↑p.k : ℝ) : ℝ))).1)]),
                                (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_2),
                                (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ))
                                (@Rules.log_one_rule true))]))), (show ((18014398509481983 * 1) : ℝ) <
                                (9007199254740992 * aux1_4) from by linarith only [
                                (show ((9007199254740992 * ((p.B ^ 4)⁻¹)) : ℝ) < 1
                                from @RealTerm.notLe 1 (9007199254740992 * ((p.B ^ 4)⁻¹)) (@revLe
                                (@RealTerm.le 1 (9007199254740992 * ((p.B ^ 4)⁻¹))) (@Rules.L true 1) (aux1_5 + (53 *
                                (@Rules.L true 2))) (@Rules.compareLe true false false 0 53 1 ((p.B ^ 4)⁻¹) @Rules.one_rule)
                                (show ((aux1_5 + (53 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                                (show ((8 * aux1_5) : ℝ) ≤ (-(425 * 1)) from by linarith only [
                                (show ((425 * 1) : ℝ) ≤ (8 * aux1_6) from by linarith only [
                                (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
                                (show ((425 * 1) : ℝ) ≤ (32 * aux1_7) from by linarith only [
                                (show ((425 * 1) : ℝ) ≤ (32 * aux1_8) from by linarith only [
                                (show (1 : ℝ) ≤ aux1_9 from @chainWW 1 (@Rules.L true 2) aux1_9 (@RealTerm.eqGe
                                (@Rules.L true 2) 1 aux1_2) (@RealTerm.eqGe aux1_9 (@Rules.L true 2) (@Rules.Scale.K2 true))),
                                (show ((297 * 1) : ℝ) ≤ (32 * aux1_10) from by linarith only [
                                (show ((297 * 1) : ℝ) ≤ (128 * aux1_11) from by linarith only [
                                (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_2),
                                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_11) from
                                (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)]),
                                (show (aux1_10 : ℝ) = (4 * aux1_11) from @Rules.Scale.Kpower true 625 4 5 rfl)]),
                                (show (aux1_8 : ℝ) = ((4 * aux1_9) + aux1_10)
                                from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl)]),
                                (show (aux1_7 : ℝ) = aux1_8 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_12)]),
                                (show (aux1_7 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge
                                (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear
                                (10 ^ 4) 1 false 10000 0 aux1_12)]))]), (show (aux1_6 : ℝ) = (4 *
                                (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1)]),
                                (show (aux1_5 : ℝ) = (-aux1_6) from (@Rules.inv_rules true (p.B ^ 4)).1)]),
                                (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_2),
                                (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ))
                                (@Rules.log_one_rule true)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                                (show ((2 * 1) : ℝ) < aux1_13 from @chainWS (2 * 1) (((↑q : ℝ) : ℝ)) aux1_13
                                (@chainWW (2 * 1) 2 (((↑q : ℝ) : ℝ)) (@RealTerm.eqGe 2 (2 * 1) aux1_3) (@Asym.natLe 2 q p.q_ge))
                                (@Asym.realNLe aux1_13 (((↑q : ℝ) : ℝ)) premise1)),
                                (show (aux1_13 : ℝ) = (aux1_4 + ((p.B ^ 4)⁻¹))
                                from @Rules.add_rule ((1 / (↑p.k : ℝ) : ℝ)) ((p.B ^ 4)⁻¹))]),
                                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                (show (aux1_4 : ℝ) = (((↑p.k : ℝ)⁻¹ : ℝ)) from @Rules.Scale.linear aux1_4
                                (((↑p.k : ℝ)⁻¹ : ℝ)) false 1 0 (@Rules.Scale.left 1
                                (((↑p.k : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one))]))

variable (p : Params q) {f : ℝ}

/- Support from the low-copy destination across the window. -/
lemma lowWindow_dest (hf : f ∈ (lowWindow p).trims 0) :
    1 ≤ 10 * p.k * f := by
  rw [Window.trims_zero] at hf
  have hlo : 1 / p.k - (p.B ^ 4)⁻¹ ≤ f := hf.1
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ)⁻¹ : ℝ));
      let aux1_1 := @Rules.inv_rules true (((↑p.k : ℝ) : ℝ));
      let aux1_2 := @chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0
          (@Rules.Scale.nat 2))]) (@Asym.natLe 2 p.k p.k_ge);
      let aux1_3 : ℝ := (1 / (↑p.k : ℝ) - (p.B ^ 4)⁻¹ : ℝ);
      let aux1_4 : ℝ := (1 * (↑p.k : ℝ)⁻¹ : ℝ);
      let aux1_5 := @Rules.sub_rule ((1 / (↑p.k : ℝ) : ℝ)) ((p.B ^ 4)⁻¹);
      let aux1_6 := @Rules.Scale.linear aux1_4 (((↑p.k : ℝ)⁻¹ : ℝ)) false 1 0
          (@Rules.Scale.left 1 (((↑p.k : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one);
      let aux1_7 : ℝ := @Rules.L true ((p.B ^ 4)⁻¹);
      let aux1_8 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_9 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux1_10 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux1_11 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_12 := @Rules.inv_rules true (p.B ^ 4);
      let aux1_13 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
      let aux1_14 := (@Rules.npowLit true p.B 4 rfl).2;
      let aux1_15 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_16 := @Rules.Scale.K2 true;
      let aux1_17 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_18 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_19 := @Rules.Scale.nat 10;
      let aux1_20 := @Rules.Scale.pow 10 4 10 1 aux1_19;
      let aux1_21 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_22 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_20)];
      let aux1_23 : ℝ := @Rules.Scale.K true 10 1;
      let aux1_24 : ℝ := (10 * (↑p.k : ℝ) : ℝ);
      let aux1_25 : ℝ := @Rules.L true aux1_24;
      let aux1_26 := @Rules.Scale.left 10 (((↑p.k : ℝ) : ℝ)) false 10 1 aux1_19;
      let aux1_27 : ℝ := (10 * (↑p.k : ℝ) * f : ℝ);
      let aux1_28 : ℝ := @Rules.L true aux1_27;
      let aux1_29 := @Rules.mul_rules true aux1_24 f;
      let aux1_30 := aux1_29.1 (show (((0 : ℝ)) : ℝ) < aux1_24 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (((↑p.k : ℝ) : ℝ)) from aux1_2), (show (aux1_24 : ℝ) = (10 * (((↑p.k : ℝ) : ℝ)))
          from @Rules.Scale.linear aux1_24 (((↑p.k : ℝ) : ℝ)) false 10 0 aux1_26)])
          (show (((0 : ℝ)) : ℝ) < f from by linarith only [(show (aux1_3 : ℝ) ≤ f from hlo),
          (show (aux1_3 : ℝ) = (aux1_4 + (-((p.B ^ 4)⁻¹))) from aux1_5), (show (aux1_4 : ℝ) = (((↑p.k : ℝ)⁻¹ : ℝ)) from aux1_6),
          (show (((0 : ℝ)) : ℝ) < ((p.B ^ 4)⁻¹) from aux1_12.2.1 (aux1_14.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_22 p.B_ge))),
          (show ((2 * ((p.B ^ 4)⁻¹)) : ℝ) < (((↑p.k : ℝ)⁻¹ : ℝ)) from @RealTerm.notLe (((↑p.k : ℝ)⁻¹ : ℝ)) (2 * ((p.B ^ 4)⁻¹))
          (@revLe (@RealTerm.le (((↑p.k : ℝ)⁻¹ : ℝ)) (2 * ((p.B ^ 4)⁻¹))) aux1_0 (aux1_7 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2)))
          (@Rules.compareLe true false false 0 1 (((↑p.k : ℝ)⁻¹ : ℝ)) ((p.B ^ 4)⁻¹) (aux1_1.2.1 aux1_2))
          (show ((aux1_7 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux1_0 from by
          simp only [Nat.cast_zero, Nat.cast_one]
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_8) from aux1_9),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_10),
              (show (aux1_7 : ℝ) = (-aux1_11) from aux1_12.1), (show (aux1_0 : ℝ) = (-aux1_13) from aux1_1.1),
              (show (aux1_11 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_14.2.1),
              (show (aux1_15 : ℝ) = (@Rules.L true 2) from aux1_16), (show (aux1_18 : ℝ) = aux1_17
              from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_20),
              (show (aux1_17 : ℝ) = ((4 * aux1_15) + aux1_21) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
              (show (aux1_21 : ℝ) = (4 * aux1_8) from @Rules.Scale.Kpower true 625 4 5 rfl),
              (show (aux1_18 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_22),
              (show (aux1_13 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux1_2)])))]);
      show False from by
          have normalize0 := (show (aux1_0 : ℝ) ≤ ((@Rules.L true f) + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (((↑p.k : ℝ)⁻¹ : ℝ)) f (aux1_1.2.1 aux1_2)
              (show ((((↑p.k : ℝ)⁻¹ : ℝ)) : ℝ) ≤ (2 * f) from by linarith only [(show (aux1_3 : ℝ) ≤ f from hlo),
              (show (aux1_3 : ℝ) = (aux1_4 + (-((p.B ^ 4)⁻¹))) from aux1_5),
              (show (aux1_4 : ℝ) = (((↑p.k : ℝ)⁻¹ : ℝ)) from aux1_6), (show ((2 * ((p.B ^ 4)⁻¹)) : ℝ) < (((↑p.k : ℝ)⁻¹ : ℝ))
              from @RealTerm.notLe (((↑p.k : ℝ)⁻¹ : ℝ)) (2 * ((p.B ^ 4)⁻¹)) (@revLe
              (@RealTerm.le (((↑p.k : ℝ)⁻¹ : ℝ)) (2 * ((p.B ^ 4)⁻¹))) aux1_0 (aux1_7 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2)))
              (@Rules.compareLe true false false 0 1 (((↑p.k : ℝ)⁻¹ : ℝ)) ((p.B ^ 4)⁻¹) (aux1_1.2.1 aux1_2))
              (show ((aux1_7 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux1_0 from by
              simp only [Nat.cast_zero, Nat.cast_one]
              linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_8) from aux1_9),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_10),
                  (show (aux1_7 : ℝ) = (-aux1_11) from aux1_12.1), (show (aux1_0 : ℝ) = (-aux1_13) from aux1_1.1),
                  (show (aux1_11 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_14.2.1),
                  (show (aux1_15 : ℝ) = (@Rules.L true 2) from aux1_16), (show (aux1_18 : ℝ) = aux1_17
                  from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_20),
                  (show (aux1_17 : ℝ) = ((4 * aux1_15) + aux1_21) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                  (show (aux1_21 : ℝ) = (4 * aux1_8) from @Rules.Scale.Kpower true 625 4 5 rfl),
                  (show (aux1_18 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_22),
                  (show (aux1_13 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux1_2)])))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          have normalize1 := (show (aux1_23 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_15) + aux1_8)
              from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize1
          linarith only [normalize0, (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ)) from @Rules.log_one_rule true),
              (show ((@Rules.L true 2) : ℝ) = 1 from aux1_10), (show (aux1_0 : ℝ) = (-aux1_13) from aux1_1.1), normalize1,
              (show (aux1_15 : ℝ) = (@Rules.L true 2) from aux1_16), (show ((594 *
              (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_8) from aux1_9), (show (aux1_25 : ℝ) = (aux1_13 + aux1_23) from
              (@Rules.Scale.lift true aux1_24 (((↑p.k : ℝ) : ℝ)) false 10 1 aux1_26 rfl).1 aux1_2),
              (show (aux1_28 : ℝ) < (@Rules.L true 1) from @liftLt true aux1_27 1 (@Asym.realNLe 1 aux1_27 premise1) aux1_30),
              (show (aux1_28 : ℝ) = (aux1_25 + (@Rules.L true f)) from aux1_29.2.2.2.2.2.2.2.2.2.2.1 aux1_30)]))

/- The trimmed output window still contains the target. -/
lemma lowWindow_out {h : ℕ} (hh : h ≤ 4 * p.k) :
    1 / (p.k : ℝ) ∈ (lowWindow p).trims h := by
  have ht : h * (p.B ^ 8)⁻¹ ≤ (p.B ^ 4)⁻¹ := by exact (Classical.byContradiction
      (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_1 := @chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ))
                                  (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))])
                                  (@Asym.natLe 2 p.k p.k_ge);
                              let aux1_2 : ℝ := ((↑(4 * p.k) : ℝ) : ℝ);
                              let aux1_3 : ℝ := @Rules.L true aux1_2;
                              let aux1_4 : ℝ := ((↑4 : ℝ) * (↑p.k : ℝ) : ℝ);
                              let aux1_5 : ℝ := @Rules.L true aux1_4;
                              let aux1_6 : ℝ := @Rules.L true (p.B ^ 4);
                              let aux1_7 : ℝ := @Rules.L true ((p.B ^ 4)⁻¹);
                              let aux1_8 := @Rules.inv_rules true (p.B ^ 4);
                              let aux1_9 := (@Rules.npowLit true p.B 4 rfl).2;
                              let aux1_10 : ℝ := @Rules.L true ((p.B ^ 8)⁻¹);
                              let aux1_11 : ℝ := @Rules.L true (p.B ^ 8);
                              let aux1_12 := @Rules.inv_rules true (p.B ^ 8);
                              let aux1_13 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_14 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_15 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_16 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_17 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_18 : ℝ := @Rules.Scale.K true 4 1;
                              let aux1_19 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_20 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_15)];
                              let aux1_21 : ℝ := ((↑h : ℝ) * (p.B ^ 8)⁻¹ : ℝ);
                              let aux1_22 : ℝ := @Rules.L true aux1_21;
                              let aux1_23 : ℝ := @Rules.L true (((↑h : ℝ) : ℝ));
                              let aux1_24 := ((((((@Rules.mul_rules true (((↑h : ℝ) : ℝ)) ((p.B ^ 8)⁻¹)).2).2).2).2).2).2;
                              let aux1_25 := @Asym.realNLe aux1_21 ((p.B ^ 4)⁻¹) premise1;
                              let aux1_26 := @chainWS ((0 : ℝ)) ((p.B ^ 4)⁻¹) aux1_21 (aux1_8.2.2.2.1 ((@Rules.powEvenRules p.B 4
                                  (@Rules.powEven 2)).1)) aux1_25;
                              show False from by linarith only [(show (aux1_0 : ℝ) ≤
                                  (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux1_1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_3 : ℝ) = aux1_5 from @Rules.compareEq true aux1_2 aux1_4 (@Rules.nat_mul 4 p.k)),
                                  (show (aux1_7 : ℝ) = (-aux1_6) from aux1_8.1),
                                  (show (aux1_6 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_9.2.1),
                                  (show (aux1_10 : ℝ) = (-aux1_11) from aux1_12.1),
                                  (show (aux1_11 : ℝ) = (8 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 8 rfl).2).2).1),
                                  (show (aux1_14 : ℝ) = aux1_13 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_15),
                                  (show (aux1_13 : ℝ) = ((4 * aux1_16) + aux1_17)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_18 : ℝ) = (2 * aux1_16) from @Rules.Scale.Kpower true 4 2 2 rfl),
                                  (show (aux1_16 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_17 : ℝ) = (4 * aux1_19) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_19) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_14 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_20),
                                  (show (aux1_5 : ℝ) = (aux1_0 + aux1_18) from
                                  (@Rules.Scale.lift true aux1_4 (((↑p.k : ℝ) : ℝ)) false 4 1
                                  (@Rules.Scale.left (((↑4 : ℝ) : ℝ)) (((↑p.k : ℝ) : ℝ)) false 4 1
                                  (@Rules.Scale.nat 4)) rfl).1 aux1_1), (show (aux1_22 : ℝ) = (aux1_23 + aux1_10)
                                  from aux1_24.2.2.2.2.1 aux1_26), (show (aux1_23 : ℝ) ≤ aux1_3
                                  from @liftLe true (((↑h : ℝ) : ℝ)) aux1_2 (@Asym.natLe h (4 * p.k) hh)
                                  (@RealTerm.notLe (((↑h : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                                  (@RealTerm.le (((↑h : ℝ) : ℝ)) ((0 : ℝ))) aux1_21 ((0 : ℝ)) (@skipGuard
                                  (@RealTerm.le (((↑h : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) ((p.B ^ 8)⁻¹))
                                  (@RealTerm.le aux1_21 ((0 : ℝ))) aux1_24.1 (aux1_12.2.2.2.1 ((@Rules.powEvenRules p.B 8
                                  (@Rules.powEven 4)).1))) aux1_26))), (show (aux1_7 : ℝ) < aux1_22
                                  from @liftLt true ((p.B ^ 4)⁻¹) aux1_21 aux1_25 (aux1_8.2.1 (aux1_9.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_20 p.B_ge))))]))
  simp only [Window.trims, lowWindow, Set.mem_Icc]
  constructor <;> linarith

/- On the low window, every test scale uses the fundamental band `L`
dilated by `k⁻¹`. -/
set_option maxRecDepth 10000 in
lemma lowWindow_low {sa : ScaleParams} (s : Scale q sa)
    (hB : (s.m : ℝ) ^ 100 ≤ p.B)
    {l : ℝ} (hl : l ∈ s.core.carrier)
    (hf : f ∈ (lowWindow p).trims 0) :
    l * f * p.k ∈ s.L.carrier := by
  rw [Window.trims_zero] at hf
  have herr : |f - 1 / p.k| ≤ (p.B ^ 4)⁻¹ := by
    obtain ⟨ha, hb⟩ := hf
    simp only [lowWindow] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply interior_subset
  apply s.regL.buffer l hl
  have e : l * f * p.k - l = l * p.k * (f - 1 / p.k) := by
    have : 0 < (p.k : ℝ) := by exact_mod_cast p.k_pos
    field_simp
  rw [e, abs_mul]
  have hlpos := s.core.pos_of_mem hl
  have hlm : l ≤ s.m :=
    (s.regL.subset (s.regL.core_subset hl)).2.trans (by exact_mod_cast s.b_le_m)
  generalize |f - 1 / p.k| = δ at *
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
      let aux1_1 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
      let aux1_2 := @chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_1 (@Asym.natLe 2 p.k p.k_ge);
      let aux1_3 : ℝ := @Rules.L true (((↑s.m : ℝ) : ℝ));
      let aux1_4 : ℝ := ((↑s.m : ℝ) ^ 100 : ℝ);
      let aux1_5 : ℝ := @Rules.L true aux1_4;
      let aux1_6 := (@Rules.npowLit true (((↑s.m : ℝ) : ℝ)) 100 rfl).2;
      let aux1_7 : ℝ := @Rules.L true ((p.B ^ 4)⁻¹);
      let aux1_8 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_9 : ℝ := (((↑s.m : ℝ) ^ 100)⁻¹ : ℝ);
      let aux1_10 : ℝ := @Rules.L true aux1_9;
      let aux1_11 : ℝ := (1 * ((↑s.m : ℝ) ^ 100)⁻¹ : ℝ);
      let aux1_12 : ℝ := @Rules.L true aux1_11;
      let aux1_13 := @Rules.Scale.linear aux1_11 aux1_9 false 1 0 (@Rules.Scale.left 1 aux1_9 false 1 1 @Rules.Scale.one);
      let aux1_14 := @Rules.inv_rules true aux1_4;
      let aux1_15 : ℝ := (|l * (↑p.k : ℝ)| : ℝ);
      let aux1_16 : ℝ := @Rules.L true aux1_15;
      let aux1_17 : ℝ := (l * (↑p.k : ℝ) : ℝ);
      let aux1_18 : ℝ := @Rules.L true aux1_17;
      let aux1_19 := @Rules.abs_rules true aux1_17;
      let aux1_20 := aux1_6.1 (@chainSW ((0 : ℝ)) l (((↑s.m : ℝ) : ℝ)) hlpos hlm);
      let aux1_21 := @Rules.mul_rules true l (((↑p.k : ℝ) : ℝ));
      let aux1_22 : ℝ := (|l * (↑p.k : ℝ)| * δ : ℝ);
      let aux1_23 : ℝ := @Rules.L true aux1_22;
      let aux1_24 := @Asym.realNLe aux1_22 ((1 / (↑s.m : ℝ) ^ 100 : ℝ)) premise1;
      let aux1_25 := @chainSW ((0 : ℝ)) aux1_9 aux1_11 (aux1_14.2.1 aux1_20) (@RealTerm.eqGe aux1_11 aux1_9 aux1_13);
      let aux1_26 := (((((@Rules.mul_rules true aux1_15 δ).2).2).2).2).2;
      let aux1_27 := @chainWS ((0 : ℝ)) aux1_11 aux1_22 (@RealTerm.weaken ((0 : ℝ)) aux1_11 aux1_25) aux1_24;
      show False from by linarith only [(show (aux1_0 : ℝ) ≤ (@Rules.L true p.B)
          from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux1_2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_5 : ℝ) = (100 * aux1_3) from aux1_6.2.1), (show (aux1_7 : ℝ) = (-aux1_8) from
          (@Rules.inv_rules true (p.B ^ 4)).1), (show (aux1_12 : ℝ) = aux1_10 from @Rules.compareEq true aux1_11 aux1_9 aux1_13),
          (show (aux1_8 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
          (show (aux1_10 : ℝ) = (-aux1_5) from aux1_14.1), (show (aux1_16 : ℝ) = aux1_18 from aux1_19.2.2.2.2.2),
          (show ((@Rules.L true l) : ℝ) ≤ aux1_3 from @liftLe true l (((↑s.m : ℝ) : ℝ)) hlm hlpos),
          (show ((@Rules.L true 2) : ℝ) ≤ aux1_3 from @liftLe true 2 (((↑s.m : ℝ) : ℝ))
          (@Asym.natLe 2 s.m (Scale.m_ge s)) aux1_1), (show (aux1_5 : ℝ) ≤ (@Rules.L true p.B)
          from @liftLe true aux1_4 p.B hB aux1_20), (show (aux1_18 : ℝ) = ((@Rules.L true l) + aux1_0)
          from aux1_21.2.2.2.2.2.2.2.2.2.2.1 (aux1_21.1 hlpos aux1_2)), (show (aux1_12 : ℝ) < aux1_23
          from @liftLt true aux1_11 aux1_22 aux1_24 aux1_25), (show (aux1_23 : ℝ) = (aux1_16 +
          (@Rules.L true δ)) from aux1_26.2.2.2.2.2.1 aux1_27), (show ((@Rules.L true δ) : ℝ) ≤ aux1_7
          from @liftLe true δ ((p.B ^ 4)⁻¹) herr (@RealTerm.notLe δ ((0 : ℝ)) (@revLe
          (@RealTerm.le δ ((0 : ℝ))) aux1_22 ((0 : ℝ)) (aux1_26.1 aux1_19.1) aux1_27)))]))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

end
end

end

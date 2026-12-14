import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithScl
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangent

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Locate.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

/- Affine comparison bound (ℓᵢ), additive in (degree, momentum). -/
def aff (i : ℕ) (P : Plane) : ℝ :=
  l.A * P 0 + i * l.C - p.kappa * (2 * p.T * P 0 + P 1)

/- Deviation in horizontal coordinate per degree. -/
def dev (i : ℕ) (P : Plane) : ℝ := |P 0 / i - l.t0|

/- Possible shallowness zone for an expression at positive degree i. -/
def zone (i : ℕ) : Set Plane :=
  {P | l.dev i P < p.w0 ∧ -(2 * p.T) * P 0 ≤ P 1 ∧ P 1 < p.U * P 0}

/- Wider strip; remainders in symbolic splits will be deep throughout it. -/
def strip (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ (p.B ^ 3)⁻¹ / 2}

/- Signed depth penalty distinguishing the two pieces of a symbolic split. -/
def penalty (i : ℕ) (P : Plane) : ℝ :=
  p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)

theorem aff_add (i j : ℕ) (P Q : Plane) :
    l.aff (i + j) (P + Q) = l.aff i P + l.aff j Q := by
  unfold aff
  push_cast
  simp only [PiLp.add_apply]
  ring

variable {l} {i j : ℕ} {P Q : Plane}

private theorem dev_eq (hi : 1 ≤ i) :
    l.dev i P = |P 0 - i * l.t0| / i := by
  have h : 0 < (i : ℝ) := by positivity
  unfold dev
  rw [← abs_of_pos h, ← abs_div]
  rw [abs_of_pos h, sub_div, mul_div_cancel_left₀ _ h.ne']

set_option maxRecDepth 10000 in
theorem add_mem_zone (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone j) :
    P + Q ∈ l.zone (i + j) := by
  rcases hP with ⟨hP, h₁, h₂⟩
  rcases hQ with ⟨hQ, h₃, h₄⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dev_eq (by omega), div_lt_iff₀ (by positivity)]
    rw [dev_eq hi, div_lt_iff₀ (by positivity)] at hP
    rw [dev_eq hj, div_lt_iff₀ (by positivity)] at hQ
    rw [PiLp.add_apply, Nat.cast_add, add_mul, add_sub_add_comm, mul_add]
    exact (abs_add_le ..).trans_lt (add_lt_add hP hQ)
  · simp only [PiLp.add_apply]; linarith
  · simp only [PiLp.add_apply]; linarith

private theorem in_band (h : l.dev i P < 2 * (p.B ^ 3)⁻¹) :
    P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) := by
  have hd : |P 0 / i - l.t0| < p.eta / 2 :=
    h.trans_le (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹ * 2⁻¹);
                       let aux1_1 : ℝ := @Rules.L true (2 * (p.B ^ 3)⁻¹);
                       let aux1_2 := @Rules.inv_rules true (p.B ^ 2);
                       let aux1_3 := (@Rules.npowLit true p.B 2 rfl).2;
                       let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                       let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
                       let aux1_6 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge;
                       let aux1_7 := aux1_2.2.1 (aux1_3.1 aux1_6);
                       let aux1_8 := @Rules.Scale.right ((p.B ^ 2)⁻¹) 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1
                           (@Rules.Scale.nat 2));
                       let aux1_9 : ℝ := @Rules.L true (p.B ^ 2);
                       let aux1_10 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                       let aux1_11 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
                       let aux1_12 : ℝ := @Rules.L true (p.B ^ 3);
                       let aux1_13 := @Rules.inv_rules true (p.B ^ 3);
                       let aux1_14 := (@Rules.npowLit true p.B 3 rfl).2;
                       let aux1_15 : ℝ := @Rules.Scale.K true 10000 1;
                       let aux1_16 : ℝ := @Rules.L true (10 ^ 4);
                       let aux1_17 : ℝ := @Rules.Scale.K true 2 1;
                       let aux1_18 : ℝ := @Rules.Scale.K true 625 1;
                       let aux1_19 : ℝ := @Rules.Scale.K true 1 2;
                       let aux1_20 : ℝ := @Rules.Scale.K true 5 1;
                       show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                           from @liftLt true ((p.B ^ 2)⁻¹ * 2⁻¹) (2 * (p.B ^ 3)⁻¹)
                           (@Asym.realNLe (2 * (p.B ^ 3)⁻¹) ((p.B ^ 2)⁻¹ / 2) premise1)
                           (show (((0 : ℝ)) : ℝ) < ((p.B ^ 2)⁻¹ * 2⁻¹) from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < ((p.B ^ 2)⁻¹) from aux1_7),
                           (show ((2 * ((p.B ^ 2)⁻¹ * 2⁻¹)) : ℝ) = ((p.B ^ 2)⁻¹)
                           from @Rules.Scale.linear ((p.B ^ 2)⁻¹ * 2⁻¹) ((p.B ^ 2)⁻¹) false 1 1 aux1_8)])),
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                           (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_10 : ℝ) = (-aux1_9) from aux1_2.1),
                           (show (aux1_11 : ℝ) = (-aux1_12) from aux1_13.1),
                           (show (aux1_9 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_3.2.1),
                           (show (aux1_12 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_14.2.1),
                           (show (aux1_16 : ℝ) = aux1_15 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
                           (show (aux1_15 : ℝ) = ((4 * aux1_17) + aux1_18) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                           (show (aux1_19 : ℝ) = (-aux1_17) from @Rules.Scale.Kinv true 2),
                           (show (aux1_17 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                           (show (aux1_18 : ℝ) = (4 * aux1_20) from @Rules.Scale.Kpower true 625 4 5 rfl),
                           (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_20) from
                           (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                           (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
                           (show (aux1_0 : ℝ) = (aux1_10 + aux1_19) from (@Rules.Scale.lift true ((p.B ^ 2)⁻¹ * 2⁻¹)
                           ((p.B ^ 2)⁻¹) false 1 2 aux1_8 rfl).1 aux1_7), (show (aux1_1 : ℝ) = (aux1_11 + aux1_17) from
                           (@Rules.Scale.lift true (2 * (p.B ^ 3)⁻¹) ((p.B ^ 3)⁻¹) false 2 1
                           (@Rules.Scale.left 2 ((p.B ^ 3)⁻¹) false 2 1 (@Rules.Scale.nat 2)) rfl).1 (aux1_13.2.1
                           (aux1_14.1 aux1_6)))])))
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  exact ⟨by linarith [l.t0_mem.1], by linarith [l.t0_mem.2]⟩

theorem zone_strip : l.zone i ⊆ l.strip i := by
  rintro P ⟨h, -⟩
  exact le_trans h.le (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹ * 2⁻¹);
                              let aux1_1 : ℝ := @Rules.L true ((p.B ^ 15)⁻¹);
                              let aux1_2 := @Rules.inv_rules true (p.B ^ 3);
                              let aux1_3 := (@Rules.npowLit true p.B 3 rfl).2;
                              let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
                              let aux1_6 := aux1_2.2.1 (aux1_3.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge));
                              let aux1_7 := @Rules.Scale.right ((p.B ^ 3)⁻¹) 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1
                                  (@Rules.Scale.nat 2));
                              let aux1_8 : ℝ := @Rules.L true (p.B ^ 15);
                              let aux1_9 : ℝ := @Rules.L true (p.B ^ 3);
                              let aux1_10 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
                              let aux1_11 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_12 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_13 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_14 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_15 : ℝ := @Rules.Scale.K true 1 2;
                              let aux1_16 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                                  from @liftLt true ((p.B ^ 3)⁻¹ * 2⁻¹) ((p.B ^ 15)⁻¹)
                                  (@Asym.realNLe ((p.B ^ 15)⁻¹) ((p.B ^ 3)⁻¹ / 2) premise1)
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹ * 2⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹) from aux1_6),
                                  (show ((2 * ((p.B ^ 3)⁻¹ * 2⁻¹)) : ℝ) = ((p.B ^ 3)⁻¹)
                                  from @Rules.Scale.linear ((p.B ^ 3)⁻¹ * 2⁻¹) ((p.B ^ 3)⁻¹) false 1 1 aux1_7)])),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_1 : ℝ) = (-aux1_8) from (@Rules.inv_rules true (p.B ^ 15)).1),
                                  (show (aux1_10 : ℝ) = (-aux1_9) from aux1_2.1),
                                  (show (aux1_8 : ℝ) = (15 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 15 rfl).2).2).1),
                                  (show (aux1_9 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_3.2.1),
                                  (show (aux1_12 : ℝ) = aux1_11 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
                                  (show (aux1_11 : ℝ) = ((4 * aux1_13) + aux1_14)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_15 : ℝ) = (-aux1_13) from @Rules.Scale.Kinv true 2),
                                  (show (aux1_13 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_14 : ℝ) = (4 * aux1_16) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_16) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_12 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
                                  (show (aux1_0 : ℝ) = (aux1_10 + aux1_15) from
                                  (@Rules.Scale.lift true ((p.B ^ 3)⁻¹ * 2⁻¹) ((p.B ^ 3)⁻¹) false 1 2 aux1_7 rfl).1 aux1_6)])))

theorem zone_band (h : P ∈ l.zone i) : P 0 / i ∈ Set.Icc 1 (q : ℝ) := by
  obtain ⟨_, _⟩ := in_band (h.1.trans_le (by exact (Classical.byContradiction
      (fun premise1 => let aux1_0 : ℝ := @Rules.L true (2 * (p.B ^ 3)⁻¹);
                              let aux1_1 : ℝ := @Rules.L true ((p.B ^ 15)⁻¹);
                              let aux1_2 := @Rules.inv_rules true (p.B ^ 3);
                              let aux1_3 := (@Rules.npowLit true p.B 3 rfl).2;
                              let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
                              let aux1_6 := aux1_2.2.1 (aux1_3.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge));
                              let aux1_7 := @Rules.Scale.left 2 ((p.B ^ 3)⁻¹) false 2 1 (@Rules.Scale.nat 2);
                              let aux1_8 : ℝ := @Rules.L true (p.B ^ 15);
                              let aux1_9 : ℝ := @Rules.L true (p.B ^ 3);
                              let aux1_10 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
                              let aux1_11 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_12 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_13 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_14 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_15 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                                  from @liftLt true (2 * (p.B ^ 3)⁻¹) ((p.B ^ 15)⁻¹)
                                  (@Asym.realNLe ((p.B ^ 15)⁻¹) (2 * (p.B ^ 3)⁻¹) premise1)
                                  (show (((0 : ℝ)) : ℝ) < (2 * (p.B ^ 3)⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹) from aux1_6),
                                  (show ((2 * (p.B ^ 3)⁻¹) : ℝ) = (2 * ((p.B ^ 3)⁻¹))
                                  from @Rules.Scale.linear (2 * (p.B ^ 3)⁻¹) ((p.B ^ 3)⁻¹) false 2 0 aux1_7)])),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_1 : ℝ) = (-aux1_8) from (@Rules.inv_rules true (p.B ^ 15)).1),
                                  (show (aux1_10 : ℝ) = (-aux1_9) from aux1_2.1),
                                  (show (aux1_8 : ℝ) = (15 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 15 rfl).2).2).1),
                                  (show (aux1_9 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_3.2.1),
                                  (show (aux1_12 : ℝ) = aux1_11 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
                                  (show (aux1_11 : ℝ) = ((4 * aux1_13) + aux1_14)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_13 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_14 : ℝ) = (4 * aux1_15) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_15) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_12 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
                                  (show (aux1_0 : ℝ) = (aux1_10 + aux1_13) from
                                  (@Rules.Scale.lift true (2 * (p.B ^ 3)⁻¹) ((p.B ^ 3)⁻¹) false 2 1 aux1_7 rfl).1 aux1_6)]))))
  exact ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩

theorem strip_penalty (h : P ∈ l.strip i) : p.B ^ 4 ≤ -l.penalty i P := by
  unfold penalty
  change l.dev i P ≤ _ at h
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_1 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_2 : ℝ := @Rules.L true (p.B ^ 3);
      let aux1_3 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
      let aux1_4 := @Rules.inv_rules true (p.B ^ 3);
      let aux1_5 := (@Rules.npowLit true p.B 3 rfl).2;
      let aux1_6 : ℝ := @Rules.L true (p.B ^ 20);
      let aux1_7 := (@Rules.npowLit true p.B 20 rfl).2;
      let aux1_8 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_9 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_10 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_11 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_12 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_13 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_10)];
      let aux1_14 : ℝ := p.B ^ 20 * (p.B ^ 3)⁻¹;
      let aux1_15 : ℝ := @Rules.L true aux1_14;
      let aux1_16 := @Rules.mul_rules true (p.B ^ 20) ((p.B ^ 3)⁻¹);
      let aux1_17 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_13 p.B_ge;
      let aux1_18 := aux1_16.1 (aux1_7.1 aux1_17) (aux1_4.2.1 (aux1_5.1 aux1_17));
      let aux1_19 : ℝ := -(p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹));
      let aux1_20 : ℝ := p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹);
      let aux1_21 : ℝ := p.B ^ 20 * l.dev i P;
      let aux1_22 : ℝ := l.dev i P - (p.B ^ 3)⁻¹;
      let aux1_23 := @Monomial.Proof.rfl' aux1_20;
      let aux1_24 := @Monomial.Proof.rfl' aux1_21;
      let aux1_25 := @Rules.sub_rule (l.dev i P) ((p.B ^ 3)⁻¹);
      show False from by
          have normalize0 := (show (aux1_15 : ℝ) ≤ (aux1_1 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux1_14 (p.B ^ 4) aux1_18
              (show (aux1_14 : ℝ) ≤ (2 * (p.B ^ 4)) from by linarith only [(show (aux1_19 : ℝ) < (p.B ^ 4)
              from @Asym.realNLe (p.B ^ 4) aux1_19 premise1), (show (aux1_19 : ℝ) = (-aux1_20) from @Rules.neg_rule aux1_20),
              (show (aux1_20 : ℝ) = (aux1_21 + (-aux1_14)) from @Monomial.Proof.dist (p.B ^ 20) aux1_22 ((l.dev i P) +
              (-((p.B ^ 3)⁻¹))) aux1_20 (aux1_21 + (-aux1_14)) aux1_23 (@Monomial.Proof.add (p.B ^ 20) (l.dev i P)
              (-((p.B ^ 3)⁻¹)) aux1_21 (-aux1_14) aux1_24 (@Monomial.Proof.neg (p.B ^ 20) ((p.B ^ 3)⁻¹) aux1_14
              (@Monomial.Proof.rfl' aux1_14))) aux1_25), (show ((aux1_20 + aux1_21) : ℝ) ≤ ((0 : ℝ))
              from @Project.posLe (p.B ^ 20) (aux1_22 + (l.dev i P)) ((0 : ℝ)) (aux1_20 + aux1_21) ((0 : ℝ))
              (@Monomial.Proof.add (p.B ^ 20) aux1_22 (l.dev i P) aux1_20 aux1_21 aux1_23 aux1_24)
              (@Monomial.Proof.zero (p.B ^ 20)) (aux1_7.1 aux1_17) (show ((aux1_22 + (l.dev i P)) : ℝ) ≤ ((0 : ℝ))
              from by linarith only [(show ((l.dev i P) : ℝ) ≤ ((p.B ^ 3)⁻¹ * 2⁻¹) from h),
              (show ((2 * ((p.B ^ 3)⁻¹ * 2⁻¹)) : ℝ) = ((p.B ^ 3)⁻¹) from @Rules.Scale.linear ((p.B ^ 3)⁻¹ * 2⁻¹)
              ((p.B ^ 3)⁻¹) false 1 1 (@Rules.Scale.right ((p.B ^ 3)⁻¹) 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1
              (@Rules.Scale.nat 2)))), (show (aux1_22 : ℝ) = ((l.dev i P) + (-((p.B ^ 3)⁻¹))) from aux1_25)]))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from
              (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
              (show (aux1_1 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
              (show (aux1_3 : ℝ) = (-aux1_2) from aux1_4.1), (show (aux1_2 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_5.2.1),
              (show (aux1_6 : ℝ) = (20 * (@Rules.L true p.B)) from aux1_7.2.1),
              (show (aux1_9 : ℝ) = aux1_8 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_10),
              (show (aux1_8 : ℝ) = ((4 * aux1_11) + aux1_12) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
              (show (aux1_11 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux1_12 : ℝ) = (4 * aux1_0) from @Rules.Scale.Kpower true 625 4 5 rfl),
              (show (aux1_9 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_13),
              (show (aux1_15 : ℝ) = (aux1_6 + aux1_3) from aux1_16.2.2.2.2.2.2.2.2.2.2.1 aux1_18), normalize0]))

theorem hz_one {x : ℝ} (hi : 1 ≤ i) (hx : 1 ≤ x / i) : 1 ≤ x :=
  le_trans (by simpa using (show (1 : ℝ) ≤ i from by exact_mod_cast hi))
    ((le_div_iff₀ (by positivity)).mp hx)

theorem zone_one (hi : 1 ≤ i) (h : P ∈ l.zone i) : 1 ≤ P 0 :=
  hz_one hi (zone_band h).1

theorem slope_decomp (hi : 1 ≤ i) :
    l.aff i P = i * (l.A * (P 0 / i) + l.C) -
      p.kappa * (2 * p.T * P 0 + P 1) := by
  have h : 0 < (i : ℝ) := by positivity
  unfold aff
  field_simp

private theorem aff_support (hi : 1 ≤ i) (hin : P 0 / i ∈ Set.Icc 1 (q : ℝ)) :
    l.aff i P + p.kappa * (2 * p.T * P 0 + P 1) ≤ i * p.psi (P 0 / i) := by
  rw [slope_decomp hi, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (l.support _ hin) (by positivity)

set_option maxRecDepth 10000 in
theorem zone_aff (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P ≤ p.B ^ 2 := by
  have hin := zone_band h
  have htilt : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith [h.2.1])
  apply le_trans ((le_add_of_nonneg_right htilt).trans (aff_support hi hin))
  have hψ : p.psi (P 0 / i) ≤ q := p.psi_cover.1 _ hin
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_1 : ℝ := @Rules.L true (p.B ^ 2);
      let aux1_2 := (@Rules.npowLit true p.B 2 rfl).2;
      let aux1_3 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_4 : ℝ := @Rules.Scale.K true 25 1;
      let aux1_5 : ℝ := @Rules.Scale.K true 100 1;
      let aux1_6 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
      let aux1_7 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
      let aux1_8 : ℝ := (100 * (↑q : ℝ) : ℝ);
      let aux1_9 : ℝ := @Rules.L true aux1_8;
      let aux1_10 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_7 (@Asym.natLe 2 q p.q_ge);
      let aux1_11 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
      let aux1_12 : ℝ := ((↑i : ℝ) * p.psi (P.ofLp 0 / (↑i : ℝ)) : ℝ);
      let aux1_13 : ℝ := @Rules.L true aux1_12;
      let aux1_14 : ℝ := @Rules.L true (((↑i : ℝ) : ℝ));
      let aux1_15 : ℝ := (p.psi (P.ofLp 0 / (↑i : ℝ)) : ℝ);
      let aux1_16 : ℝ := @Rules.L true aux1_15;
      let aux1_17 := (((((@Rules.mul_rules true (((↑i : ℝ) : ℝ)) aux1_15).2).2).2).2).2;
      let aux1_18 := @Asym.realNLe aux1_12 (p.B ^ 2) premise1;
      let aux1_19 := @chainWS ((0 : ℝ)) (p.B ^ 2) aux1_12 ((@Rules.powEvenRules p.B 2 (@Rules.powEven 1)).1) aux1_18;
      let aux1_20 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
      show False from by linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from
          (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_1 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_2.2.1), (show (aux1_5 : ℝ) = ((2 * aux1_3) + aux1_4)
          from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl), (show (aux1_3 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_4 : ℝ) = (2 * aux1_0) from @Rules.Scale.Kpower true 25 2 5 rfl),
          (show (aux1_6 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
          (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_7 (@Asym.natLe 2 p.k p.k_ge))),
          (show (aux1_9 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_8 p.B p.q_bound
          (show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_10),
          (show (aux1_8 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_8 (((↑q : ℝ) : ℝ)) false 100 0 aux1_11)])),
          (show (aux1_13 : ℝ) = (aux1_14 + aux1_16) from aux1_17.2.2.2.2.2.1 aux1_19),
          (show (aux1_9 : ℝ) = (aux1_20 + aux1_5) from (@Rules.Scale.lift true aux1_8
          (((↑q : ℝ) : ℝ)) false 100 1 aux1_11 rfl).1 aux1_10), (show (aux1_14 : ℝ) ≤ aux1_6
          from @liftLe true (((↑i : ℝ) : ℝ)) (((↑p.k : ℝ) : ℝ)) (@Asym.natLe i p.k hik)
          (@RealTerm.notLe (((↑i : ℝ) : ℝ)) ((0 : ℝ)) (@revLe (@RealTerm.le (((↑i : ℝ) : ℝ)) ((0 : ℝ))) aux1_12 ((0 : ℝ))
          (@skipGuard (@RealTerm.le (((↑i : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) aux1_15)
          (@RealTerm.le aux1_12 ((0 : ℝ))) aux1_17.2.1 (@RealTerm.weaken ((0 : ℝ)) aux1_15 (@RealTerm.notLe aux1_15 ((0 : ℝ))
          (@revLe (@RealTerm.le aux1_15 ((0 : ℝ))) aux1_12 ((0 : ℝ)) (aux1_17.1 ((@Rules.nat_rules i).1)) aux1_19)))) aux1_19))),
          (show (aux1_16 : ℝ) ≤ aux1_20 from @liftLe true aux1_15 (((↑q : ℝ) : ℝ)) hψ (@RealTerm.notLe aux1_15 ((0 : ℝ)) (@revLe
          (@RealTerm.le aux1_15 ((0 : ℝ))) aux1_12 ((0 : ℝ)) (aux1_17.1 ((@Rules.nat_rules i).1)) aux1_19))),
          (show (aux1_1 : ℝ) < aux1_13 from @liftLt true (p.B ^ 2) aux1_12 aux1_18 (aux1_2.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B
          (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 (@Rules.Scale.pow 10 4 10 1
          (@Rules.Scale.nat 10)))]) p.B_ge)))]))

set_option maxRecDepth 10000 in
private theorem tilt_horiz : p.kappa * p.T = p.sigma :=
  div_mul_cancel₀ _ p.T_pos.ne'

set_option maxRecDepth 10000 in
private theorem aff_global :
    l.aff i P ≤ |P 0| + p.kappa * max 0 (-p.T * P 0 - P 1) := by
  have hs : |l.A - p.sigma| ≤ 1 := by
    have : p.sigma ≤ 1 := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_1 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_3 : ℝ := @Rules.L true (p.B ^ 45);
                              let aux1_4 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
                              show False from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true p.B) from @chainWW 1 aux1_0
                                  (@Rules.L true p.B) (@chainWW 1 (@Rules.L true 2) aux1_0 (@RealTerm.eqGe (@Rules.L true 2) 1
                                  (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLe true 2 (((↑p.k : ℝ) : ℝ)) aux1_1 aux1_2)) (@liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_2 aux1_1))),
                                  (show (aux1_3 : ℝ) < ((0 : ℝ)) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_4 from @chainWS ((0 : ℝ)) (@Rules.L true 1) aux1_4 (@RealTerm.eqGe
                                  (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)) (@liftLt true 1 ((p.B ^ 45)⁻¹)
                                  (@Asym.realNLe ((p.B ^ 45)⁻¹) 1 premise1) @Rules.one_rule)),
                                  (show (aux1_4 : ℝ) = (-aux1_3) from (@Rules.inv_rules true (p.B ^ 45)).1)]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_3 : ℝ) = (45 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 45 rfl).2).2).1)]))
    rw [abs_le]
    exact ⟨by linarith [l.A_mem.1], by linarith [l.A_mem.2, p.sigma_pos]⟩
  calc
    _ = (l.A - p.sigma) * P 0 + i * l.C + p.kappa * (-p.T * P 0 - P 1) := by
      unfold aff
      rw [← tilt_horiz]
      ring
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (le_max_right ..) p.kappa_pos.le)
      apply le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) l.C_nonpos))
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs

private theorem penalty_far (hi : 1 ≤ i) (hik : i ≤ p.k)
    (h : 2 * (p.B ^ 3)⁻¹ ≤ l.dev i P) :
    |P 0| + p.zeta ≤ l.penalty i P := by
  have hx : |P 0| ≤ i * (l.dev i P + q) := by
    have ht : |l.t0| ≤ q := by
      rw [abs_of_pos (by linarith [l.t0_mem.1, p.eta_pos])]
      linarith [l.t0_mem.2, p.eta_pos]
    rw [dev_eq hi, mul_add, mul_div_cancel₀ _ (by positivity)]
    have := abs_add_le (P 0 - i * l.t0) (i * l.t0)
    rw [sub_add_cancel, abs_mul, Nat.abs_cast] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
  unfold penalty
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_1 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_2 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_1)];
      let aux1_3 := @liftLe true (10 ^ 4) p.B p.B_ge aux1_2;
      let aux1_4 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux1_5 : ℝ := @Rules.L true (p.B ^ 20);
      let aux1_6 := (@Rules.npowLit true p.B 20 rfl).2;
      let aux1_7 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_8 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_1;
      let aux1_9 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_10 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_11 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
      let aux1_12 := @Rules.Scale.K2 true;
      let aux1_13 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_14 := @Rules.Scale.Kpower true 625 4 5 rfl;
      let aux1_15 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux1_16 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
      let aux1_17 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
      let aux1_18 := @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_17
          (@Asym.natLe 2 p.k p.k_ge));
      let aux1_19 : ℝ := @Rules.L true (((↑i : ℝ) : ℝ));
      let aux1_20 := @Rules.Scale.linear (((Nat.cast 1 : ℝ) : ℝ)) 1 false 1 0 (@Rules.Scale.nat 1);
      let aux1_21 := @chainSW ((0 : ℝ)) 1 (((Nat.cast 1 : ℝ) : ℝ)) @Rules.one_rule (@RealTerm.eqGe (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_20);
      let aux1_22 := @chainSW ((0 : ℝ)) (((Nat.cast 1 : ℝ) : ℝ)) (((↑i : ℝ) : ℝ)) aux1_21 (@Asym.natLe 1 i hi);
      let aux1_23 := @liftLe true (((↑i : ℝ) : ℝ)) (((↑p.k : ℝ) : ℝ)) (@Asym.natLe i p.k hik) aux1_22;
      let aux1_24 : ℝ := @Rules.L true (l.dev i P);
      let aux1_25 : ℝ := p.B ^ 20 * l.dev i P;
      let aux1_26 : ℝ := @Rules.L true aux1_25;
      let aux1_27 := @Rules.mul_rules true (p.B ^ 20) (l.dev i P);
      let aux1_28 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_2 p.B_ge;
      let aux1_29 := @Rules.inv_rules true (p.B ^ 3);
      let aux1_30 := (@Rules.npowLit true p.B 3 rfl).2;
      let aux1_31 := aux1_29.2.1 (aux1_30.1 aux1_28);
      let aux1_32 := @Rules.Scale.left 2 ((p.B ^ 3)⁻¹) false 2 1 (@Rules.Scale.nat 2);
      let aux1_33 := @Rules.Scale.linear (2 * (p.B ^ 3)⁻¹) ((p.B ^ 3)⁻¹) false 2 0 aux1_32;
      let aux1_34 := show (((0 : ℝ)) : ℝ) < (2 * (p.B ^ 3)⁻¹) from by linarith only [
          (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹) from aux1_31), (show ((2 * (p.B ^ 3)⁻¹) : ℝ) = (2 * ((p.B ^ 3)⁻¹)) from aux1_33)];
      let aux1_35 := @chainSW ((0 : ℝ)) (2 * (p.B ^ 3)⁻¹) (l.dev i P) aux1_34 h;
      let aux1_36 := aux1_27.1 (aux1_6.1 aux1_28) aux1_35;
      let aux1_37 := aux1_27.2.2.2.2.2.2.2.2.2.2.1 aux1_36;
      let aux1_38 : ℝ := ((↑i : ℝ) * (l.dev i P + (↑q : ℝ)) : ℝ);
      let aux1_39 : ℝ := @Rules.L true aux1_38;
      let aux1_40 : ℝ := (l.dev i P + (↑q : ℝ) : ℝ);
      let aux1_41 : ℝ := @Rules.L true aux1_40;
      let aux1_42 := @Rules.mul_rules true (((↑i : ℝ) : ℝ)) aux1_40;
      let aux1_43 := @Rules.add_rule (l.dev i P) (((↑q : ℝ) : ℝ));
      let aux1_44 := show (((0 : ℝ)) : ℝ) < aux1_40 from by linarith only [(show (((0 : ℝ)) : ℝ) < (l.dev i P) from aux1_35),
          (show (((0 : ℝ)) : ℝ) ≤ (((↑q : ℝ) : ℝ)) from (@Rules.nat_rules q).1),
          (show (aux1_40 : ℝ) = ((l.dev i P) + (((↑q : ℝ) : ℝ))) from aux1_43)];
      let aux1_45 := aux1_42.2.2.2.2.2.2.2.2.2.2.1 (aux1_42.1 aux1_22 aux1_44);
      let aux1_46 : ℝ := @Rules.L true (|P.ofLp 0|);
      let aux1_47 := (@Rules.abs_rules true (P.ofLp 0)).1;
      let aux1_48 : ℝ := ((↑i : ℝ) * (↑q : ℝ) : ℝ);
      let aux1_49 : ℝ := @Rules.L true aux1_48;
      let aux1_50 : ℝ := @Rules.L true (((Nat.cast 1 : ℝ) : ℝ));
      let aux1_51 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
      let aux1_52 := @Asym.natLe 2 q p.q_ge;
      let aux1_53 := @Rules.mul_rules true (((↑i : ℝ) : ℝ)) (((↑q : ℝ) : ℝ));
      let aux1_54 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_17 aux1_52;
      let aux1_55 := aux1_53.1 aux1_22 aux1_54;
      let aux1_56 : ℝ := ((↑i : ℝ) * l.dev i P : ℝ);
      let aux1_57 := @Rules.weak_le true (|P.ofLp 0|) aux1_38 hx aux1_47 (@RealTerm.weaken ((0 : ℝ)) aux1_39
          (@chainSW ((0 : ℝ)) aux1_49 aux1_39 (show (((0 : ℝ)) : ℝ) < aux1_49 from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ aux1_19 from @chainWW ((0 : ℝ)) aux1_50 aux1_19 (@chainWW ((0 : ℝ)) (@Rules.L true 1) aux1_50
          (@RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)) (@RealTerm.eqGe aux1_50 (@Rules.L true 1)
          (@Rules.compareEq true (((Nat.cast 1 : ℝ) : ℝ)) 1 aux1_20))) (@liftLe true (((Nat.cast 1 : ℝ) : ℝ)) (((↑i : ℝ) : ℝ))
          (@Asym.natLe 1 i hi) aux1_21)), (show (((0 : ℝ)) : ℝ) < aux1_51 from @chainSW ((0 : ℝ)) (@Rules.L true 2) aux1_51
          (@chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_4))
          (@liftLe true 2 (((↑q : ℝ) : ℝ)) aux1_52 aux1_17)), (show (aux1_49 : ℝ) = (aux1_19 + aux1_51)
          from aux1_53.2.2.2.2.2.2.2.2.2.2.1 aux1_55)]) (@Rules.compareLe true false false 0 0 aux1_48 aux1_38 aux1_55
          (show (aux1_48 : ℝ) ≤ aux1_38 from by linarith only [(show (aux1_38 : ℝ) = (aux1_56 + aux1_48)
          from @Monomial.Proof.dist (((↑i : ℝ) : ℝ)) aux1_40 ((l.dev i P) + (((↑q : ℝ) : ℝ))) aux1_38 (aux1_56 + aux1_48)
          (@Monomial.Proof.rfl' aux1_38) (@Monomial.Proof.add (((↑i : ℝ) : ℝ)) (l.dev i P) (((↑q : ℝ) : ℝ)) aux1_56 aux1_48
          (@Monomial.Proof.rfl' aux1_56) (@Monomial.Proof.rfl' aux1_48)) aux1_43),
          (show ((-aux1_56) : ℝ) ≤ ((0 : ℝ)) from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_56 from
          (@Rules.mul_rules true (((↑i : ℝ) : ℝ)) (l.dev i P)).1 aux1_22 aux1_35)])]))));
      let aux1_58 : ℝ := @Rules.L true ((p.B ^ 40)⁻¹);
      let aux1_59 : ℝ := @Rules.L true (p.B ^ 40);
      let aux1_60 : ℝ := p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹);
      let aux1_61 : ℝ := |P.ofLp 0| + (p.B ^ 40)⁻¹;
      let aux1_62 := @Asym.realNLe aux1_61 aux1_60 premise1;
      let aux1_63 := @Rules.add_rule (|P.ofLp 0|) ((p.B ^ 40)⁻¹);
      let aux1_64 : ℝ := @Rules.L true (p.B ^ 3);
      let aux1_65 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
      let aux1_66 := ((@Rules.log_rules true (|P.ofLp 0|)).2).1 aux1_47;
      let aux1_67 : ℝ := p.B ^ 20 * (p.B ^ 3)⁻¹;
      let aux1_68 : ℝ := @Rules.L true aux1_67;
      let aux1_69 := @Rules.mul_rules true (p.B ^ 20) ((p.B ^ 3)⁻¹);
      let aux1_70 := aux1_69.1 (aux1_6.1 aux1_28) aux1_31;
      let aux1_71 := aux1_69.2.2.2.2.2.2.2.2.2.2.1 aux1_70;
      let aux1_72 : ℝ := l.dev i P - (p.B ^ 3)⁻¹;
      let aux1_73 := @Monomial.Proof.rfl' aux1_25;
      let aux1_74 := @Monomial.Proof.rfl' aux1_60;
      let aux1_75 := @Rules.sub_rule (l.dev i P) ((p.B ^ 3)⁻¹);
      let aux1_76 := @Project.posLe (p.B ^ 20) (l.dev i P) (2 * aux1_72) aux1_25 (2 * aux1_60) aux1_73
          (@Monomial.Proof.scale (p.B ^ 20) 2 aux1_72 aux1_60 aux1_74) (aux1_6.1 aux1_28)
          (show ((l.dev i P) : ℝ) ≤ (2 * aux1_72) from by linarith only [(show ((2 * (p.B ^ 3)⁻¹) : ℝ) ≤ (l.dev i P) from h),
          (show ((2 * (p.B ^ 3)⁻¹) : ℝ) = (2 * ((p.B ^ 3)⁻¹)) from aux1_33),
          (show (aux1_72 : ℝ) = ((l.dev i P) + (-((p.B ^ 3)⁻¹))) from aux1_75)]);
      let aux1_77 := @Monomial.Proof.dist (p.B ^ 20) aux1_72 ((l.dev i P) + (-((p.B ^ 3)⁻¹))) aux1_60 (aux1_25 +
          (-aux1_67)) aux1_74 (@Monomial.Proof.add (p.B ^ 20) (l.dev i P) (-((p.B ^ 3)⁻¹)) aux1_25 (-aux1_67) aux1_73
          (@Monomial.Proof.neg (p.B ^ 20) ((p.B ^ 3)⁻¹) aux1_67 (@Monomial.Proof.rfl' aux1_67))) aux1_75;
      let aux1_78 : ℝ := @Rules.L true (2 * (p.B ^ 3)⁻¹);
      let aux1_79 := @Rules.compareLt true false false 0 1 aux1_67 (|P.ofLp 0|) aux1_70
          (show (aux1_67 : ℝ) < (2 * (|P.ofLp 0|)) from by linarith only [(show ((18446744073709551616 *
          ((p.B ^ 40)⁻¹)) : ℝ) < 1 from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 40)⁻¹)) (@revLe
          (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))) (@Rules.L true 1) (aux1_58 + (64 * (@Rules.L true 2)))
          (@Rules.compareLe true false false 0 64 1 ((p.B ^ 40)⁻¹) @Rules.one_rule)
          (show ((aux1_58 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
          (show ((4 * aux1_58) : ℝ) ≤ (-(2125 * 1)) from by linarith only [(show ((2125 * 1) : ℝ) ≤ (4 * aux1_59)
          from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
          (show ((425 * 1) : ℝ) ≤ (32 * aux1_0) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * aux1_7) from by linarith only [
          (show (1 : ℝ) ≤ aux1_9 from @chainWW 1 (@Rules.L true 2) aux1_9 (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_4)
          (@RealTerm.eqGe aux1_9 (@Rules.L true 2) aux1_12)), (show ((297 * 1) : ℝ) ≤ (32 * aux1_10) from by linarith only [
          (show ((297 * 1) : ℝ) ≤ (128 * aux1_13) from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe
          (@Rules.L true 2) 1 aux1_4), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15)]),
          (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14)]), (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10) from aux1_11)]),
          (show (aux1_0 : ℝ) = aux1_7 from aux1_8)]), (show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3)]),
          (show (aux1_59 : ℝ) = (40 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
          (show (aux1_58 : ℝ) = (-aux1_59) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
          (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_4),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (aux1_60 : ℝ) < aux1_61 from aux1_62), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_4),
          (show (aux1_61 : ℝ) = ((|P.ofLp 0|) + ((p.B ^ 40)⁻¹)) from aux1_63), (show (aux1_65 : ℝ) = (-aux1_64) from aux1_29.1),
          (show (aux1_5 : ℝ) = (20 * (@Rules.L true p.B)) from aux1_6.2.1),
          (show (aux1_64 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_30.2.1),
          (show (aux1_60 : ℝ) = (aux1_25 + (-aux1_67)) from aux1_77), (show (aux1_0 : ℝ) = aux1_7 from aux1_8),
          (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10) from aux1_11), (show (aux1_9 : ℝ) = (@Rules.L true 2) from aux1_12),
          (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13)
          from aux1_15), (show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3),
          (show ((65536 * aux1_46) : ℝ) < ((|P.ofLp 0|) + (1048576 * 1)) from aux1_66),
          (show (aux1_78 : ℝ) = (aux1_65 + aux1_9) from (@Rules.Scale.lift true (2 * (p.B ^ 3)⁻¹)
          ((p.B ^ 3)⁻¹) false 2 1 aux1_32 rfl).1 aux1_31), (show (aux1_78 : ℝ) ≤ aux1_24
          from @liftLe true (2 * (p.B ^ 3)⁻¹) (l.dev i P) h aux1_34), (show (aux1_26 : ℝ) = (aux1_5 + aux1_24) from aux1_37),
          (show (aux1_25 : ℝ) ≤ (2 * aux1_60) from aux1_76), (show (aux1_26 : ℝ) ≤ (aux1_46 + (2 *
          (@Rules.L true 2))) from @Rules.compareLe true false false 0 2 aux1_25 (|P.ofLp 0|) aux1_36
          (show (aux1_25 : ℝ) ≤ (4 * (|P.ofLp 0|)) from by linarith only [(show (aux1_60 : ℝ) < aux1_61 from aux1_62),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_4),
          (show (aux1_61 : ℝ) = ((|P.ofLp 0|) + ((p.B ^ 40)⁻¹)) from aux1_63), (show (aux1_65 : ℝ) = (-aux1_64) from aux1_29.1),
          (show (aux1_5 : ℝ) = (20 * (@Rules.L true p.B)) from aux1_6.2.1),
          (show (aux1_64 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_30.2.1),
          (show (aux1_60 : ℝ) = (aux1_25 + (-aux1_67)) from aux1_77), (show (aux1_0 : ℝ) = aux1_7 from aux1_8),
          (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10) from aux1_11), (show (aux1_9 : ℝ) = (@Rules.L true 2) from aux1_12),
          (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13)
          from aux1_15), (show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3),
          (show (aux1_68 : ℝ) = (aux1_5 + aux1_65) from aux1_71), (show ((65536 * aux1_68) : ℝ) < (aux1_67 + (1048576 * 1))
          from ((@Rules.log_rules true aux1_67).2).1 (@RealTerm.weaken ((0 : ℝ)) aux1_67 aux1_70)),
          (show ((18446744073709551616 * ((p.B ^ 40)⁻¹)) : ℝ) < 1 from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))
          (@revLe (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))) (@Rules.L true 1) (aux1_58 + (64 * (@Rules.L true 2)))
          (@Rules.compareLe true false false 0 64 1 ((p.B ^ 40)⁻¹) @Rules.one_rule)
          (show ((aux1_58 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
          (show ((4 * aux1_58) : ℝ) ≤ (-(2125 * 1)) from by linarith only [(show ((2125 * 1) : ℝ) ≤ (4 * aux1_59)
          from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
          (show ((425 * 1) : ℝ) ≤ (32 * aux1_0) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * aux1_7) from by linarith only [
          (show (1 : ℝ) ≤ aux1_9 from @chainWW 1 (@Rules.L true 2) aux1_9 (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_4)
          (@RealTerm.eqGe aux1_9 (@Rules.L true 2) aux1_12)), (show ((297 * 1) : ℝ) ≤ (32 * aux1_10) from by linarith only [
          (show ((297 * 1) : ℝ) ≤ (128 * aux1_13) from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe
          (@Rules.L true 2) 1 aux1_4), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15)]),
          (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14)]), (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10) from aux1_11)]),
          (show (aux1_0 : ℝ) = aux1_7 from aux1_8)]), (show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3)]),
          (show (aux1_59 : ℝ) = (40 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
          (show (aux1_58 : ℝ) = (-aux1_59) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
          (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_4),
          (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (aux1_25 : ℝ) ≤ (2 * aux1_60) from aux1_76)]))]);
      let aux1_80 : ℝ := (100 * (↑q : ℝ) : ℝ);
      let aux1_81 : ℝ := @Rules.L true aux1_80;
      let aux1_82 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
      let aux1_83 : ℝ := @Rules.Scale.K true 25 1;
      let aux1_84 : ℝ := @Rules.Scale.K true 100 1;
      show False from by
          have normalize0 := (show (aux1_41 : ℝ) ≤ (aux1_24 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux1_40 (l.dev i P) aux1_44
              (show (aux1_40 : ℝ) ≤ (2 * (l.dev i P)) from by linarith only [(show (aux1_40 : ℝ) = ((l.dev i P) +
              (((↑q : ℝ) : ℝ))) from aux1_43), (show ((2 * (((↑q : ℝ) : ℝ))) : ℝ) < aux1_40
              from @RealTerm.notLe aux1_40 (2 * (((↑q : ℝ) : ℝ))) (@revLe (@RealTerm.le aux1_40 (2 * (((↑q : ℝ) : ℝ)))) aux1_41
              (aux1_51 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) (@Rules.compareLe true false false 0 1 aux1_40
              (((↑q : ℝ) : ℝ)) aux1_44) (show ((aux1_51 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux1_41 from by
              simp only [Nat.cast_zero, Nat.cast_one]
              have normalize0 := (show (aux1_68 : ℝ) < (aux1_46 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) from aux1_79)
              simp only [Nat.cast_zero, Nat.cast_one] at normalize0
              linarith only [(show (aux1_81 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_80 p.B p.q_bound
                  (show (((0 : ℝ)) : ℝ) < aux1_80 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_54),
                  (show (aux1_80 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_80
                  (((↑q : ℝ) : ℝ)) false 100 0 aux1_82)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                  (show ((@Rules.L true 2) : ℝ) = 1 from aux1_4), (show (aux1_65 : ℝ) = (-aux1_64) from aux1_29.1),
                  (show (aux1_5 : ℝ) = (20 * (@Rules.L true p.B)) from aux1_6.2.1),
                  (show (aux1_64 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_30.2.1), (show (aux1_0 : ℝ) = aux1_7 from aux1_8),
                  (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10) from aux1_11),
                  (show (aux1_84 : ℝ) = ((2 * aux1_9) + aux1_83) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
                  (show (aux1_9 : ℝ) = (@Rules.L true 2) from aux1_12), (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14),
                  (show (aux1_83 : ℝ) = (2 * aux1_13) from @Rules.Scale.Kpower true 25 2 5 rfl),
                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15),
                  (show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3), (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from aux1_18),
                  (show (aux1_19 : ℝ) ≤ aux1_16 from aux1_23), (show (aux1_81 : ℝ) = (aux1_51 + aux1_84) from
                  (@Rules.Scale.lift true aux1_80 (((↑q : ℝ) : ℝ)) false 100 1 aux1_82 rfl).1 aux1_54),
                  (show (aux1_68 : ℝ) = (aux1_5 + aux1_65) from aux1_71), (show (aux1_39 : ℝ) = (aux1_19 + aux1_41) from aux1_45),
                  (show (aux1_46 : ℝ) ≤ aux1_39 from aux1_57), normalize0])))]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from aux1_4), (show (aux1_5 : ℝ) = (20 * (@Rules.L true p.B)) from aux1_6.2.1),
              (show (aux1_0 : ℝ) = aux1_7 from aux1_8), (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10) from aux1_11),
              (show (aux1_9 : ℝ) = (@Rules.L true 2) from aux1_12), (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15),
              (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from aux1_18), (show (aux1_19 : ℝ) ≤ aux1_16 from aux1_23),
              (show (aux1_26 : ℝ) = (aux1_5 + aux1_24) from aux1_37), (show (aux1_39 : ℝ) = (aux1_19 + aux1_41) from aux1_45),
              (show (aux1_46 : ℝ) ≤ aux1_39 from aux1_57), (show (aux1_26 : ℝ) < (aux1_46 + (2 *
              (@Rules.L true 2))) from @Rules.compareLt true false false 0 2 aux1_25 (|P.ofLp 0|) aux1_36
              (show (aux1_25 : ℝ) < (4 * (|P.ofLp 0|)) from by
              have normalize0 := (show (aux1_68 : ℝ) < (aux1_46 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) from aux1_79)
              simp only [Nat.cast_zero, Nat.cast_one] at normalize0
              linarith only [(show ((18446744073709551616 * ((p.B ^ 40)⁻¹)) : ℝ) < 1
                  from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 40)⁻¹)) (@revLe
                  (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))) (@Rules.L true 1) (aux1_58 + (64 * (@Rules.L true 2)))
                  (@Rules.compareLe true false false 0 64 1 ((p.B ^ 40)⁻¹) @Rules.one_rule)
                  (show ((aux1_58 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                  (show ((4 * aux1_58) : ℝ) ≤ (-(2125 * 1)) from by linarith only [
                  (show ((2125 * 1) : ℝ) ≤ (4 * aux1_59) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 *
                  (@Rules.L true p.B)) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * aux1_0) from by linarith only [
                  (show ((425 * 1) : ℝ) ≤ (32 * aux1_7) from by linarith only [(show (1 : ℝ) ≤ aux1_9 from @chainWW 1
                  (@Rules.L true 2) aux1_9 (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_4) (@RealTerm.eqGe aux1_9
                  (@Rules.L true 2) aux1_12)), (show ((297 * 1) : ℝ) ≤ (32 * aux1_10) from by linarith only [
                  (show ((297 * 1) : ℝ) ≤ (128 * aux1_13) from by linarith only [(show (1 : ℝ) ≤
                  (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_4),
                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15)]),
                  (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14)]), (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10)
                  from aux1_11)]), (show (aux1_0 : ℝ) = aux1_7 from aux1_8)]),
                  (show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3)]), (show (aux1_59 : ℝ) = (40 *
                  (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
                  (show (aux1_58 : ℝ) = (-aux1_59) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
                  (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_4),
                  (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ))
                  (@Rules.log_one_rule true)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_60 : ℝ) < aux1_61 from aux1_62),
                  (show ((@Rules.L true 2) : ℝ) = 1 from aux1_4), (show (aux1_61 : ℝ) = ((|P.ofLp 0|) + ((p.B ^ 40)⁻¹))
                  from aux1_63), (show (aux1_65 : ℝ) = (-aux1_64) from aux1_29.1),
                  (show (aux1_5 : ℝ) = (20 * (@Rules.L true p.B)) from aux1_6.2.1),
                  (show (aux1_64 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_30.2.1), (show (aux1_0 : ℝ) = aux1_7 from aux1_8),
                  (show (aux1_7 : ℝ) = ((4 * aux1_9) + aux1_10) from aux1_11),
                  (show (aux1_9 : ℝ) = (@Rules.L true 2) from aux1_12), (show (aux1_10 : ℝ) = (4 * aux1_13) from aux1_14),
                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from aux1_15),
                  (show (aux1_0 : ℝ) ≤ (@Rules.L true p.B) from aux1_3), (show ((65536 * aux1_46) : ℝ) < ((|P.ofLp 0|) +
                  (1048576 * 1)) from aux1_66), (show (aux1_68 : ℝ) = (aux1_5 + aux1_65) from aux1_71),
                  (show (aux1_25 : ℝ) ≤ (2 * aux1_60) from aux1_76), normalize0])), normalize0]))

/- **Localization** (numerical core of t:loc). Against a profile d which
dominates both the common wall and the curved band, the positive penalty
pays for tilted affine depth everywhere. If shallow, the momentum must be
in the zone. Only the pointwise profile hypotheses at P are needed. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem locate (hi : 1 ≤ i) (hik : i ≤ p.k) {d : ℝ}
    (hwall : p.W * max 0 (-p.T * P 0 - P 1) ≤ d)
    (hband : P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ d)
    (hshallow : d + max 0 (l.penalty i P) < l.aff i P + p.zeta) :
    l.aff i P ≤ d + max 0 (l.penalty i P) ∧ P ∈ l.zone i := by
  -- The localization penalty itself confines us to a rough band.
  have hnear : l.dev i P < 2 * (p.B ^ 3)⁻¹ := by
    by_contra! h
    have hpaid := (penalty_far hi hik h).trans (le_max_right 0 _)
    have hpaid' : p.kappa * max 0 (-p.T * P 0 - P 1) ≤ d :=
      le_trans (mul_le_mul_of_nonneg_right (by exact (Classical.byContradiction
          (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 45);
                              let aux1_2 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_3 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_4 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_5 := @chainWW 1 aux1_2 (@Rules.L true p.B) (@chainWW 1 (@Rules.L true 2) aux1_2
                                  (@RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLe true 2 (((↑p.k : ℝ) : ℝ)) aux1_3 aux1_4)) (@liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_4 aux1_3));
                              let aux1_6 : ℝ := @Rules.L true ((p.B ^ 120)⁻¹);
                              let aux1_7 : ℝ := @Rules.L true (p.B ^ 120);
                              let aux1_8 : ℝ := (p.B ^ 45)⁻¹ * (p.B ^ 120)⁻¹;
                              let aux1_9 : ℝ := @Rules.L true aux1_8;
                              let aux1_10 : ℝ := @Rules.L true (p.B ^ 5000);
                              let aux1_11 := (@Rules.npowLit true p.B 5000 rfl).2;
                              let aux1_12 := @Asym.realNLe ((p.B ^ 45)⁻¹ / p.B ^ 120) (p.B ^ 5000) premise1;
                              show False from by linarith only [(show (aux1_0 : ℝ) ≤ (-(45 * 1)) from by linarith only [
                                  (show ((45 * 1) : ℝ) ≤ aux1_1 from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true p.B) from aux1_5),
                                  (show (aux1_1 : ℝ) = (45 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 45 rfl).2).2).1)]),
                                  (show (aux1_0 : ℝ) = (-aux1_1) from (@Rules.inv_rules true (p.B ^ 45)).1)]),
                                  (show (aux1_6 : ℝ) ≤ (-(120 * 1)) from by linarith only [
                                  (show ((120 * 1) : ℝ) ≤ aux1_7 from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true p.B) from aux1_5),
                                  (show (aux1_7 : ℝ) = (120 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 120 rfl).2).2).1)]),
                                  (show (aux1_6 : ℝ) = (-aux1_7) from (@Rules.inv_rules true (p.B ^ 120)).1)]),
                                  (show ((5000 * 1) : ℝ) < aux1_9 from @chainWS (5000 * 1) aux1_10 aux1_9
                                  (show ((5000 * 1) : ℝ) ≤ aux1_10 from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true p.B) from aux1_5),
                                  (show (aux1_10 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_11.2.1)])
                                  (@liftLt true (p.B ^ 5000) aux1_8 aux1_12 (aux1_11.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B
                                  (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0
                                  (@Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10)))]) p.B_ge)))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_9 : ℝ) = (aux1_0 + aux1_6) from (((((((((((@Rules.mul_rules true ((p.B ^ 45)⁻¹)
                                  ((p.B ^ 120)⁻¹)).2).2).2).2).2).2).2).2).2).2).1
                                  (@chainWS ((0 : ℝ)) (p.B ^ 5000) aux1_8 ((@Rules.powEvenRules p.B 5000
                                  (@Rules.powEven 2500)).1) aux1_12))]))) (le_max_left ..)) hwall
    linarith [aff_global (l := l) (i := i) (P := P)]
  have hs : d < l.aff i P + p.zeta :=
    lt_of_le_of_lt (le_add_of_nonneg_right (le_max_left ..)) hshallow
  have hin := in_band hnear
  specialize hband hin
  have hin' : P 0 / i ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [hin.1, p.eta_pos], by linarith [hin.2, p.eta_pos]⟩
  have hone := hz_one hi hin'.1
  -- The wall bounds the slope from below; consequently the tilt is a loss.
  have hlo : -(2 * p.T) * P 0 ≤ P 1 := by
    by_contra! h
    have hwall' : p.T * P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      le_trans (by linarith) (le_max_right ..)
    refine (not_le_of_gt hs) (le_trans ?_ hwall)
    refine le_trans (add_le_add aff_global le_rfl) ?_
    rw [abs_of_pos (by linarith : 0 < P 0)]
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := p.B ^ 5000 * max 0 (-p.B ^ 120 * P.ofLp 0 - P.ofLp 1);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := @Rules.L true (P.ofLp 0);
        let aux1_3 : ℝ := max 0 (-p.B ^ 120 * P.ofLp 0 - P.ofLp 1);
        let aux1_4 := @Rules.mul_rules true (p.B ^ 5000) aux1_3;
        let aux1_5 := (@Rules.npowLit true p.B 5000 rfl).2;
        let aux1_6 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux1_7 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_6)];
        let aux1_8 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_7 p.B_ge;
        let aux1_9 : ℝ := p.B ^ 120 * P.ofLp 0;
        let aux1_10 := @Rules.mul_rules true (p.B ^ 120) (P.ofLp 0);
        let aux1_11 := (@Rules.npowLit true p.B 120 rfl).2;
        let aux1_12 := aux1_10.1 (aux1_11.1 aux1_8) (@chainSW ((0 : ℝ)) 1 (P.ofLp 0) @Rules.one_rule hone);
        let aux1_13 := @chainSW ((0 : ℝ)) aux1_9 aux1_3 aux1_12 hwall';
        let aux1_14 := aux1_4.1 (aux1_5.1 aux1_8) aux1_13;
        let aux1_15 : ℝ := @Rules.L true ((p.B ^ 40)⁻¹);
        let aux1_16 : ℝ := @Rules.L true (p.B ^ 40);
        let aux1_17 : ℝ := @Rules.L true (10 ^ 4);
        let aux1_18 : ℝ := @Rules.Scale.K true 10000 1;
        let aux1_19 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_20 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
        let aux1_21 := @Rules.Scale.K2 true;
        let aux1_22 : ℝ := @Rules.Scale.K true 625 1;
        let aux1_23 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_24 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
        let aux1_25 := @Rules.Scale.Kpower true 625 4 5 rfl;
        let aux1_26 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
        let aux1_27 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_6;
        let aux1_28 := @liftLe true (10 ^ 4) p.B p.B_ge aux1_7;
        let aux1_29 := show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
            (show ((425 * 1) : ℝ) ≤ (32 * aux1_17) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * aux1_18)
            from by linarith only [(show (1 : ℝ) ≤ aux1_19 from @chainWW 1 (@Rules.L true 2) aux1_19 (@RealTerm.eqGe
            (@Rules.L true 2) 1 aux1_20) (@RealTerm.eqGe aux1_19 (@Rules.L true 2) aux1_21)),
            (show ((297 * 1) : ℝ) ≤ (32 * aux1_22) from by linarith only [(show ((297 * 1) : ℝ) ≤ (128 * aux1_23)
            from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_20),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_23) from aux1_24)]),
            (show (aux1_22 : ℝ) = (4 * aux1_23) from aux1_25)]), (show (aux1_18 : ℝ) = ((4 * aux1_19) + aux1_22) from aux1_26)]),
            (show (aux1_17 : ℝ) = aux1_18 from aux1_27)]), (show (aux1_17 : ℝ) ≤ (@Rules.L true p.B) from aux1_28)];
        let aux1_30 := @Rules.log_one_rule true;
        let aux1_31 : ℝ := P.ofLp 0 + (p.B ^ 45)⁻¹ / p.B ^ 120 * max 0 (-p.B ^ 120 * P.ofLp 0 - P.ofLp 1) + (p.B ^ 40)⁻¹;
        let aux1_32 : ℝ := P.ofLp 0 + (p.B ^ 45)⁻¹ / p.B ^ 120 * max 0 (-p.B ^ 120 * P.ofLp 0 - P.ofLp 1);
        let aux1_33 : ℝ := (p.B ^ 45)⁻¹ / p.B ^ 120 * max 0 (-p.B ^ 120 * P.ofLp 0 - P.ofLp 1);
        let aux1_34 : ℝ := @Rules.L true (p.B ^ 5000);
        let aux1_35 : ℝ := @Rules.L true aux1_3;
        let aux1_36 : ℝ := @Rules.L true aux1_9;
        let aux1_37 : ℝ := @Rules.L true (p.B ^ 120);
        let aux1_38 := aux1_10.2.2.2.2.2.2.2.2.2.2.1 aux1_12;
        let aux1_39 := @liftLe true aux1_9 aux1_3 hwall' aux1_12;
        let aux1_40 := aux1_4.2.2.2.2.2.2.2.2.2.2.1 aux1_14;
        let aux1_41 : ℝ := @Rules.L true aux1_33;
        let aux1_42 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
        let aux1_43 : ℝ := @Rules.L true (p.B ^ 45);
        let aux1_44 := @Rules.inv_rules true (p.B ^ 45);
        let aux1_45 : ℝ := @Rules.L true ((p.B ^ 120)⁻¹);
        let aux1_46 := @Rules.inv_rules true (p.B ^ 120);
        let aux1_47 := (@Rules.npowLit true p.B 45 rfl).2;
        let aux1_48 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹ * (p.B ^ 120)⁻¹);
        let aux1_49 := @Rules.mul_rules true ((p.B ^ 45)⁻¹) ((p.B ^ 120)⁻¹);
        let aux1_50 := aux1_49.1 (aux1_44.2.1 (aux1_47.1 aux1_8)) (aux1_46.2.1 (aux1_11.1 aux1_8));
        let aux1_51 := @Rules.mul_rules true ((p.B ^ 45)⁻¹ / p.B ^ 120) aux1_3;
        show False from by linarith only [(show (aux1_1 : ℝ) ≤ (aux1_2 + (2 *
            (@Rules.L true 2))) from @Rules.compareLe true false false 0 2 aux1_0 (P.ofLp 0) aux1_14
            (show (aux1_0 : ℝ) ≤ (4 * (P.ofLp 0)) from by linarith only [(show ((18446744073709551616 *
            ((p.B ^ 40)⁻¹)) : ℝ) < 1 from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 40)⁻¹)) (@revLe
            (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))) (@Rules.L true 1) (aux1_15 + (64 * (@Rules.L true 2)))
            (@Rules.compareLe true false false 0 64 1 ((p.B ^ 40)⁻¹) @Rules.one_rule)
            (show ((aux1_15 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
            (show ((4 * aux1_15) : ℝ) ≤ (-(2125 * 1)) from by linarith only [(show ((2125 * 1) : ℝ) ≤ (4 * aux1_16)
            from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_29),
            (show (aux1_16 : ℝ) = (40 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
            (show (aux1_15 : ℝ) = (-aux1_16) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
            (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_20),
            (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) aux1_30),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_0 : ℝ) < aux1_31 from @Asym.realNLe aux1_31 aux1_0 premise1),
            (show (aux1_31 : ℝ) = (aux1_32 + ((p.B ^ 40)⁻¹)) from @Rules.add_rule aux1_32 ((p.B ^ 40)⁻¹)),
            (show (aux1_32 : ℝ) = ((P.ofLp 0) + aux1_33) from @Rules.add_rule (P.ofLp 0) aux1_33),
            (show ((18446744073709551616 * 1) : ℝ) < aux1_0 from @RealTerm.notLe aux1_0 (18446744073709551616 * 1) (@revLe
            (@RealTerm.le aux1_0 (18446744073709551616 * 1)) aux1_1 ((@Rules.L true 1) + (64 * (@Rules.L true 2)))
            (@Rules.compareLe true false false 0 64 aux1_0 1 aux1_14) (show (((@Rules.L true 1) + (64 *
            (@Rules.L true 2))) : ℝ) < aux1_1 from by linarith only [(show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ))
            from @RealTerm.eqLe (@Rules.L true 1) ((0 : ℝ)) aux1_30), (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe
            (@Rules.L true 2) 1 aux1_20), (show ((68000 * 1) : ℝ) ≤ aux1_1 from by linarith only [
            (show ((265625 * 1) : ℝ) ≤ (4 * aux1_34) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 *
            (@Rules.L true p.B)) from aux1_29), (show (aux1_34 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_5.2.1)]),
            (show ((6375 * 1) : ℝ) ≤ (4 * aux1_35) from by linarith only [(show ((6375 * 1) : ℝ) ≤ (4 * aux1_36)
            from by linarith only [(show ((6375 * 1) : ℝ) ≤ (4 * aux1_37) from by linarith only [
            (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_29),
            (show (aux1_37 : ℝ) = (120 * (@Rules.L true p.B)) from aux1_11.2.1)]),
            (show (((0 : ℝ)) : ℝ) ≤ aux1_2 from @chainWW ((0 : ℝ)) (@Rules.L true 1) aux1_2 (@RealTerm.eqGe
            (@Rules.L true 1) ((0 : ℝ)) aux1_30) (@liftLe true 1 (P.ofLp 0) hone @Rules.one_rule)),
            (show (aux1_36 : ℝ) = (aux1_37 + aux1_2) from aux1_38)]), (show (aux1_36 : ℝ) ≤ aux1_35 from aux1_39)]),
            (show (aux1_1 : ℝ) = (aux1_34 + aux1_35) from aux1_40)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
            (show ((4 * aux1_33) : ℝ) < aux1_0 from @RealTerm.notLe aux1_0 (4 * aux1_33) (@revLe
            (@RealTerm.le aux1_0 (4 * aux1_33)) aux1_1 (aux1_41 + (2 * (@Rules.L true 2)))
            (@Rules.compareLe true false false 0 2 aux1_0 aux1_33 aux1_14) (show ((aux1_41 + (2 *
            (@Rules.L true 2))) : ℝ) < aux1_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((@Rules.L true 2) : ℝ) = 1 from aux1_20), (show (aux1_37 : ℝ) = (120 * (@Rules.L true p.B)) from aux1_11.2.1),
            (show (aux1_34 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_5.2.1), (show (aux1_42 : ℝ) = (-aux1_43) from aux1_44.1),
            (show (aux1_45 : ℝ) = (-aux1_37) from aux1_46.1), (show (aux1_43 : ℝ) = (45 * (@Rules.L true p.B)) from aux1_47.2.1),
            (show (aux1_17 : ℝ) = aux1_18 from aux1_27), (show (aux1_18 : ℝ) = ((4 * aux1_19) + aux1_22) from aux1_26),
            (show (aux1_19 : ℝ) = (@Rules.L true 2) from aux1_21), (show (aux1_22 : ℝ) = (4 * aux1_23) from aux1_25),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_23) from aux1_24),
            (show (aux1_17 : ℝ) ≤ (@Rules.L true p.B) from aux1_28), (show (aux1_1 : ℝ) = (aux1_34 + aux1_35) from aux1_40),
            (show (aux1_48 : ℝ) = (aux1_42 + aux1_45) from aux1_49.2.2.2.2.2.2.2.2.2.2.1 aux1_50),
            (show (aux1_41 : ℝ) = (aux1_48 + aux1_35) from aux1_51.2.2.2.2.2.2.2.2.2.2.1 (aux1_51.1 aux1_50 aux1_13))])))])),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_20),
            (show (aux1_37 : ℝ) = (120 * (@Rules.L true p.B)) from aux1_11.2.1),
            (show (aux1_34 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_5.2.1), (show (aux1_17 : ℝ) = aux1_18 from aux1_27),
            (show (aux1_18 : ℝ) = ((4 * aux1_19) + aux1_22) from aux1_26), (show (aux1_19 : ℝ) = (@Rules.L true 2) from aux1_21),
            (show (aux1_22 : ℝ) = (4 * aux1_23) from aux1_25), (show ((594 *
            (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_23) from aux1_24), (show (aux1_17 : ℝ) ≤ (@Rules.L true p.B) from aux1_28),
            (show (aux1_36 : ℝ) ≤ aux1_35 from aux1_39), (show (aux1_36 : ℝ) = (aux1_37 + aux1_2) from aux1_38),
            (show (aux1_1 : ℝ) = (aux1_34 + aux1_35) from aux1_40)]))
  have htn : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith)
  have htilt := (aff_support (l := l) hi hin').trans hband
  constructor
  · linarith [le_max_left (0 : ℝ) (l.penalty i P)]
  refine ⟨?_, hlo, ?_⟩
  -- Curvature now tightens the band.
  · by_contra! h
    have hgap := l.gap _ hin' h
    have hbad : l.aff i P + p.zeta ≤ i * p.psi (P 0 / i) := by
      have hζ := p.zeta_pos
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [slope_decomp hi]
      linear_combination (i : ℝ) * hgap + p.zeta * hi' + htn
    exact (not_le_of_gt hs) (hbad.trans hband)
  -- The loss due to tilting bounds the slope from above.
  · have hr : P 1 < p.zeta / p.kappa := by
      rw [lt_div_iff₀ p.kappa_pos]
      have : 0 ≤ p.kappa * (2 * p.T * P 0) := by
        have := p.kappa_pos
        have := p.T_pos
        positivity
      linarith
    have hb : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
    have hk : p.zeta / p.kappa = p.B ^ 125 := by
      change (p.B ^ 40)⁻¹ / ((p.B ^ 45)⁻¹ / p.B ^ 120) = p.B ^ 125
      rw [div_div_eq_mul_div, div_inv_eq_mul, inv_mul_eq_div,
        div_mul_eq_mul_div, ← pow_add, div_eq_iff (pow_ne_zero _ p.B_pos.ne'), ← pow_add]
    apply hr.trans_le
    rw [hk]
    exact (pow_le_pow_right₀ hb (show 125 ≤ 130 by decide)).trans
      (le_mul_of_one_le_right (pow_nonneg p.B_pos.le _) hone)

/- ### The degree-zero controller -/

/- The support estimate used for controller entries. -/
def ctrl (p : Params q) (P : Plane) := p.B ^ 6000 * (|P 0| + max (-P 1) 0)

/- A controller momentum in this zone gives negligible horizontal perturbation. -/
def ctrlZone (p : Params q) : Set Plane :=
  {P | ctrl p P < p.B ^ 4}

set_option maxRecDepth 10000 in
private theorem aff_ctrl :
    l.aff 0 P ≤ 2 * (|P 0| + max (-P 1) 0) := by
  calc
    _ ≤ _ := aff_global
    _ ≤ |P 0| + p.kappa * (p.T * |P 0| + max (-P 1) 0) := by
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ p.kappa_pos.le)
      have hT := p.T_pos
      refine max_le (add_nonneg (mul_nonneg hT.le (abs_nonneg _)) (le_max_right ..)) ?_
      rw [neg_mul, ← mul_neg, sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) hT.le) (le_max_left ..)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc, tilt_horiz]
      have hσ : p.sigma ≤ 1 := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_1 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_3 : ℝ := @Rules.L true (p.B ^ 45);
                              let aux1_4 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
                              show False from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true p.B) from @chainWW 1 aux1_0
                                  (@Rules.L true p.B) (@chainWW 1 (@Rules.L true 2) aux1_0 (@RealTerm.eqGe (@Rules.L true 2) 1
                                  (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLe true 2 (((↑p.k : ℝ) : ℝ)) aux1_1 aux1_2)) (@liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_2 aux1_1))),
                                  (show (aux1_3 : ℝ) < ((0 : ℝ)) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_4 from @chainWS ((0 : ℝ)) (@Rules.L true 1) aux1_4 (@RealTerm.eqGe
                                  (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)) (@liftLt true 1 ((p.B ^ 45)⁻¹)
                                  (@Asym.realNLe ((p.B ^ 45)⁻¹) 1 premise1) @Rules.one_rule)),
                                  (show (aux1_4 : ℝ) = (-aux1_3) from (@Rules.inv_rules true (p.B ^ 45)).1)]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_3 : ℝ) = (45 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 45 rfl).2).2).1)]))
      have hκ : p.kappa ≤ 2 := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 45);
                              let aux1_2 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_3 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_4 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_5 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_6 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_7 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_8 := show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * aux1_2) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * aux1_3) from by linarith only [
                                  (show (1 : ℝ) ≤ aux1_4 from @chainWW 1 (@Rules.L true 2) aux1_4 (@RealTerm.eqGe
                                  (@Rules.L true 2) 1 (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@RealTerm.eqGe aux1_4 (@Rules.L true 2) (@Rules.Scale.K2 true))),
                                  (show ((297 * 1) : ℝ) ≤ (32 * aux1_5) from by linarith only [
                                  (show ((297 * 1) : ℝ) ≤ (128 * aux1_6) from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_6) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)]),
                                  (show (aux1_5 : ℝ) = (4 * aux1_6) from @Rules.Scale.Kpower true 625 4 5 rfl)]),
                                  (show (aux1_3 : ℝ) = ((4 * aux1_4) + aux1_5)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl)]),
                                  (show (aux1_2 : ℝ) = aux1_3 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_7)]),
                                  (show (aux1_2 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge
                                  (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_7)]))];
                              let aux1_9 : ℝ := @Rules.L true ((p.B ^ 120)⁻¹);
                              let aux1_10 : ℝ := @Rules.L true (p.B ^ 120);
                              let aux1_11 : ℝ := (p.B ^ 45)⁻¹ * (p.B ^ 120)⁻¹;
                              let aux1_12 : ℝ := @Rules.L true aux1_11;
                              let aux1_13 := @Asym.realNLe ((p.B ^ 45)⁻¹ / p.B ^ 120) 2 premise1;
                              let aux1_14 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              show False from by linarith only [(show ((32 * aux1_0) : ℝ) ≤ (-(19125 * 1)) from by linarith only [
                                  (show ((19125 * 1) : ℝ) ≤ (32 * aux1_1) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_8),
                                  (show (aux1_1 : ℝ) = (45 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 45 rfl).2).2).1)]),
                                  (show (aux1_0 : ℝ) = (-aux1_1) from (@Rules.inv_rules true (p.B ^ 45)).1)]),
                                  (show ((4 * aux1_9) : ℝ) ≤ (-(6375 * 1)) from by linarith only [
                                  (show ((6375 * 1) : ℝ) ≤ (4 * aux1_10) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_8),
                                  (show (aux1_10 : ℝ) = (120 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 120 rfl).2).2).1)]),
                                  (show (aux1_9 : ℝ) = (-aux1_10) from (@Rules.inv_rules true (p.B ^ 120)).1)]),
                                  (show (1 : ℝ) < aux1_12 from @chainWS 1 (@Rules.L true 2) aux1_12 (@RealTerm.eqGe
                                  (@Rules.L true 2) 1 (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLt true 2 aux1_11 aux1_13 aux1_14)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_12 : ℝ) = (aux1_0 + aux1_9) from (((((((((((@Rules.mul_rules true ((p.B ^ 45)⁻¹)
                                  ((p.B ^ 120)⁻¹)).2).2).2).2).2).2).2).2).2).2).1 (@chainWS ((0 : ℝ)) 2 aux1_11
                                  (@RealTerm.weaken ((0 : ℝ)) 2 aux1_14) aux1_13))]))
      linear_combination |P 0| * hσ + (max (-P 1) 0) * hκ

set_option maxRecDepth 80000 in
theorem ctrl_dominates : l.aff 0 P ≤ ctrl p P :=
  le_trans aff_ctrl (mul_le_mul_of_nonneg_right (by exact (Classical.byContradiction
      (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 6000);
                              let aux1_1 := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
                              let aux1_2 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_3 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_4 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1) from aux1_1)];
                              show False from by linarith only [(show ((65536000 *
                                  (@Rules.L true p.B)) : ℝ) < (174763 * 1) from by linarith only [
                                  (show ((32768 * aux1_0) : ℝ) < (524289 * 1) from by linarith only [
                                  (show ((p.B ^ 6000) : ℝ) < (2 * 1) from @chainSW (p.B ^ 6000) 2 (2 * 1)
                                  (@Asym.realNLe 2 (p.B ^ 6000) premise1) (@RealTerm.eqLe 2 (2 * 1) aux1_1)),
                                  (show ((65536 * aux1_0) : ℝ) < ((p.B ^ 6000) + (1048576 * 1))
                                  from ((@Rules.log_rules true (p.B ^ 6000)).2).1 ((@Rules.powEvenRules p.B 6000
                                  (@Rules.powEven 3000)).1))]), (show (aux1_0 : ℝ) = (6000 *
                                  (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 6000 rfl).2).2).1)]),
                                  (show (1 : ℝ) ≤ aux1_2 from @chainWW 1 (@Rules.L true 2) aux1_2 (@RealTerm.eqGe
                                  (@Rules.L true 2) 1 (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLe true 2 (((↑p.k : ℝ) : ℝ)) aux1_3 aux1_4)),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_2 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_4 aux1_3))]))) (by positivity))

set_option maxRecDepth 80000 in
theorem ctrl_dominates' (h : P ∉ ctrlZone p) :
    l.aff 0 P + p.zeta ≤ ctrl p P := by
  apply le_trans (add_le_add aff_ctrl le_rfl)
  have hc : p.B ^ 4 ≤ ctrl p P := le_of_not_gt h
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_1 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux1_3 : ℝ := @Rules.L true (p.B ^ 6000);
      let aux1_4 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_5 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_6 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_7 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_6;
      let aux1_8 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_9 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_10 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
      let aux1_11 := @Rules.Scale.K2 true;
      let aux1_12 := @Rules.Scale.Kpower true 625 4 5 rfl;
      let aux1_13 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_6)];
      let aux1_14 := @liftLe true (10 ^ 4) p.B p.B_ge aux1_13;
      let aux1_15 : ℝ := p.B ^ 6000 * (|P.ofLp 0| + max (-P.ofLp 1) 0);
      let aux1_16 : ℝ := @Rules.L true aux1_15;
      let aux1_17 : ℝ := 2 * (|P.ofLp 0| + max (-P.ofLp 1) 0) + (p.B ^ 40)⁻¹;
      let aux1_18 : ℝ := @Rules.L true aux1_17;
      let aux1_19 := @Asym.realNLe aux1_17 aux1_15 premise1;
      let aux1_20 := (@Rules.npowLit true p.B 4 rfl).2;
      let aux1_21 := aux1_20.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_13 p.B_ge);
      let aux1_22 := @chainSW ((0 : ℝ)) (p.B ^ 4) aux1_15 aux1_21 hc;
      let aux1_23 := @liftLt true aux1_15 aux1_17 aux1_19 aux1_22;
      let aux1_24 : ℝ := |P.ofLp 0| + max (-P.ofLp 1) 0;
      let aux1_25 : ℝ := @Rules.L true aux1_24;
      let aux1_26 := (((((@Rules.mul_rules true (p.B ^ 6000) aux1_24).2).2).2).2).2;
      let aux1_27 : ℝ := 2 * (|P.ofLp 0| + max (-P.ofLp 1) 0);
      let aux1_28 : ℝ := @Rules.L true aux1_27;
      let aux1_29 : ℝ := |P.ofLp 0| + max (-P.ofLp 1) 0;
      let aux1_30 := @chainWS ((0 : ℝ)) aux1_15 aux1_17 (@chainWW ((0 : ℝ)) (p.B ^ 4) aux1_15 ((@Rules.powEvenRules p.B 4
          (@Rules.powEven 2)).1) hc) aux1_19;
      let aux1_31 := @Rules.add_rule aux1_27 ((p.B ^ 40)⁻¹);
      let aux1_32 : ℝ := @Rules.L true ((p.B ^ 40)⁻¹);
      let aux1_33 : ℝ := @Rules.L true (p.B ^ 40);
      let aux1_34 := show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
          (show ((425 * 1) : ℝ) ≤ (32 * aux1_5) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * aux1_4) from by linarith only [
          (show (1 : ℝ) ≤ aux1_8 from @chainWW 1 (@Rules.L true 2) aux1_8 (@RealTerm.eqGe (@Rules.L true 2) 1 aux1_2)
          (@RealTerm.eqGe aux1_8 (@Rules.L true 2) aux1_11)), (show ((297 * 1) : ℝ) ≤ (32 * aux1_9) from by linarith only [
          (show ((297 * 1) : ℝ) ≤ (128 * aux1_0) from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe
          (@Rules.L true 2) 1 aux1_2), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1)]),
          (show (aux1_9 : ℝ) = (4 * aux1_0) from aux1_12)]), (show (aux1_4 : ℝ) = ((4 * aux1_8) + aux1_9) from aux1_10)]),
          (show (aux1_5 : ℝ) = aux1_4 from aux1_7)]), (show (aux1_5 : ℝ) ≤ (@Rules.L true p.B) from aux1_14)];
      let aux1_35 := @Rules.log_one_rule true;
      let aux1_36 : ℝ := @Rules.L true (p.B ^ 4);
      show False from by
          have normalize0 := (show (aux1_18 : ℝ) ≤ (aux1_28 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux1_17 aux1_27 aux1_30
              (show (aux1_17 : ℝ) ≤ (2 * aux1_27) from by linarith only [(show (aux1_17 : ℝ) = (aux1_27 + ((p.B ^ 40)⁻¹))
              from aux1_31), (show (((p.B ^ 40)⁻¹) : ℝ) ≤ aux1_27 from by linarith only [
              (show ((18446744073709551616 * ((p.B ^ 40)⁻¹)) : ℝ) < 1 from @RealTerm.notLe 1 (18446744073709551616 *
              ((p.B ^ 40)⁻¹)) (@revLe (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))) (@Rules.L true 1) (aux1_32 + (64 *
              (@Rules.L true 2))) (@Rules.compareLe true false false 0 64 1 ((p.B ^ 40)⁻¹) @Rules.one_rule)
              (show ((aux1_32 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
              (show ((4 * aux1_32) : ℝ) ≤ (-(2125 * 1)) from by linarith only [(show ((2125 * 1) : ℝ) ≤ (4 * aux1_33)
              from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_34),
              (show (aux1_33 : ℝ) = (40 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
              (show (aux1_32 : ℝ) = (-aux1_33) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
              (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_2),
              (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) aux1_35),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((166153499473114484112975882535043071 * 1) : ℝ) <
              (18446744073709551616 * aux1_27) from by linarith only [(show ((18446744073709551616 * ((p.B ^ 40)⁻¹)) : ℝ) < 1
              from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 40)⁻¹)) (@revLe
              (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))) (@Rules.L true 1) (aux1_32 + (64 * (@Rules.L true 2)))
              (@Rules.compareLe true false false 0 64 1 ((p.B ^ 40)⁻¹) @Rules.one_rule)
              (show ((aux1_32 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
              (show ((4 * aux1_32) : ℝ) ≤ (-(2125 * 1)) from by linarith only [(show ((2125 * 1) : ℝ) ≤ (4 * aux1_33)
              from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_34),
              (show (aux1_33 : ℝ) = (40 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
              (show (aux1_32 : ℝ) = (-aux1_33) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
              (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_2),
              (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ)) aux1_35),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))), (show ((9007199254740992 * 1) : ℝ) < aux1_17
              from @RealTerm.notLe aux1_17 (9007199254740992 * 1) (@revLe (@RealTerm.le aux1_17 (9007199254740992 * 1)) aux1_18
              ((@Rules.L true 1) + (53 * (@Rules.L true 2))) (@Rules.compareLe true false false 0 53 aux1_17 1 aux1_30)
              (show (((@Rules.L true 1) + (53 * (@Rules.L true 2))) : ℝ) < aux1_18 from by linarith only [
              (show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L true 1) ((0 : ℝ)) aux1_35),
              (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_2),
              (show ((425 * 1) : ℝ) < (8 * aux1_18) from by linarith only [(show ((425 * 1) : ℝ) ≤ (8 * aux1_16)
              from by linarith only [(show ((425 * 1) : ℝ) ≤ (8 * aux1_36) from by linarith only [
              (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_34),
              (show (aux1_36 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_20.2.1)]),
              (show (aux1_36 : ℝ) ≤ aux1_16 from @liftLe true (p.B ^ 4) aux1_15 hc aux1_21)]),
              (show (aux1_16 : ℝ) < aux1_18 from aux1_23)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
              (show (aux1_17 : ℝ) = (aux1_27 + ((p.B ^ 40)⁻¹)) from aux1_31)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
              (show (aux1_3 : ℝ) = (6000 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 6000 rfl).2).2).1),
              (show (aux1_5 : ℝ) = aux1_4 from aux1_7), (show (aux1_4 : ℝ) = ((4 * aux1_8) + aux1_9) from aux1_10),
              (show (aux1_8 : ℝ) = (@Rules.L true 2) from aux1_11), (show (aux1_9 : ℝ) = (4 * aux1_0) from aux1_12),
              (show (aux1_5 : ℝ) ≤ (@Rules.L true p.B) from aux1_14), (show (aux1_16 : ℝ) < aux1_18 from aux1_23),
              (show (aux1_16 : ℝ) = (aux1_3 + aux1_25) from aux1_26.2.2.2.2.2.1 aux1_22),
              (show (aux1_28 : ℝ) = (aux1_25 + aux1_8) from (@Rules.Scale.lift true aux1_27 aux1_29 false 2 1
              (@Rules.Scale.left 2 aux1_29 false 2 1 (@Rules.Scale.nat 2)) rfl).1 (@RealTerm.notLe aux1_24 ((0 : ℝ)) (@revLe
              (@RealTerm.le aux1_24 ((0 : ℝ))) aux1_15 ((0 : ℝ)) (aux1_26.1 ((@Rules.powEvenRules p.B 6000
              (@Rules.powEven 3000)).1)) aux1_22))), normalize0]))

set_option maxRecDepth 80000 in
private theorem ctrl_small (h : P ∈ ctrlZone p) : |P 0| ≤ p.w0 := by
  change ctrl p P < _ at h
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_1 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_2 : ℝ := @Rules.L true (p.B ^ 15);
      let aux1_3 : ℝ := @Rules.L true ((p.B ^ 15)⁻¹);
      let aux1_4 := @Rules.inv_rules true (p.B ^ 15);
      let aux1_5 : ℝ := @Rules.L true (p.B ^ 6000);
      let aux1_6 := (@Rules.npowLit true p.B 6000 rfl).2;
      let aux1_7 := (@Rules.npowLit true p.B 15 rfl).2;
      let aux1_8 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_9 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_10 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_11 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_12 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_13 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_10)];
      let aux1_14 : ℝ := @Rules.L true (|P.ofLp 0|);
      let aux1_15 := @Asym.realNLe (|P.ofLp 0|) ((p.B ^ 15)⁻¹) premise1;
      let aux1_16 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_13 p.B_ge;
      let aux1_17 := aux1_4.2.1 (aux1_7.1 aux1_16);
      let aux1_18 : ℝ := p.B ^ 6000 * (|P.ofLp 0| + max (-P.ofLp 1) 0);
      let aux1_19 : ℝ := @Rules.L true aux1_18;
      let aux1_20 : ℝ := |P.ofLp 0| + max (-P.ofLp 1) 0;
      let aux1_21 := @Rules.mul_rules true (p.B ^ 6000) aux1_20;
      let aux1_22 := @chainWS ((0 : ℝ)) ((p.B ^ 15)⁻¹) (|P.ofLp 0|) (@RealTerm.weaken ((0 : ℝ)) ((p.B ^ 15)⁻¹) aux1_17) aux1_15;
      let aux1_23 := ((@Rules.max_rules (-P.ofLp 1) 0).2).1;
      let aux1_24 := @Rules.add_rule (|P.ofLp 0|) (max (-P.ofLp 1) 0);
      let aux1_25 := aux1_21.1 (aux1_6.1 aux1_16) (show (((0 : ℝ)) : ℝ) < aux1_20 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (|P.ofLp 0|) from aux1_22), (show (((0 : ℝ)) : ℝ) ≤ (max (-P.ofLp 1) 0) from aux1_23),
          (show (aux1_20 : ℝ) = ((|P.ofLp 0|) + (max (-P.ofLp 1) 0)) from aux1_24)]);
      let aux1_26 : ℝ := @Rules.L true aux1_20;
      show False from by linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from
          (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_1 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
          (show (aux1_3 : ℝ) = (-aux1_2) from aux1_4.1), (show (aux1_5 : ℝ) = (6000 * (@Rules.L true p.B)) from aux1_6.2.1),
          (show (aux1_2 : ℝ) = (15 * (@Rules.L true p.B)) from aux1_7.2.1),
          (show (aux1_9 : ℝ) = aux1_8 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_10),
          (show (aux1_8 : ℝ) = ((4 * aux1_11) + aux1_12) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_11 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_12 : ℝ) = (4 * aux1_0) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show (aux1_9 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_13),
          (show (aux1_3 : ℝ) < aux1_14 from @liftLt true ((p.B ^ 15)⁻¹) (|P.ofLp 0|) aux1_15 aux1_17),
          (show (aux1_19 : ℝ) < aux1_1 from @liftLt true aux1_18 (p.B ^ 4) h aux1_25),
          (show (aux1_19 : ℝ) = (aux1_5 + aux1_26) from aux1_21.2.2.2.2.2.2.2.2.2.2.1 aux1_25),
          (show (aux1_14 : ℝ) ≤ aux1_26 from @Rules.compareLe true false false 0 0 (|P.ofLp 0|) aux1_20 aux1_22
          (show ((|P.ofLp 0|) : ℝ) ≤ aux1_20 from by linarith only [(show (aux1_20 : ℝ) = ((|P.ofLp 0|) + (max (-P.ofLp 1) 0))
          from aux1_24), (show ((-(max (-P.ofLp 1) 0)) : ℝ) ≤ ((0 : ℝ)) from by linarith only [
          (show (((0 : ℝ)) : ℝ) ≤ (max (-P.ofLp 1) 0) from aux1_23)])]))]))

set_option maxRecDepth 80000 in
private theorem ctrl_aff (h : P ∈ ctrlZone p) : l.aff 0 P ≤ 1 := by
  apply le_trans aff_ctrl
  change ctrl p P < _ at h
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := p.B ^ 6000 * (|P.ofLp 0| + max (-P.ofLp 1) 0);
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_3 : ℝ := |P.ofLp 0| + max (-P.ofLp 1) 0;
      let aux1_4 := @Rules.mul_rules true (p.B ^ 6000) aux1_3;
      let aux1_5 := (@Rules.npowLit true p.B 6000 rfl).2;
      let aux1_6 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_7 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_6)];
      let aux1_8 : ℝ := 2 * (|P.ofLp 0| + max (-P.ofLp 1) 0);
      let aux1_9 := @Asym.realNLe aux1_8 1 premise1;
      let aux1_10 : ℝ := |P.ofLp 0| + max (-P.ofLp 1) 0;
      let aux1_11 := @Rules.Scale.left 2 aux1_10 false 2 1 (@Rules.Scale.nat 2);
      let aux1_12 := show (((0 : ℝ)) : ℝ) < aux1_3 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_8
          from @chainWS ((0 : ℝ)) 1 aux1_8 (@RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule) aux1_9),
          (show (aux1_8 : ℝ) = (2 * aux1_3) from @Rules.Scale.linear aux1_8 aux1_10 false 2 0 aux1_11)];
      let aux1_13 := aux1_4.1 (aux1_5.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_7 p.B_ge)) aux1_12;
      let aux1_14 : ℝ := @Rules.L true (p.B ^ 6000);
      let aux1_15 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_16 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_17 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_18 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_19 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_20 : ℝ := @Rules.L true aux1_8;
      let aux1_21 : ℝ := @Rules.L true aux1_3;
      show False from by linarith only [(show (aux1_1 : ℝ) < aux1_2 from @liftLt true aux1_0 (p.B ^ 4) h aux1_13),
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ))
          from @Rules.log_one_rule true), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
          (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_2 : ℝ) = (4 *
          (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
          (show (aux1_14 : ℝ) = (6000 * (@Rules.L true p.B)) from aux1_5.2.1),
          (show (aux1_16 : ℝ) = aux1_15 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_6),
          (show (aux1_15 : ℝ) = ((4 * aux1_17) + aux1_18) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_17 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_18 : ℝ) = (4 * aux1_19) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_19) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_7),
          (show ((@Rules.L true 1) : ℝ) < aux1_20 from @liftLt true 1 aux1_8 aux1_9 @Rules.one_rule),
          (show (aux1_20 : ℝ) = (aux1_21 + aux1_17) from (@Rules.Scale.lift true aux1_8 aux1_10 false 2 1 aux1_11 rfl).1 aux1_12),
          (show (aux1_1 : ℝ) = (aux1_14 + aux1_21) from aux1_4.2.2.2.2.2.2.2.2.2.2.1 aux1_13)]))

/- A zone slightly enlarged to absorb the controller in one step. -/
def buffer (l : Tangent p p.psi) (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ 2 * p.w0 ∧ l.aff i P ≤ 1 + p.B ^ 2}

private theorem dev_shift (hi : 1 ≤ i) :
    |l.dev i (P + Q) - l.dev i Q| ≤ |P 0| := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [sub_sub_sub_cancel_right, PiLp.add_apply, add_div, add_sub_cancel_right, abs_div,
    Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast hi)

set_option maxRecDepth 80000 in
theorem ctrl_add_buffer (hi : 1 ≤ i) (hik : i ≤ p.k)
    (hc : P ∈ ctrlZone p) (hQ : Q ∈ l.zone i) : P + Q ∈ l.buffer i := by
  constructor
  · have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
    linarith [hQ.1, (abs_le.mp this).2]
  · have he := aff_add l 0 i P Q
    rw [zero_add] at he
    rw [he]
    exact add_le_add (ctrl_aff hc) (zone_aff hi hik hQ)

private theorem zero_ctrlZone : (0 : Plane) ∈ ctrlZone p := by
  have := p.B_pos
  simp [ctrlZone, ctrl, pow_pos this]

set_option maxRecDepth 80000 in
theorem zone_buffer (hi : 1 ≤ i) (hik : i ≤ p.k) : l.zone i ⊆ l.buffer i :=
  fun P h => zero_add P ▸ ctrl_add_buffer hi hik zero_ctrlZone h

set_option maxRecDepth 80000 in
theorem buffer_shift (hi : 1 ≤ i) (hc : P ∈ ctrlZone p)
    (h : P + Q ∈ l.buffer i) : Q ∈ l.strip i := by
  have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
  have hQ : l.dev i Q ≤ 3 * p.w0 := by
    linarith [h.1, (abs_le.mp this).1]
  exact hQ.trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 3 1;
                         let aux1_1 : ℝ := @Rules.L true (p.B ^ 3);
                         let aux1_2 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
                         let aux1_3 := @Rules.inv_rules true (p.B ^ 3);
                         let aux1_4 : ℝ := @Rules.L true ((p.B ^ 15)⁻¹);
                         let aux1_5 : ℝ := @Rules.L true (p.B ^ 15);
                         let aux1_6 := @Rules.inv_rules true (p.B ^ 15);
                         let aux1_7 := (@Rules.npowLit true p.B 3 rfl).2;
                         let aux1_8 := (@Rules.npowLit true p.B 15 rfl).2;
                         let aux1_9 : ℝ := @Rules.Scale.K true 10000 1;
                         let aux1_10 : ℝ := @Rules.L true (10 ^ 4);
                         let aux1_11 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                         let aux1_12 : ℝ := @Rules.Scale.K true 2 1;
                         let aux1_13 : ℝ := @Rules.Scale.K true 625 1;
                         let aux1_14 : ℝ := @Rules.Scale.K true 1 2;
                         let aux1_15 : ℝ := @Rules.Scale.K true 5 1;
                         let aux1_16 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                             (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                             (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_11)];
                         let aux1_17 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹ * 2⁻¹);
                         let aux1_18 := @Rules.Scale.right ((p.B ^ 3)⁻¹) 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1
                             (@Rules.Scale.nat 2));
                         let aux1_19 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_16 p.B_ge;
                         let aux1_20 := aux1_3.2.1 (aux1_7.1 aux1_19);
                         let aux1_21 : ℝ := @Rules.L true (3 * (p.B ^ 15)⁻¹);
                         show False from by linarith only [(show ((256 * aux1_0) : ℝ) ≤ (406 * (@Rules.L true 2)) from
                             (@Rules.Scale.enclose true 3 256 405 406 rfl rfl).2),
                             (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                             (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                             (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_2 : ℝ) = (-aux1_1) from aux1_3.1),
                             (show (aux1_4 : ℝ) = (-aux1_5) from aux1_6.1),
                             (show (aux1_1 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_7.2.1),
                             (show (aux1_5 : ℝ) = (15 * (@Rules.L true p.B)) from aux1_8.2.1),
                             (show (aux1_10 : ℝ) = aux1_9 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_11),
                             (show (aux1_9 : ℝ) = ((4 * aux1_12) + aux1_13)
                             from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                             (show (aux1_14 : ℝ) = (-aux1_12) from @Rules.Scale.Kinv true 2),
                             (show (aux1_12 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                             (show (aux1_13 : ℝ) = (4 * aux1_15) from @Rules.Scale.Kpower true 625 4 5 rfl),
                             (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_15) from
                             (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                             (show (aux1_10 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_16),
                             (show (aux1_17 : ℝ) = (aux1_2 + aux1_14) from (@Rules.Scale.lift true ((p.B ^ 3)⁻¹ * 2⁻¹)
                             ((p.B ^ 3)⁻¹) false 1 2 aux1_18 rfl).1 aux1_20),
                             (show (aux1_21 : ℝ) = (aux1_4 + aux1_0) from (@Rules.Scale.lift true (3 * (p.B ^ 15)⁻¹)
                             ((p.B ^ 15)⁻¹) false 3 1 (@Rules.Scale.left 3 ((p.B ^ 15)⁻¹) false 3 1
                             (@Rules.Scale.nat 3)) rfl).1 (aux1_6.2.1 (aux1_8.1 aux1_19))),
                             (show (aux1_17 : ℝ) < aux1_21 from @liftLt true ((p.B ^ 3)⁻¹ * 2⁻¹) (3 * (p.B ^ 15)⁻¹)
                             (@Asym.realNLe (3 * (p.B ^ 15)⁻¹) ((p.B ^ 3)⁻¹ / 2) premise1)
                             (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹ * 2⁻¹) from by linarith only [
                             (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹) from aux1_20),
                             (show ((2 * ((p.B ^ 3)⁻¹ * 2⁻¹)) : ℝ) = ((p.B ^ 3)⁻¹)
                             from @Rules.Scale.linear ((p.B ^ 3)⁻¹ * 2⁻¹) ((p.B ^ 3)⁻¹) false 1 1 aux1_18)]))])))

theorem buffer_strip : l.buffer i ⊆ l.strip i :=
  fun _ h => h.1.trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹ * 2⁻¹);
                              let aux1_1 : ℝ := @Rules.L true (2 * (p.B ^ 15)⁻¹);
                              let aux1_2 := @Rules.inv_rules true (p.B ^ 3);
                              let aux1_3 := (@Rules.npowLit true p.B 3 rfl).2;
                              let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
                              let aux1_6 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge;
                              let aux1_7 := aux1_2.2.1 (aux1_3.1 aux1_6);
                              let aux1_8 := @Rules.Scale.right ((p.B ^ 3)⁻¹) 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1
                                  (@Rules.Scale.nat 2));
                              let aux1_9 : ℝ := @Rules.L true (p.B ^ 3);
                              let aux1_10 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
                              let aux1_11 : ℝ := @Rules.L true ((p.B ^ 15)⁻¹);
                              let aux1_12 : ℝ := @Rules.L true (p.B ^ 15);
                              let aux1_13 := @Rules.inv_rules true (p.B ^ 15);
                              let aux1_14 := (@Rules.npowLit true p.B 15 rfl).2;
                              let aux1_15 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_16 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_17 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_18 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_19 : ℝ := @Rules.Scale.K true 1 2;
                              let aux1_20 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                                  from @liftLt true ((p.B ^ 3)⁻¹ * 2⁻¹) (2 * (p.B ^ 15)⁻¹)
                                  (@Asym.realNLe (2 * (p.B ^ 15)⁻¹) ((p.B ^ 3)⁻¹ / 2) premise1)
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹ * 2⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 3)⁻¹) from aux1_7),
                                  (show ((2 * ((p.B ^ 3)⁻¹ * 2⁻¹)) : ℝ) = ((p.B ^ 3)⁻¹)
                                  from @Rules.Scale.linear ((p.B ^ 3)⁻¹ * 2⁻¹) ((p.B ^ 3)⁻¹) false 1 1 aux1_8)])),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_10 : ℝ) = (-aux1_9) from aux1_2.1),
                                  (show (aux1_11 : ℝ) = (-aux1_12) from aux1_13.1),
                                  (show (aux1_9 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_3.2.1),
                                  (show (aux1_12 : ℝ) = (15 * (@Rules.L true p.B)) from aux1_14.2.1),
                                  (show (aux1_16 : ℝ) = aux1_15 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
                                  (show (aux1_15 : ℝ) = ((4 * aux1_17) + aux1_18)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_19 : ℝ) = (-aux1_17) from @Rules.Scale.Kinv true 2),
                                  (show (aux1_17 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_18 : ℝ) = (4 * aux1_20) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_20) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_16 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
                                  (show (aux1_0 : ℝ) = (aux1_10 + aux1_19) from
                                  (@Rules.Scale.lift true ((p.B ^ 3)⁻¹ * 2⁻¹) ((p.B ^ 3)⁻¹) false 1 2 aux1_8 rfl).1 aux1_7),
                                  (show (aux1_1 : ℝ) = (aux1_11 + aux1_17) from
                                  (@Rules.Scale.lift true (2 * (p.B ^ 15)⁻¹) ((p.B ^ 15)⁻¹) false 2 1
                                  (@Rules.Scale.left 2 ((p.B ^ 15)⁻¹) false 2 1
                                  (@Rules.Scale.nat 2)) rfl).1 (aux1_13.2.1 (aux1_14.1 aux1_6)))])))

theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 :=
  le_trans (add_le_add h.2 le_rfl) (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (1 + p.B ^ 2);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 2);
                              let aux1_2 := (@Rules.powEvenRules p.B 2 (@Rules.powEven 1)).1;
                              let aux1_3 := @Rules.add_rule 1 (p.B ^ 2);
                              let aux1_4 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_5 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_6 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_7 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                              let aux1_8 := @Rules.Scale.K2 true;
                              let aux1_9 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_10 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_11 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
                              let aux1_12 := @Rules.Scale.Kpower true 625 4 5 rfl;
                              let aux1_13 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
                              let aux1_14 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_15 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_14;
                              let aux1_16 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_14)];
                              let aux1_17 := @liftLe true (10 ^ 4) p.B p.B_ge aux1_16;
                              let aux1_18 := show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * aux1_4) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * aux1_5) from by linarith only [
                                  (show (1 : ℝ) ≤ aux1_6 from @chainWW 1 (@Rules.L true 2) aux1_6 (@RealTerm.eqGe
                                  (@Rules.L true 2) 1 aux1_7) (@RealTerm.eqGe aux1_6 (@Rules.L true 2) aux1_8)),
                                  (show ((297 * 1) : ℝ) ≤ (32 * aux1_9) from by linarith only [
                                  (show ((297 * 1) : ℝ) ≤ (128 * aux1_10) from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_7),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_10) from aux1_11)]),
                                  (show (aux1_9 : ℝ) = (4 * aux1_10) from aux1_12)]),
                                  (show (aux1_5 : ℝ) = ((4 * aux1_6) + aux1_9) from aux1_13)]),
                                  (show (aux1_4 : ℝ) = aux1_5 from aux1_15)]),
                                  (show (aux1_4 : ℝ) ≤ (@Rules.L true p.B) from aux1_17)];
                              let aux1_19 := (((@Rules.npowLit true p.B 2 rfl).2).2).1;
                              let aux1_20 : ℝ := @Rules.L true (p.B ^ 4);
                              let aux1_21 := (@Rules.npowLit true p.B 4 rfl).2;
                              let aux1_22 : ℝ := 1 + p.B ^ 2 + (p.B ^ 40)⁻¹;
                              let aux1_23 : ℝ := @Rules.L true aux1_22;
                              let aux1_24 := @Asym.realNLe aux1_22 (p.B ^ 4) premise1;
                              let aux1_25 := @liftLt true (p.B ^ 4) aux1_22 aux1_24 (aux1_21.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_16 p.B_ge));
                              let aux1_26 := @chainWS ((0 : ℝ)) (p.B ^ 4) aux1_22 ((@Rules.powEvenRules p.B 4
                                  (@Rules.powEven 2)).1) aux1_24;
                              let aux1_27 := @Rules.add_rule (1 + p.B ^ 2) ((p.B ^ 40)⁻¹);
                              let aux1_28 : ℝ := @Rules.L true ((p.B ^ 40)⁻¹);
                              let aux1_29 : ℝ := @Rules.L true (p.B ^ 40);
                              let aux1_30 := @Rules.log_one_rule true;
                              show False from by
                                  have normalize0 := (show (aux1_0 : ℝ) ≤ (aux1_1 + ((↑(1 : ℕ) : ℝ) *
                                      (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (1 + p.B ^ 2) (p.B ^ 2)
                                      (show (((0 : ℝ)) : ℝ) < (1 + p.B ^ 2) from by linarith only [
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                      (show (((0 : ℝ)) : ℝ) ≤ (p.B ^ 2) from aux1_2),
                                      (show ((1 + p.B ^ 2) : ℝ) = (1 + (p.B ^ 2)) from aux1_3)])
                                      (show ((1 + p.B ^ 2) : ℝ) ≤ (2 * (p.B ^ 2)) from by linarith only [
                                      (show ((1 + p.B ^ 2) : ℝ) = (1 + (p.B ^ 2)) from aux1_3),
                                      (show (1 : ℝ) ≤ (p.B ^ 2) from by linarith only [
                                      (show ((692224 * 1) : ℝ) < (p.B ^ 2) from by linarith only [
                                      (show ((425 * 1) : ℝ) ≤ (16 * aux1_1) from by linarith only [
                                      (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_18),
                                      (show (aux1_1 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_19)]),
                                      (show ((65536 * aux1_1) : ℝ) < ((p.B ^ 2) + (1048576 * 1))
                                      from ((@Rules.log_rules true (p.B ^ 2)).2).1 aux1_2)]),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
                                  simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                                  have normalize1 := (show (aux1_23 : ℝ) ≤ (aux1_0 + ((↑(1 : ℕ) : ℝ) *
                                      (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux1_22 (1 + p.B ^ 2) aux1_26
                                      (show (aux1_22 : ℝ) ≤ (2 * (1 + p.B ^ 2)) from by linarith only [
                                      (show (aux1_22 : ℝ) = ((1 + p.B ^ 2) + ((p.B ^ 40)⁻¹)) from aux1_27),
                                      (show (((p.B ^ 40)⁻¹) : ℝ) ≤ (1 + p.B ^ 2) from by linarith only [
                                      (show ((18446744073709551616 * ((p.B ^ 40)⁻¹)) : ℝ) < 1
                                      from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 40)⁻¹)) (@revLe
                                      (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))) (@Rules.L true 1) (aux1_28 + (64 *
                                      (@Rules.L true 2))) (@Rules.compareLe true false false 0 64 1
                                      ((p.B ^ 40)⁻¹) @Rules.one_rule) (show ((aux1_28 + (64 * (@Rules.L true 2))) : ℝ) <
                                      (@Rules.L true 1) from by linarith only [(show ((4 * aux1_28) : ℝ) ≤ (-(2125 * 1))
                                      from by linarith only [(show ((2125 * 1) : ℝ) ≤ (4 * aux1_29) from by linarith only [
                                      (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_18),
                                      (show (aux1_29 : ℝ) = (40 * (@Rules.L true p.B))
                                      from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
                                      (show (aux1_28 : ℝ) = (-aux1_29) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
                                      (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_7),
                                      (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe
                                      (@Rules.L true 1) ((0 : ℝ)) aux1_30), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                                      (show ((166153499473114484112975882535043071 * 1) : ℝ) < (18446744073709551616 *
                                      (1 + p.B ^ 2)) from by linarith only [(show ((18446744073709551616 *
                                      ((p.B ^ 40)⁻¹)) : ℝ) < 1 from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 40)⁻¹))
                                      (@revLe (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 40)⁻¹)))
                                      (@Rules.L true 1) (aux1_28 + (64 * (@Rules.L true 2)))
                                      (@Rules.compareLe true false false 0 64 1 ((p.B ^ 40)⁻¹) @Rules.one_rule)
                                      (show ((aux1_28 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                                      (show ((4 * aux1_28) : ℝ) ≤ (-(2125 * 1)) from by linarith only [
                                      (show ((2125 * 1) : ℝ) ≤ (4 * aux1_29) from by linarith only [
                                      (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_18),
                                      (show (aux1_29 : ℝ) = (40 * (@Rules.L true p.B))
                                      from (((@Rules.npowLit true p.B 40 rfl).2).2).1)]),
                                      (show (aux1_28 : ℝ) = (-aux1_29) from (@Rules.inv_rules true (p.B ^ 40)).1)]),
                                      (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_7),
                                      (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe
                                      (@Rules.L true 1) ((0 : ℝ)) aux1_30), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                                      (show ((9007199254740992 * 1) : ℝ) < aux1_22
                                      from @RealTerm.notLe aux1_22 (9007199254740992 * 1) (@revLe
                                      (@RealTerm.le aux1_22 (9007199254740992 * 1)) aux1_23 ((@Rules.L true 1) + (53 *
                                      (@Rules.L true 2))) (@Rules.compareLe true false false 0 53 aux1_22 1 aux1_26)
                                      (show (((@Rules.L true 1) + (53 * (@Rules.L true 2))) : ℝ) < aux1_23 from by linarith only [
                                      (show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe
                                      (@Rules.L true 1) ((0 : ℝ)) aux1_30),
                                      (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_7),
                                      (show ((425 * 1) : ℝ) < (8 * aux1_23) from by linarith only [
                                      (show ((425 * 1) : ℝ) ≤ (8 * aux1_20) from by linarith only [
                                      (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from aux1_18),
                                      (show (aux1_20 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_21.2.1)]),
                                      (show (aux1_20 : ℝ) < aux1_23 from aux1_25)]),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                                      (show (aux1_22 : ℝ) = ((1 + p.B ^ 2) + ((p.B ^ 40)⁻¹)) from aux1_27)]),
                                      (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])]))
                                  simp only [Nat.cast_zero, Nat.cast_one] at normalize1
                                  linarith only [normalize0, (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                      (show ((@Rules.L true 2) : ℝ) = 1 from aux1_7),
                                      (show (aux1_20 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_21.2.1),
                                      (show (aux1_1 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_19),
                                      (show (aux1_4 : ℝ) = aux1_5 from aux1_15),
                                      (show (aux1_5 : ℝ) = ((4 * aux1_6) + aux1_9) from aux1_13),
                                      (show (aux1_6 : ℝ) = (@Rules.L true 2) from aux1_8),
                                      (show (aux1_9 : ℝ) = (4 * aux1_10) from aux1_12),
                                      (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_10) from aux1_11),
                                      (show (aux1_4 : ℝ) ≤ (@Rules.L true p.B) from aux1_17),
                                      (show (aux1_20 : ℝ) < aux1_23 from aux1_25), normalize1])))

theorem zone_paid (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P + p.zeta ≤ p.B ^ 4 :=
  buffer_paid (zone_buffer hi hik h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end

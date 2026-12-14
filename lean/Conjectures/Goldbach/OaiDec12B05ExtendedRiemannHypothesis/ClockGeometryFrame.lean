import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ComparisonFrameExistence

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/JobTag.lean -/
section

/- # Postcondition of a job: tag

In an algebraic tag test the job computes, in the output sector of the packet, the product bit *
anchor, scaled by `γ ^ d` (`d` is the number of scaled slots). This is contingent on a
single one of the low signals passing tag one in the window band. In directions outside the
sector it is zero. All these assertions are modulo passing tag `m`; and we only care about
momenta with horizontal coordinate near one. -/

section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}

/- Tag postcondition for an output signal `r`. -/
def Tag (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (k : Type) [Field k] (A : SpectralAlgebra k p.m) (t : CoreTest K A E),
    t.Available T → t.red γ ≠ 0 →
    ∀ i : Fin p.B,
      (∀ P : Momentum, ↑(p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * p.b : ℝ) →
        A.Pass 1 (t.eval (j.low i)) P) →
      (∀ P, j.Iw.Endpoint P →
        A.Pass p.m (t.eval (fun e => γ ^ p.d * (j.bit e * j.y e) - r e)) P) ∧
      (∀ P : Momentum, P.ClockHoriz → ¬ j.Iw.Endpoint P →
        A.Pass p.m (t.eval r) P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Frame.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

/- Inverse of the fixed split prime. -/
def ρ : ℝ := 1 / p.q

/- Lower end of the clock interval. -/
def L : ℝ := 1 - ρ p

/- Upper end of the clock interval. -/
def H : ℝ := 1 + 3 * ρ p

/- Grid resolution and one-step slack. -/
def δ : ℝ := p.a / 100

/- Convenient linear estimates for `linarith`. -/
set_option maxRecDepth 10000 in
lemma rates :
    0 < ρ p ∧ ρ p ≤ 1 / 1000 ∧
      0 < p.a ∧ p.a ≤ ρ p ∧ p.a ≤ p.b ∧
      L p = 1 - ρ p ∧ H p = 1 + 3 * ρ p ∧ δ p = p.a / 100 := by
  have hρ : 0 < ρ p ∧ ρ p ≤ 1 / 1000 := by
    exact (⟨Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_1 : ℝ := (1 * (↑p.q : ℝ)⁻¹ : ℝ);
        show False from by linarith only [(show ((1000000 * 1) : ℝ) ≤ (((↑p.q : ℝ) : ℝ))
            from @chainWW (1000000 * 1) aux1_0 (((↑p.q : ℝ) : ℝ)) (@RealTerm.eqGe aux1_0 (1000000 * 1)
            (@Rules.Scale.linear aux1_0 1 false 1000000 0 (@Rules.Scale.nat 1000000))) (@Asym.natLe 1000000 p.q p.q_lower)),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((((↑p.q : ℝ) : ℝ)) : ℝ) ≤ ((0 : ℝ))
            from @RealTerm.notLt ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (@revLt (@RealTerm.lt ((0 : ℝ)) (((↑p.q : ℝ) : ℝ))) ((0 : ℝ))
            (((↑p.q : ℝ)⁻¹ : ℝ)) (((@Rules.inv_rules true (((↑p.q : ℝ) : ℝ))).2).1)
            (@chainWW (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_1 ((0 : ℝ)) (@RealTerm.eqGe aux1_1 (((↑p.q : ℝ)⁻¹ : ℝ))
            (@Rules.Scale.linear aux1_1 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 0 (@Rules.Scale.left 1
            (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one))) (@Asym.realNLt 0 ((1 /
            (↑p.q : ℝ) : ℝ)) premise1))))]), Classical.byContradiction (fun premise1
            => let aux1_0 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_1 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_2 : ℝ := @Rules.L true aux1_1;
        let aux1_3 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux1_4 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_5 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
        let aux1_6 := @Rules.Scale.K2 true;
        let aux1_7 : ℝ := @Rules.Scale.K true 15625 1;
        let aux1_8 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_9 := @Rules.Scale.enclose true 5 256 594 595 rfl rfl;
        let aux1_10 := @Rules.Scale.nat 1000000;
        let aux1_11 : ℝ := @Rules.L true (((↑p.q : ℝ)⁻¹ : ℝ));
        let aux1_12 : ℝ := (1 * (↑p.q : ℝ)⁻¹ : ℝ);
        let aux1_13 : ℝ := @Rules.L true aux1_12;
        let aux1_14 : ℝ := @Rules.L true (1 * 1000⁻¹);
        let aux1_15 : ℝ := @Rules.Scale.K true 1 1000;
        let aux1_16 : ℝ := @Rules.Scale.K true 1000 1;
        let aux1_17 : ℝ := @Rules.Scale.K true 125 1;
        let aux1_18 := @Rules.Scale.mul 1 1000⁻¹ false 1 1 false 1 1000 @Rules.Scale.one (@Rules.Scale.inv 1000 false 1000 1
            (@Rules.Scale.nat 1000));
        show False from by linarith only [(show ((1275 * 1) : ℝ) ≤ (64 * aux1_0) from by linarith only [
            (show ((1275 * 1) : ℝ) ≤ (64 * aux1_2) from by linarith only [(show ((1275 * 1) : ℝ) ≤ (64 * aux1_3)
            from by linarith only [(show (1 : ℝ) ≤ aux1_4 from @chainWW 1 (@Rules.L true 2) aux1_4 (@RealTerm.eqGe
            (@Rules.L true 2) 1 aux1_5) (@RealTerm.eqGe aux1_4 (@Rules.L true 2) aux1_6)),
            (show ((891 * 1) : ℝ) ≤ (64 * aux1_7) from by linarith only [(show ((297 * 1) : ℝ) ≤ (128 * aux1_8)
            from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_5),
            (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_8) from aux1_9.1)]),
            (show (aux1_7 : ℝ) = (6 * aux1_8) from @Rules.Scale.Kpower true 15625 6 5 rfl)]),
            (show (aux1_3 : ℝ) = ((6 * aux1_4) + aux1_7) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl)]),
            (show (aux1_2 : ℝ) = aux1_3 from @Rules.Scale.liftUnit true aux1_1 false 1000000 1 aux1_10)]),
            (show (aux1_2 : ℝ) ≤ aux1_0 from @liftLe true aux1_1 (((↑p.q : ℝ) : ℝ)) (@Asym.natLe 1000000 p.q p.q_lower)
            (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_1 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_1 1 false 1000000 0 aux1_10)]))]),
            (show ((-(2553 * 1)) : ℝ) < (256 * aux1_11) from by linarith only [(show ((-(2553 * 1)) : ℝ) < (256 * aux1_13)
            from by linarith only [(show ((-(2553 * 1)) : ℝ) ≤ (256 * aux1_14) from by linarith only [
            (show ((-(2553 * 1)) : ℝ) ≤ (256 * aux1_15) from by linarith only [(show ((256 * aux1_16) : ℝ) ≤ (2553 * 1)
            from by linarith only [(show (aux1_4 : ℝ) ≤ 1 from @chainWW aux1_4 (@Rules.L true 2) 1 (@RealTerm.eqLe aux1_4
            (@Rules.L true 2) aux1_6) (@RealTerm.eqLe (@Rules.L true 2) 1 aux1_5)),
            (show ((256 * aux1_17) : ℝ) ≤ (1785 * 1) from by linarith only [(show ((256 * aux1_8) : ℝ) ≤ (595 * 1)
            from by linarith only [(show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_5),
            (show ((256 * aux1_8) : ℝ) ≤ (595 * (@Rules.L true 2)) from aux1_9.2)]),
            (show (aux1_17 : ℝ) = (3 * aux1_8) from @Rules.Scale.Kpower true 125 3 5 rfl)]),
            (show (aux1_16 : ℝ) = ((3 * aux1_4) + aux1_17) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl)]),
            (show (aux1_15 : ℝ) = (-aux1_16) from @Rules.Scale.Kinv true 1000)]),
            (show (aux1_14 : ℝ) = aux1_15 from @Rules.Scale.liftUnit true (1 * 1000⁻¹) false 1 1000 aux1_18)]),
            (show (aux1_14 : ℝ) < aux1_13 from @liftLt true (1 * 1000⁻¹) aux1_12
            (@Asym.realNLe ((1 / (↑p.q : ℝ) : ℝ)) (1 / 1000) premise1) (show (((0 : ℝ)) : ℝ) < (1 * 1000⁻¹) from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((1000 * (1 * 1000⁻¹)) : ℝ) = 1
            from @Rules.Scale.linear (1 * 1000⁻¹) 1 false 1 999 aux1_18)]))]),
            (show (aux1_13 : ℝ) = aux1_11 from @Rules.compareEq true aux1_12 (((↑p.q : ℝ)⁻¹ : ℝ))
            (@Rules.Scale.linear aux1_12 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 0 (@Rules.Scale.left 1
            (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one)))]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_11 : ℝ) = (-aux1_0) from (@Rules.inv_rules true (((↑p.q : ℝ) : ℝ))).1)])⟩)
  refine ⟨hρ.1, hρ.2, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_1 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_2 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_3 := @chainSW ((0 : ℝ)) aux1_2 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_2 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_2 : ℝ) = (1000000 * 1)
            from @Rules.Scale.linear aux1_2 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
            (@Asym.natLe 1000000 p.q ((Params.lower p).1));
        let aux1_4 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_3 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
        let aux1_5 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_6 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_7 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_8 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
        let aux1_9 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_10 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
        let aux1_11 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * 1) : ℝ);
        let aux1_12 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_13 : ℝ := ((↑p.q : ℝ) * 1 : ℝ);
        let aux1_14 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_15 := @Monomial.Proof.single (((↑p.q : ℝ) : ℝ));
        let aux1_16 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_17 := @Monomial.Proof.single aux1_9;
        let aux1_18 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_19 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_20 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) * (↑p.q : ℝ) : ℝ);
        let aux1_21 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_22 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m * p.B) : ℝ) * 1) : ℝ);
        let aux1_23 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) * 1 : ℝ);
        let aux1_24 := @Monomial.Proof.single aux1_21;
        let aux1_25 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_26 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
        let aux1_27 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_28 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        show False from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
            from @chainSW ((0 : ℝ)) aux1_0 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_1 aux1_0 (((@Rules.npowLit true
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_4) (@RealTerm.eqGe aux1_0 aux1_1 (@Rules.nat_pow p.B 500)))
            (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))), (show (aux1_5 : ℝ) ≤ ((0 : ℝ))
            from @RealTerm.notLt ((0 : ℝ)) aux1_5 (@revLt (@RealTerm.lt ((0 : ℝ)) aux1_5) ((0 : ℝ)) aux1_6
            ((@Rules.mul_rules true aux1_7 aux1_5).1 ((@Rules.mul_rules true (((↑p.q : ℝ) : ℝ))
            (((↑p.B : ℝ) : ℝ))).1 aux1_3 aux1_4)) (@chainWW aux1_6 aux1_8 ((0 : ℝ)) (@RealTerm.eqGe aux1_8 aux1_6
            (@Monomial.Proof.dist aux1_7 aux1_9 aux1_5 aux1_8 aux1_6 (@Monomial.Proof.join (((↑p.q : ℝ) * (↑p.B : ℝ) * (Nat.cast
            (4 * p.m) : ℝ) : ℝ)) aux1_8 aux1_10 (@Monomial.Proof.merge aux1_7 aux1_9 aux1_11 aux1_12 aux1_10
            (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_13 aux1_14 aux1_11 aux1_15 aux1_16
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_14 aux1_14 (@Monomial.Proof.left aux1_14))) aux1_17
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) aux1_14 aux1_12 aux1_18
            (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_12 aux1_12 (@Monomial.Proof.left aux1_12))))
            (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_19 aux1_13 aux1_18 aux1_10 aux1_15
            (@Monomial.Proof.merge aux1_9 (((↑p.B : ℝ) : ℝ)) aux1_12 aux1_14 aux1_18 aux1_17 aux1_16
            (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_12 1 aux1_12 (@Monomial.Proof.right aux1_12)))
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_18 aux1_18 (@Monomial.Proof.left aux1_18))))
            (@Monomial.Proof.rfl' aux1_6) (@Rules.nat_mul 4 p.m))) (@chainWW aux1_8 aux1_20 ((0 : ℝ))
            (@RealTerm.eqGe aux1_20 aux1_8 (@Monomial.Proof.dist (((↑p.q : ℝ) : ℝ)) aux1_21 aux1_19 aux1_20 aux1_8
            (@Monomial.Proof.join (((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ)) aux1_20 aux1_22
            (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_21 aux1_13 aux1_23 aux1_22 aux1_15 aux1_24
            (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_23 aux1_23 (@Monomial.Proof.left aux1_23)))
            (@Monomial.Proof.merge aux1_21 (((↑p.q : ℝ) : ℝ)) aux1_23 aux1_13 aux1_22 aux1_24 aux1_15
            (@Monomial.Proof.takeR (((↑p.q : ℝ) : ℝ)) aux1_23 1 aux1_23 (@Monomial.Proof.right aux1_23))))
            (@Monomial.Proof.rfl' aux1_8) (@Rules.nat_mul (4 * p.m) p.B))) ((((((((@Rules.mul_rules true aux1_21
            (((↑p.q : ℝ) : ℝ))).2).2).2).2).2).2).1 (@RealTerm.notLt ((0 : ℝ)) aux1_21 (@revLt
            (@RealTerm.lt ((0 : ℝ)) aux1_21) ((0 : ℝ)) aux1_25 ((@Rules.mul_rules true aux1_26 aux1_21).1
            (show (((0 : ℝ)) : ℝ) < aux1_26 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.q : ℝ) : ℝ)) from aux1_3),
            (show (aux1_26 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_26 (((↑p.q : ℝ) : ℝ)) false 10 0
            (@Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10)))])) (@RealTerm.notLt ((0 : ℝ)) aux1_25
            (@revLt (@RealTerm.lt ((0 : ℝ)) aux1_25) ((0 : ℝ)) aux1_27 (((@Rules.inv_rules true aux1_25).2).1)
            (@chainWW aux1_27 aux1_28 ((0 : ℝ)) (@RealTerm.eqGe aux1_28 aux1_27 (@Rules.Scale.linear aux1_28 aux1_27 false 1 0
            (@Rules.Scale.left 1 aux1_27 false 1 1 @Rules.Scale.one))) (@Asym.realNLt 0 ((1 / (10 * (↑p.q : ℝ) * (Nat.cast
            (4 * p.m * p.B) : ℝ)) : ℝ)) premise1)))))) ((@Rules.nat_rules p.q).1)))))),
            (show (aux1_5 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ))) from @Rules.Scale.linear aux1_5 (((↑p.m : ℝ) : ℝ)) false 4 0
            (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)))]))
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (1 * (↑p.q : ℝ)⁻¹ : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 := @Asym.realNLe ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ)) ((1 / (↑p.q : ℝ) : ℝ)) premise1;
        let aux1_5 := @Rules.inv_rules true (((↑p.q : ℝ) : ℝ));
        let aux1_6 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_7 := @Rules.Scale.nat 1000000;
        let aux1_8 := show (((0 : ℝ)) : ℝ) < aux1_6 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (aux1_6 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_6 1 false 1000000 0 aux1_7)];
        let aux1_9 := @Asym.natLe 1000000 p.q ((Params.lower p).1);
        let aux1_10 := @chainSW ((0 : ℝ)) aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_8 aux1_9;
        let aux1_11 := @Rules.Scale.linear aux1_0 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 0
            (@Rules.Scale.left 1 (((↑p.q : ℝ)⁻¹ : ℝ)) false 1 1 @Rules.Scale.one);
        let aux1_12 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_13 : ℝ := @Rules.L true aux1_12;
        let aux1_14 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_15 : ℝ := @Rules.L true aux1_14;
        let aux1_16 := @Rules.nat_pow p.B 500;
        let aux1_17 : ℝ := @Rules.L true (((↑p.q : ℝ)⁻¹ : ℝ));
        let aux1_18 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_19 : ℝ := @Rules.L true aux1_18;
        let aux1_20 := @Rules.Scale.linear aux1_2 aux1_18 false 1 0 (@Rules.Scale.left 1 aux1_18 false 1 1 @Rules.Scale.one);
        let aux1_21 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_22 := (@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2;
        let aux1_23 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_24 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_25 : ℝ := @Rules.L true aux1_24;
        let aux1_26 := @Rules.inv_rules true aux1_24;
        let aux1_27 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_28 : ℝ := @Rules.L true aux1_27;
        let aux1_29 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_30 : ℝ := @Rules.L true aux1_29;
        let aux1_31 := @Rules.nat_mul (4 * p.m) p.B;
        let aux1_32 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_33 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_34 : ℝ := @Rules.Scale.K true 10 1;
        let aux1_35 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_36 : ℝ := @Rules.L true aux1_35;
        let aux1_37 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_38 : ℝ := @Rules.L true aux1_37;
        let aux1_39 : ℝ := @Rules.Scale.K true 4 1;
        let aux1_40 : ℝ := @Rules.Scale.K true 1000000 1;
        let aux1_41 : ℝ := @Rules.L true aux1_6;
        let aux1_42 : ℝ := @Rules.Scale.K true 15625 1;
        let aux1_43 := @Asym.natLe p.q p.B (((Params.lower p).2).1);
        let aux1_44 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
        let aux1_45 : ℝ := @Rules.L true aux1_44;
        let aux1_46 := @Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 (@Rules.Scale.nat 10);
        let aux1_47 : ℝ := @Rules.L true (((↑p.m : ℝ) : ℝ));
        let aux1_48 := @Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1);
        let aux1_49 := @chainSW ((0 : ℝ)) aux1_12 aux1_14 (aux1_22.1 (@chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ))
            (((↑p.B : ℝ) : ℝ)) aux1_10 aux1_43)) (@RealTerm.eqGe aux1_14 aux1_12 aux1_16);
        let aux1_50 := (((((@Rules.mul_rules true aux1_44 aux1_29).2).2).2).2).2;
        let aux1_51 := (@Rules.nat_rules p.q).1;
        show False from by
            have normalize0 := (show (aux1_34 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_32) + aux1_33)
                from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux1_1 : ℝ) < aux1_3 from @liftLt true aux1_0 aux1_2 aux1_4
                (@chainSW ((0 : ℝ)) (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_0 (aux1_5.2.1 aux1_10)
                (@RealTerm.eqGe aux1_0 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_11))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                (show (aux1_15 : ℝ) = aux1_13 from @Rules.compareEq true aux1_14 aux1_12 aux1_16),
                (show (aux1_1 : ℝ) = aux1_17 from @Rules.compareEq true aux1_0 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_11),
                (show (aux1_3 : ℝ) = aux1_19 from @Rules.compareEq true aux1_2 aux1_18 aux1_20),
                (show (aux1_13 : ℝ) = (500 * aux1_21) from aux1_22.2.1), (show (aux1_17 : ℝ) = (-aux1_23) from aux1_5.1),
                (show (aux1_19 : ℝ) = (-aux1_25) from aux1_26.1), (show (aux1_30 : ℝ) = aux1_28
                from @Rules.compareEq true aux1_29 aux1_27 aux1_31), normalize0,
                (show (aux1_38 : ℝ) = aux1_36 from @Rules.compareEq true aux1_37 aux1_35 (@Rules.nat_mul 4 p.m)),
                (show (aux1_32 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_33) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                (show (aux1_39 : ℝ) = (2 * aux1_32) from @Rules.Scale.Kpower true 4 2 2 rfl),
                (show (aux1_41 : ℝ) = aux1_40 from @Rules.Scale.liftUnit true aux1_6 false 1000000 1 aux1_7),
                (show (aux1_40 : ℝ) = ((6 * aux1_32) + aux1_42) from @Rules.Scale.Kproduct true 1000000 6 2 15625 rfl rfl),
                (show (aux1_42 : ℝ) = (6 * aux1_33) from @Rules.Scale.Kpower true 15625 6 5 rfl),
                (show (aux1_41 : ℝ) ≤ aux1_23 from @liftLe true aux1_6 (((↑p.q : ℝ) : ℝ)) aux1_9 aux1_8),
                (show (aux1_23 : ℝ) ≤ aux1_21 from @liftLe true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_43 aux1_10),
                (show (aux1_45 : ℝ) = (aux1_23 + aux1_34) from (@Rules.Scale.lift true aux1_44
                (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_46 rfl).1 aux1_10), (show (aux1_15 : ℝ) ≤ aux1_47
                from @liftLe true aux1_14 (((↑p.m : ℝ) : ℝ)) aux1_48 aux1_49),
                (show (aux1_25 : ℝ) = (aux1_45 + aux1_30) from aux1_50.2.2.2.2.2.1 (@RealTerm.notLe aux1_24 ((0 : ℝ)) (@revLe
                (@RealTerm.le aux1_24 ((0 : ℝ))) aux1_18 ((0 : ℝ)) aux1_26.2.2.2.2 (@chainSW ((0 : ℝ)) aux1_2 aux1_18
                (@chainWS ((0 : ℝ)) aux1_0 aux1_2 (@chainWW ((0 : ℝ)) (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_0 (aux1_5.2.2.2.1 aux1_51)
                (@RealTerm.eqGe aux1_0 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_11)) aux1_4) (@RealTerm.eqLe aux1_2 aux1_18 aux1_20))))),
                (show (aux1_36 : ℝ) = (aux1_47 + aux1_39) from (@Rules.Scale.lift true aux1_35 (((↑p.m : ℝ) : ℝ)) false 4 1
                (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)) rfl).1
                (@chainSW ((0 : ℝ)) aux1_14 (((↑p.m : ℝ) : ℝ)) aux1_49 aux1_48)),
                (show (aux1_28 : ℝ) = (aux1_38 + aux1_21) from (((((((((((@Rules.mul_rules true aux1_37
                (((↑p.B : ℝ) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@chainSW ((0 : ℝ)) aux1_29 aux1_27
                (@RealTerm.notLe aux1_29 ((0 : ℝ)) (@revLe (@RealTerm.le aux1_29 ((0 : ℝ))) aux1_24 ((0 : ℝ)) (aux1_50.1
                (show (((0 : ℝ)) : ℝ) ≤ aux1_44 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from aux1_51),
                (show (aux1_44 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_44
                (((↑p.q : ℝ) : ℝ)) false 10 0 aux1_46)])) (@RealTerm.notLe aux1_24 ((0 : ℝ)) (@revLe
                (@RealTerm.le aux1_24 ((0 : ℝ))) aux1_18 ((0 : ℝ)) aux1_26.2.2.2.2 (@chainSW ((0 : ℝ)) aux1_2 aux1_18
                (@chainWS ((0 : ℝ)) aux1_0 aux1_2 (@chainWW ((0 : ℝ)) (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_0 (aux1_5.2.2.2.1 aux1_51)
                (@RealTerm.eqGe aux1_0 (((↑p.q : ℝ)⁻¹ : ℝ)) aux1_11)) aux1_4) (@RealTerm.eqLe aux1_2 aux1_18 aux1_20))))))
                (@RealTerm.eqLe aux1_29 aux1_27 aux1_31)))]))
  · exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (10 * ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_1 : ℝ := @Rules.L true aux1_0;
        let aux1_2 : ℝ := (1 * (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_3 : ℝ := @Rules.L true aux1_2;
        let aux1_4 := @Asym.realNLe ((1 / (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ)) : ℝ)) ((10 / ((↑p.q : ℝ) * (Nat.cast
            (4 * p.m * p.B) : ℝ)) : ℝ)) premise1;
        let aux1_5 : ℝ := (((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_6 : ℝ := ((↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_7 := @Rules.inv_rules true aux1_6;
        let aux1_8 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_9 := @Rules.mul_rules true (((↑p.q : ℝ) : ℝ)) aux1_8;
        let aux1_10 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
        let aux1_11 := @chainSW ((0 : ℝ)) aux1_10 (((↑p.q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < aux1_10 from by linarith only [
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_10 : ℝ) = (1000000 * 1)
            from @Rules.Scale.linear aux1_10 1 false 1000000 0 (@Rules.Scale.nat 1000000))])
            (@Asym.natLe 1000000 p.q ((Params.lower p).1));
        let aux1_12 : ℝ := (10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
        let aux1_13 : ℝ := (10 * (↑p.q : ℝ) : ℝ);
        let aux1_14 := (((((@Rules.mul_rules true aux1_13 aux1_8).2).2).2).2).2;
        let aux1_15 := (@Rules.nat_rules p.q).1;
        let aux1_16 := @Rules.Scale.nat 10;
        let aux1_17 := @Rules.Scale.left 10 (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_16;
        let aux1_18 : ℝ := ((10 * (↑p.q : ℝ) * (Nat.cast (4 * p.m * p.B) : ℝ))⁻¹ : ℝ);
        let aux1_19 := @Rules.inv_rules true aux1_12;
        let aux1_20 := @Rules.Scale.left 10 aux1_5 false 10 1 aux1_16;
        let aux1_21 := @Rules.Scale.linear aux1_0 aux1_5 false 10 0 aux1_20;
        let aux1_22 := @Rules.Scale.linear aux1_2 aux1_18 false 1 0 (@Rules.Scale.left 1 aux1_18 false 1 1 @Rules.Scale.one);
        let aux1_23 := aux1_7.2.1 (aux1_9.1 aux1_11 (@RealTerm.notLe aux1_8 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_8 ((0 : ℝ))) aux1_12 ((0 : ℝ)) (aux1_14.1 (show (((0 : ℝ)) : ℝ) ≤ aux1_13 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from aux1_15), (show (aux1_13 : ℝ) = (10 * (((↑p.q : ℝ) : ℝ)))
            from @Rules.Scale.linear aux1_13 (((↑p.q : ℝ) : ℝ)) false 10 0 aux1_17)])) (@RealTerm.notLe aux1_12 ((0 : ℝ)) (@revLe
            (@RealTerm.le aux1_12 ((0 : ℝ))) aux1_18 ((0 : ℝ)) aux1_19.2.2.2.2 (@chainSW ((0 : ℝ)) aux1_2 aux1_18
            (@chainWS ((0 : ℝ)) aux1_0 aux1_2 (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [
            (show (((0 : ℝ)) : ℝ) ≤ aux1_5 from aux1_7.2.2.2.1 (aux1_9.2.2.2.2.1 aux1_15 ((@Rules.nat_rules (4 * p.m * p.B)).1))),
            (show (aux1_0 : ℝ) = (10 * aux1_5) from aux1_21)]) aux1_4) (@RealTerm.eqLe aux1_2 aux1_18 aux1_22)))))));
        let aux1_24 : ℝ := @Rules.L true aux1_18;
        let aux1_25 : ℝ := @Rules.L true aux1_6;
        let aux1_26 : ℝ := @Rules.L true aux1_5;
        let aux1_27 : ℝ := @Rules.L true aux1_12;
        let aux1_28 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_29 : ℝ := @Rules.L true aux1_28;
        let aux1_30 : ℝ := @Rules.L true aux1_8;
        let aux1_31 := @Rules.nat_mul (4 * p.m) p.B;
        let aux1_32 : ℝ := @Rules.Scale.K true 2 1;
        let aux1_33 : ℝ := @Rules.Scale.K true 5 1;
        let aux1_34 : ℝ := @Rules.Scale.K true 10 1;
        let aux1_35 : ℝ := ((↑p.q : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ)) : ℝ);
        let aux1_36 : ℝ := @Rules.L true aux1_35;
        let aux1_37 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_38 : ℝ := @Rules.L true aux1_37;
        let aux1_39 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
        let aux1_40 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
        let aux1_41 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
        let aux1_42 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
        let aux1_43 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
        let aux1_44 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
        let aux1_45 := @Monomial.Proof.single aux1_39;
        let aux1_46 := @Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_43 aux1_43 (@Monomial.Proof.left aux1_43);
        let aux1_47 := @Monomial.Proof.merge aux1_39 (((↑p.B : ℝ) : ℝ)) aux1_43 aux1_42 aux1_41 aux1_45 aux1_44
            (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_43 1 aux1_43 (@Monomial.Proof.right aux1_43));
        let aux1_48 := @Rules.nat_mul 4 p.m;
        let aux1_49 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
        let aux1_50 : ℝ := @Rules.L true aux1_49;
        let aux1_51 : ℝ := ((↑p.q : ℝ) * (↑p.B : ℝ) : ℝ);
        let aux1_52 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1)) : ℝ);
        let aux1_53 : ℝ := ((↑p.q : ℝ) * ((↑p.B : ℝ) * 1) : ℝ);
        let aux1_54 : ℝ := ((↑p.q : ℝ) * 1 : ℝ);
        let aux1_55 := @Monomial.Proof.single (((↑p.q : ℝ) : ℝ));
        let aux1_56 : ℝ := @Rules.L true (((↑p.q : ℝ) : ℝ));
        let aux1_57 : ℝ := @Rules.L true aux1_13;
        let aux1_58 : ℝ := @Rules.L true aux1_51;
        let aux1_59 : ℝ := @Rules.L true (((↑p.B : ℝ) : ℝ));
        let aux1_60 := @Rules.mul_rules true (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ));
        let aux1_61 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_11 (@Asym.natLe p.q p.B (((Params.lower p).2).1));
        let aux1_62 := aux1_60.1 aux1_11 aux1_61;
        let aux1_63 : ℝ := @Rules.L true aux1_40;
        let aux1_64 := @Rules.mul_rules true (((↑p.B : ℝ) : ℝ)) aux1_40;
        let aux1_65 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
        let aux1_66 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
        let aux1_67 := show (((0 : ℝ)) : ℝ) < aux1_40 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑p.m : ℝ) : ℝ))
            from @chainSW ((0 : ℝ)) aux1_65 (((↑p.m : ℝ) : ℝ)) (@chainSW ((0 : ℝ)) aux1_66 aux1_65 (((@Rules.npowLit true
            (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_61) (@RealTerm.eqGe aux1_65 aux1_66 (@Rules.nat_pow p.B 500)))
            (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))), (show (aux1_40 : ℝ) = (4 * (((↑p.m : ℝ) : ℝ)))
            from @Rules.Scale.linear aux1_40 (((↑p.m : ℝ) : ℝ)) false 4 0 (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ))
            (((↑p.m : ℝ) : ℝ)) false 4 1 (@Rules.Scale.nat 4)))];
        let aux1_68 := @Rules.mul_rules true aux1_51 aux1_40;
        show False from by
            have normalize0 := (show (aux1_34 : ℝ) = (((↑(1 : ℕ) : ℝ) * aux1_32) + aux1_33)
                from @Rules.Scale.Kproduct true 10 1 2 5 rfl rfl)
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux1_1 : ℝ) < aux1_3 from @liftLt true aux1_0 aux1_2 aux1_4
                (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_5 from aux1_23),
                (show (aux1_0 : ℝ) = (10 * aux1_5) from aux1_21)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                (show (aux1_3 : ℝ) = aux1_24 from @Rules.compareEq true aux1_2 aux1_18 aux1_22),
                (show (aux1_26 : ℝ) = (-aux1_25) from aux1_7.1), (show (aux1_24 : ℝ) = (-aux1_27) from aux1_19.1),
                (show (aux1_30 : ℝ) = aux1_29 from @Rules.compareEq true aux1_8 aux1_28 aux1_31), normalize0,
                (show (aux1_32 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_33) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                (show (aux1_25 : ℝ) = aux1_36 from @Rules.compareEq true aux1_6 aux1_35
                (@Monomial.Proof.dist (((↑p.q : ℝ) : ℝ)) aux1_8 aux1_28 aux1_6 aux1_35 (@Monomial.Proof.rfl' aux1_6)
                (@Monomial.Proof.rfl' aux1_35) aux1_31)), (show (aux1_29 : ℝ) = aux1_38
                from @Rules.compareEq true aux1_28 aux1_37 (@Monomial.Proof.dist
                (((↑p.B : ℝ) : ℝ)) aux1_39 aux1_40 aux1_28 aux1_37 (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast
                (4 * p.m) : ℝ) : ℝ)) aux1_28 aux1_41 (@Monomial.Proof.merge
                (((↑p.B : ℝ) : ℝ)) aux1_39 aux1_42 aux1_43 aux1_41 aux1_44 aux1_45 aux1_46) aux1_47)
                (@Monomial.Proof.rfl' aux1_37) aux1_48)), (show (aux1_36 : ℝ) = aux1_50
                from @Rules.compareEq true aux1_35 aux1_49 (@Monomial.Proof.dist aux1_51 aux1_39 aux1_40 aux1_35 aux1_49
                (@Monomial.Proof.join (((↑p.q : ℝ) * (↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_35 aux1_52
                (@Monomial.Proof.merge aux1_51 aux1_39 aux1_53 aux1_43 aux1_52
                (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ)) aux1_54 aux1_42 aux1_53 aux1_55 aux1_44
                (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_42 aux1_42 (@Monomial.Proof.left aux1_42))) aux1_45
                (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) aux1_42 aux1_43 aux1_41 aux1_46))
                (@Monomial.Proof.merge (((↑p.q : ℝ) : ℝ)) aux1_28 aux1_54 aux1_41 aux1_52 aux1_55 aux1_47
                (@Monomial.Proof.takeL (((↑p.q : ℝ) : ℝ)) 1 aux1_41 aux1_41 (@Monomial.Proof.left aux1_41))))
                (@Monomial.Proof.rfl' aux1_49) aux1_48)), (show (aux1_57 : ℝ) = (aux1_56 + aux1_34) from
                (@Rules.Scale.lift true aux1_13 (((↑p.q : ℝ) : ℝ)) false 10 1 aux1_17 rfl).1 aux1_11),
                (show (aux1_58 : ℝ) = (aux1_56 + aux1_59) from aux1_60.2.2.2.2.2.2.2.2.2.2.1 aux1_62),
                (show (aux1_27 : ℝ) = (aux1_57 + aux1_30) from aux1_14.2.2.2.2.2.1 (@RealTerm.notLe aux1_12 ((0 : ℝ)) (@revLe
                (@RealTerm.le aux1_12 ((0 : ℝ))) aux1_18 ((0 : ℝ)) aux1_19.2.2.2.2 (@chainSW ((0 : ℝ)) aux1_2 aux1_18
                (@chainWS ((0 : ℝ)) aux1_0 aux1_2 (show (((0 : ℝ)) : ℝ) ≤ aux1_0 from by linarith only [
                (show (((0 : ℝ)) : ℝ) ≤ aux1_5 from aux1_7.2.2.2.1 (aux1_9.2.2.2.2.1 aux1_15 ((@Rules.nat_rules
                (4 * p.m * p.B)).1))), (show (aux1_0 : ℝ) = (10 * aux1_5) from aux1_21)]) aux1_4)
                (@RealTerm.eqLe aux1_2 aux1_18 aux1_22))))), (show (aux1_38 : ℝ) = (aux1_59 + aux1_63)
                from aux1_64.2.2.2.2.2.2.2.2.2.2.1 (aux1_64.1 aux1_61 aux1_67)),
                (show (aux1_50 : ℝ) = (aux1_58 + aux1_63) from aux1_68.2.2.2.2.2.2.2.2.2.2.1 (aux1_68.1 aux1_62 aux1_67)),
                (show (aux1_1 : ℝ) = (aux1_26 + aux1_34) from (@Rules.Scale.lift true aux1_0 aux1_5 false 10 1 aux1_20 rfl).1
                aux1_23)]))

set_option maxRecDepth 10000 in
lemma two_k_mul_a : 2 * p.k * p.a = ρ p / 5 := by
  have hq : 0 < (p.q : ℝ) := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              show False from by linarith only [(show ((((↑p.q : ℝ) : ℝ)) : ℝ) ≤ ((0 : ℝ))
                                  from @Asym.realNLt 0 (((↑p.q : ℝ) : ℝ)) premise1),
                                  (show ((1000000 * 1) : ℝ) ≤ aux1_0 from @RealTerm.eqGe aux1_0 (1000000 * 1)
                                  (@Rules.Scale.linear aux1_0 1 false 1000000 0 (@Rules.Scale.nat 1000000))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_0 : ℝ) ≤ (((↑p.q : ℝ) : ℝ)) from @Asym.natLe 1000000 p.q p.q_lower)]))
  have hk : 0 < (p.k : ℝ) := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := ((↑p.B : ℝ) ^ 500 : ℝ);
                              let aux1_1 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              let aux1_2 := @chainSW ((0 : ℝ)) (((↑p.q : ℝ) : ℝ)) (((↑p.B : ℝ) : ℝ))
                                  (@chainSW ((0 : ℝ)) aux1_1 (((↑p.q : ℝ) : ℝ))
                                  (show (((0 : ℝ)) : ℝ) < aux1_1 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_1 : ℝ) = (1000000 * 1) from @Rules.Scale.linear aux1_1 1 false 1000000 0
                                  (@Rules.Scale.nat 1000000))]) (@Asym.natLe 1000000 p.q ((Params.lower p).1)))
                                  (@Asym.natLe p.q p.B (((Params.lower p).2).1));
                              let aux1_3 : ℝ := ((Nat.cast (p.B ^ 500) : ℝ) : ℝ);
                              let aux1_4 : ℝ := ((↑p.B : ℝ) * (↑p.m : ℝ) : ℝ);
                              let aux1_5 : ℝ := ((↑p.B : ℝ) * ((Nat.cast 4 : ℝ) * (↑p.m : ℝ)) : ℝ);
                              let aux1_6 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * (↑p.B : ℝ) : ℝ);
                              let aux1_7 : ℝ := ((Nat.cast (4 * p.m) : ℝ) : ℝ);
                              let aux1_8 : ℝ := ((Nat.cast 4 : ℝ) * (↑p.m : ℝ) : ℝ);
                              let aux1_9 : ℝ := ((↑p.B : ℝ) * ((Nat.cast (4 * p.m) : ℝ) * 1) : ℝ);
                              let aux1_10 : ℝ := ((↑p.B : ℝ) * 1 : ℝ);
                              let aux1_11 : ℝ := ((Nat.cast (4 * p.m) : ℝ) * 1 : ℝ);
                              let aux1_12 := @Monomial.Proof.single (((↑p.B : ℝ) : ℝ));
                              let aux1_13 := @Monomial.Proof.single aux1_7;
                              let aux1_14 := @Monomial.Proof.rfl' aux1_5;
                              let aux1_15 : ℝ := ((Nat.cast (4 * p.m * p.B) : ℝ) : ℝ);
                              show False from by linarith only [(show (((0 : ℝ)) : ℝ) < aux1_0
                                  from ((@Rules.npowLit true (((↑p.B : ℝ) : ℝ)) 500 rfl).2).1 aux1_2),
                                  (show (aux1_3 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_3 (((↑p.m : ℝ) : ℝ)) ((0 : ℝ))
                                  (@Asym.natLe (p.B ^ 500) p.m ((((Params.lower p).2).2).1))
                                  (@RealTerm.notLt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ)) (@revLt
                                  (@RealTerm.lt ((0 : ℝ)) (((↑p.m : ℝ) : ℝ))) ((0 : ℝ)) aux1_4 ((@Rules.mul_rules true
                                  (((↑p.B : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ))).1 aux1_2)
                                  (show (aux1_4 : ℝ) ≤ ((0 : ℝ)) from by linarith only [
                                  (show (aux1_5 : ℝ) ≤ ((0 : ℝ)) from @chainWW aux1_5 aux1_6 ((0 : ℝ))
                                  (@RealTerm.eqGe aux1_6 aux1_5 (@Monomial.Proof.dist
                                  (((↑p.B : ℝ) : ℝ)) aux1_7 aux1_8 aux1_6 aux1_5
                                  (@Monomial.Proof.join (((↑p.B : ℝ) * (Nat.cast (4 * p.m) : ℝ) : ℝ)) aux1_6 aux1_9
                                  (@Monomial.Proof.merge (((↑p.B : ℝ) : ℝ)) aux1_7 aux1_10 aux1_11 aux1_9 aux1_12 aux1_13
                                  (@Monomial.Proof.takeL (((↑p.B : ℝ) : ℝ)) 1 aux1_11 aux1_11 (@Monomial.Proof.left aux1_11)))
                                  (@Monomial.Proof.merge aux1_7 (((↑p.B : ℝ) : ℝ)) aux1_11 aux1_10 aux1_9 aux1_13 aux1_12
                                  (@Monomial.Proof.takeR (((↑p.B : ℝ) : ℝ)) aux1_11 1 aux1_11
                                  (@Monomial.Proof.right aux1_11)))) aux1_14 (@Rules.nat_mul 4 p.m)))
                                  (@chainWW aux1_6 aux1_15 ((0 : ℝ)) (@RealTerm.eqGe aux1_15 aux1_6
                                  (@Rules.nat_mul (4 * p.m) p.B)) (@Asym.realNLt 0 aux1_15 premise1))),
                                  (show (aux1_5 : ℝ) = (4 * aux1_4) from @Monomial.Proof.dist (((↑p.B : ℝ) : ℝ)) aux1_8 (4 *
                                  (((↑p.m : ℝ) : ℝ))) aux1_5 (4 * aux1_4) aux1_14
                                  (@Monomial.Proof.scale (((↑p.B : ℝ) : ℝ)) 4 (((↑p.m : ℝ) : ℝ)) aux1_4
                                  (@Monomial.Proof.rfl' aux1_4)) (@Rules.Scale.linear aux1_8 (((↑p.m : ℝ) : ℝ)) false 4 0
                                  (@Rules.Scale.left (((Nat.cast 4 : ℝ) : ℝ)) (((↑p.m : ℝ) : ℝ)) false 4 1
                                  (@Rules.Scale.nat 4))))])))), (show (aux1_3 : ℝ) = aux1_0 from @Rules.nat_pow p.B 500)]))
  unfold Params.a ρ
  field_simp
  ring

lemma cum_slack {i : ℕ} (hi : i ≤ 2 * p.k) :
    0 ≤ i * δ p ∧ i * δ p ≤ ρ p / 100 := by
  have hi' : (i : ℝ) ≤ 2 * p.k := by exact_mod_cast hi
  unfold δ
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg (by linarith only [rates p]) (by norm_num))
  · have h := mul_le_mul_of_nonneg_right hi' (rates p).2.2.1.le
    rw [two_k_mul_a] at h
    linarith only [h, (rates p).1]

lemma M_large : 1000 ≤ p.M := by exact (Classical.byContradiction (fun premise1 => let aux1_0 := @Rules.Scale.nat 1000;
                              let aux1_1 : ℝ := (1000 * (↑p.q : ℝ) : ℝ);
                              let aux1_2 : ℝ := ((Nat.cast 1000000 : ℝ) : ℝ);
                              show False from by linarith only [(show (p.M : ℝ) < (1000 * 1) from @chainSW p.M 1000 (1000 * 1)
                                  (@Asym.realNLe 1000 p.M premise1) (@RealTerm.eqLe 1000 (1000 * 1)
                                  (@Rules.Scale.linear 1000 1 false 1000 0 aux1_0))),
                                  (show ((1000000000 * 1) : ℝ) ≤ aux1_1 from by linarith only [
                                  (show ((1000000 * 1) : ℝ) ≤ (((↑p.q : ℝ) : ℝ))
                                  from @chainWW (1000000 * 1) aux1_2 (((↑p.q : ℝ) : ℝ)) (@RealTerm.eqGe aux1_2 (1000000 * 1)
                                  (@Rules.Scale.linear aux1_2 1 false 1000000 0 (@Rules.Scale.nat 1000000)))
                                  (@Asym.natLe 1000000 p.q p.q_lower)), (show (aux1_1 : ℝ) = (1000 * (((↑p.q : ℝ) : ℝ)))
                                  from @Rules.Scale.linear aux1_1 (((↑p.q : ℝ) : ℝ)) false 1000 0
                                  (@Rules.Scale.left 1000 (((↑p.q : ℝ) : ℝ)) false 1000 1 aux1_0))]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (aux1_1 : ℝ) ≤ p.M from p.M_lower)]))

/- Sector geometry for a packet (fields of `Pitch` relevant to the angular estimates). -/
structure Frame where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw

namespace Frame

variable {p} (c : Frame p)

/- Slope gap between sectors for the bit and for the anchor. -/
def gap : ℝ := c.Iy.lo - c.Ix.hi

lemma gap_pos : 0 < c.gap :=
  (one_div_pos.mpr (by linarith only [M_large p])).trans_le c.triple.mg

/- The other coordinate vector defining the clock `s / ℓ`. -/
def normal : Plane :=
  c.gap⁻¹ • (EuclideanSpace.single 1 1 - c.Ix.hi • axis)

/- Normal representing the lag functional. -/
def normalLag (t : ℝ) : Plane := axis - t • c.normal

/- Coordinate adapted to the slope gap. -/
def ell (P : Plane) : ℝ := ⟪c.normal, P⟫

/- Linear functional comparing angular time to `t`. -/
def lag (t : ℝ) (P : Plane) : ℝ := P 0 - t * c.ell P

lemma normal_1 : c.normal 1 = c.gap⁻¹ := by
  simp [normal]

lemma normal_ne : c.normal ≠ 0 := by
  intro h
  have he := c.normal_1
  rw [h] at he
  exact (inv_pos.mpr c.gap_pos).ne he

lemma normalLag_ne (t : ℝ) : c.normalLag t ≠ 0 := by
  intro h
  have hf := congrArg (fun P : Plane ↦ P 1) h
  simp [normalLag, c.normal_1, c.gap_pos.ne'] at hf
  subst t
  have hf := congrArg (fun P : Plane ↦ P 0) h
  simp [normalLag] at hf

lemma ell_eq (P : Plane) : c.ell P = (P 1 - c.Ix.hi * P 0) / c.gap := by
  simp [ell, normal, real_inner_smul_left, inner_sub_left,
    EuclideanSpace.inner_single_left]
  ring

lemma lag_inner (t : ℝ) (P : Plane) : ⟪c.normalLag t, P⟫ = c.lag t P := by
  rw [normalLag, inner_sub_left, real_inner_smul_left, axis_inner]
  rfl

lemma ell_add (P Q : Plane) : c.ell (P + Q) = c.ell P + c.ell Q :=
  inner_add_right ..

lemma lag_add (t : ℝ) (P Q : Plane) : c.lag t (P + Q) = c.lag t P + c.lag t Q := by
  simp only [← lag_inner, inner_add_right]

lemma lag_sep (t t' : ℝ) (P : Plane) :
    c.lag t P = c.lag t' P + (t' - t) * c.ell P := by
  unfold lag
  ring

lemma abs_ell_le (P : Plane) : |c.ell P| ≤ p.M ^ 3 * ‖P‖ := by
  have ha : |c.Ix.hi| ≤ p.M :=
    abs_le.mpr ⟨c.triple.Mx.1.trans c.Ix.sep.le, c.triple.Mx.2⟩
  have hg : 1 / p.M ≤ c.gap := c.triple.mg
  have hx (i : Fin 2) : |P i| ≤ ‖P‖ := PiLp.norm_apply_le P i
  rw [c.ell_eq]
  exact (Classical.byContradiction (fun premise1 => @splitGuard ((0 : ℝ)) ((P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹)
      (fun premise2 => @splitGuard |‖P‖| ((0 : ℝ)) (fun premise3 => let aux3_0 : ℝ := |c.Ix.hi * P.ofLp 0|;
      let aux3_1 := @chainWW ‖P‖ |‖P‖| ((0 : ℝ)) (((@Rules.abs_rules true ‖P‖).2).1) premise3;
      let aux3_2 : ℝ := P.ofLp 1 - c.Ix.hi * P.ofLp 0;
      let aux3_3 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹;
      let aux3_4 := @chainSW ((0 : ℝ)) 1000 p.M (show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (1000 : ℝ) = (1000 * 1)
          from @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000))]) (M_large p);
      let aux3_5 : ℝ := |(P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹|;
      show False from by linarith only [(show (aux3_0 : ℝ) ≤ ((0 : ℝ)) from @RealTerm.notLt ((0 : ℝ)) aux3_0 (@revLt
          (@RealTerm.lt ((0 : ℝ)) aux3_0) ((0 : ℝ)) (|P.ofLp 0|) (((@Rules.mulAbs true c.Ix.hi (P.ofLp 0)).2).1)
          (@chainWW (|P.ofLp 0|) ‖P‖ ((0 : ℝ)) (hx 0) aux3_1))), (show ((c.Ix.hi * P.ofLp 0) : ℝ) < ((0 : ℝ))
          from by linarith only [(show ((P.ofLp 1) : ℝ) ≤ ((0 : ℝ)) from @chainWW (P.ofLp 1) (|P.ofLp 1|) ((0 : ℝ))
          (((@Rules.abs_rules true (P.ofLp 1)).2).1) (@chainWW (|P.ofLp 1|) ‖P‖ ((0 : ℝ)) (hx 1) aux3_1)),
          (show (((0 : ℝ)) : ℝ) < aux3_2 from @RealTerm.notLe aux3_2 ((0 : ℝ)) (@revLe
          (@RealTerm.le aux3_2 ((0 : ℝ))) aux3_3 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux3_2 ((0 : ℝ)))
          (@RealTerm.le ((0 : ℝ)) c.gap⁻¹) (@RealTerm.le aux3_3 ((0 : ℝ))) ((((((((@Rules.mul_rules true aux3_2
          c.gap⁻¹).2).2).2).2).2).2).1) (@RealTerm.weaken ((0 : ℝ)) c.gap⁻¹ (((@Rules.inv_rules true c.gap).2).1
          (@chainSW ((0 : ℝ)) (1 * p.M⁻¹) c.gap (@chainSW ((0 : ℝ)) p.M⁻¹ (1 * p.M⁻¹) (((@Rules.inv_rules true p.M).2).1 aux3_4)
          (@RealTerm.eqGe (1 * p.M⁻¹) p.M⁻¹ (@Rules.Scale.linear (1 * p.M⁻¹) p.M⁻¹ false 1 0
          (@Rules.Scale.left 1 p.M⁻¹ false 1 1 @Rules.Scale.one)))) hg)))) (@RealTerm.notLe aux3_3 ((0 : ℝ)) (@revEq
          (@RealTerm.le aux3_3 ((0 : ℝ))) aux3_5 (-aux3_3) ((((((@Rules.abs_rules true aux3_3).2).2).2).2).1)
          (show ((-aux3_3) : ℝ) < aux3_5 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux3_3 from premise2),
          (show (((0 : ℝ)) : ℝ) < aux3_5 from @chainWS ((0 : ℝ)) (p.M ^ 3 * ‖P‖) aux3_5 ((((((@Rules.mul_rules true
          (p.M ^ 3) ‖P‖).2).2).2).2).1 ((@Rules.npowLit true p.M 3 rfl).1 (@RealTerm.weaken ((0 : ℝ)) p.M aux3_4))
          (@chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ ((@Rules.abs_rules true (P.ofLp 0)).1) (hx 0)))
          (@Asym.realNLe (|(P.ofLp 1 - c.Ix.hi * P.ofLp 0) / c.gap|) (p.M ^ 3 * ‖P‖) premise1))]))))),
          (show (aux3_2 : ℝ) = ((P.ofLp 1) + (-(c.Ix.hi * P.ofLp 0))) from @Rules.sub_rule (P.ofLp 1) (c.Ix.hi * P.ofLp 0))]),
          (show ((-(c.Ix.hi * P.ofLp 0)) : ℝ) ≤ aux3_0 from (((@Rules.abs_rules true (c.Ix.hi * P.ofLp 0)).2).2).1)])
          (fun premise3 => @splitGuard (p.M ^ 3 * ‖P‖) (2 * (c.gap⁻¹ * P.ofLp 1))
          (fun premise4 => let aux4_0 : ℝ := @Rules.L true (1 * p.M⁻¹);
      let aux4_1 : ℝ := @Rules.L true c.gap;
      let aux4_2 := @Rules.inv_rules true p.M;
      let aux4_3 := @Rules.Scale.nat 1000;
      let aux4_4 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_3)];
      let aux4_5 := @chainSW ((0 : ℝ)) 1000 p.M aux4_4 (M_large p);
      let aux4_6 := @Rules.Scale.linear (1 * p.M⁻¹) p.M⁻¹ false 1 0 (@Rules.Scale.left 1 p.M⁻¹ false 1 1 @Rules.Scale.one);
      let aux4_7 : ℝ := @Rules.L true p.M⁻¹;
      let aux4_8 : ℝ := @Rules.L true (P.ofLp 1);
      let aux4_9 : ℝ := @Rules.L true (|P.ofLp 1|);
      let aux4_10 : ℝ := @Rules.L true (p.M ^ 3);
      let aux4_11 := (@Rules.npowLit true p.M 3 rfl).2;
      let aux4_12 : ℝ := @Rules.L true c.gap⁻¹;
      let aux4_13 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_14 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_15 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_16 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_17 : ℝ := @Rules.L true (p.M ^ 3 * ‖P‖);
      let aux4_18 := ((@Rules.mulAbs true (p.M ^ 3) ‖P‖).2).2;
      let aux4_19 : ℝ := @Rules.L true (c.gap⁻¹ * P.ofLp 1);
      let aux4_20 := (@Rules.mul_rules true (p.M ^ 3) ‖P‖).1 (aux4_11.1 aux4_5) (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq
          (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖) ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1)
          (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ ‖P‖
          from @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ ((@Rules.abs_rules true (P.ofLp 0)).1) (hx 0)),
          (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)])));
      let aux4_21 := show (((0 : ℝ)) : ℝ) < (c.gap⁻¹ * P.ofLp 1) from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (p.M ^ 3 * ‖P‖) from aux4_20), (show ((p.M ^ 3 * ‖P‖) : ℝ) ≤ (2 * (c.gap⁻¹ * P.ofLp 1))
          from premise4)];
      show False from by
          have normalize0 := (show (aux4_17 : ℝ) ≤ (aux4_19 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (p.M ^ 3 * ‖P‖) (c.gap⁻¹ * P.ofLp 1) aux4_20 premise4)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux4_0 : ℝ) ≤ aux4_1 from @liftLe true (1 * p.M⁻¹) c.gap hg
              (@chainSW ((0 : ℝ)) p.M⁻¹ (1 * p.M⁻¹) (aux4_2.2.1 aux4_5) (@RealTerm.eqGe (1 * p.M⁻¹) p.M⁻¹ aux4_6))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
              (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux4_0 : ℝ) = aux4_7
              from @Rules.compareEq true (1 * p.M⁻¹) p.M⁻¹ aux4_6), (show (aux4_9 : ℝ) = aux4_8
              from (((((@Rules.abs_rules true (P.ofLp 1)).2).2).2).2).2), (show (aux4_7 : ℝ) = (-(@Rules.L true p.M))
              from aux4_2.1), (show (aux4_10 : ℝ) = (3 * (@Rules.L true p.M)) from aux4_11.2.1),
              (show (aux4_12 : ℝ) = (-aux4_1) from (@Rules.inv_rules true c.gap).1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_13 from @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_3),
              (show (aux4_13 : ℝ) = ((3 * aux4_14) + aux4_15) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux4_14 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux4_15 : ℝ) = (3 * aux4_16) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_16) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from @liftLe true 1000 p.M (M_large p) aux4_4),
              (show (aux4_17 : ℝ) = (aux4_10 + (@Rules.L true ‖P‖)) from aux4_18.2 (aux4_18.1 (@Rules.powAbs p.M 3
              (@chainSW ((0 : ℝ)) p.M |p.M| aux4_5 (((@Rules.abs_rules true p.M).2).1))) premise3)),
              (show (aux4_19 : ℝ) = (aux4_12 + aux4_8) from (((((((((((@Rules.mul_rules true c.gap⁻¹
              (P.ofLp 1)).2).2).2).2).2).2).2).2).2).2).1 aux4_21), normalize0,
              (show (aux4_9 : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true (|P.ofLp 1|) ‖P‖ (hx 1) (((@Rules.mulAbs true c.gap⁻¹
              (P.ofLp 1)).2).1 (@chainSW ((0 : ℝ)) (c.gap⁻¹ * P.ofLp 1) (|c.gap⁻¹ * P.ofLp 1|) aux4_21 (((@Rules.abs_rules true
              (c.gap⁻¹ * P.ofLp 1)).2).1))))]) (fun premise4 => let aux4_0 : ℝ := @Rules.L true |c.Ix.hi|;
      let aux4_1 := @Rules.abs_rules true c.Ix.hi;
      let aux4_2 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_3 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_4 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux4_5 := @chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe (@Rules.L true 2) 1 aux4_4);
      let aux4_6 := @Rules.Scale.K2 true;
      let aux4_7 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_8 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_9 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux4_10 := @Rules.Scale.Kpower true 125 3 5 rfl;
      let aux4_11 := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
      let aux4_12 := @Rules.Scale.nat 1000;
      let aux4_13 := @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_12;
      let aux4_14 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_12)];
      let aux4_15 := @liftLe true 1000 p.M (M_large p) aux4_14;
      let aux4_16 : ℝ := @Rules.L true c.Ix.hi;
      let aux4_17 : ℝ := @Rules.L true p.M⁻¹;
      let aux4_18 : ℝ := @Rules.L true (1 * p.M⁻¹);
      let aux4_19 := @Rules.Scale.linear (1 * p.M⁻¹) p.M⁻¹ false 1 0 (@Rules.Scale.left 1 p.M⁻¹ false 1 1 @Rules.Scale.one);
      let aux4_20 : ℝ := @Rules.L true (P.ofLp 0);
      let aux4_21 : ℝ := @Rules.L true (|P.ofLp 0|);
      let aux4_22 := @Rules.abs_rules true (P.ofLp 0);
      let aux4_23 : ℝ := |(P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹|;
      let aux4_24 : ℝ := @Rules.L true aux4_23;
      let aux4_25 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹;
      let aux4_26 : ℝ := @Rules.L true aux4_25;
      let aux4_27 := (((@Rules.abs_rules true aux4_25).2).2).2;
      let aux4_28 := @Rules.inv_rules true p.M;
      let aux4_29 : ℝ := @Rules.L true (p.M ^ 3);
      let aux4_30 := @Rules.npowLit true p.M 3 rfl;
      let aux4_31 : ℝ := @Rules.L true c.gap⁻¹;
      let aux4_32 : ℝ := @Rules.L true c.gap;
      let aux4_33 := @chainSW ((0 : ℝ)) 1000 p.M aux4_14 (M_large p);
      let aux4_34 : ℝ := @Rules.L true (p.M ^ 3 * ‖P‖);
      let aux4_35 := ((@Rules.mulAbs true (p.M ^ 3) ‖P‖).2).2;
      let aux4_36 := aux4_35.1 (@Rules.powAbs p.M 3 (@chainSW ((0 : ℝ)) p.M |p.M| aux4_33
          (((@Rules.abs_rules true p.M).2).1))) premise3;
      let aux4_37 := @Asym.realNLe (|(P.ofLp 1 - c.Ix.hi * P.ofLp 0) / c.gap|) (p.M ^ 3 * ‖P‖) premise1;
      let aux4_38 := @Rules.mul_rules true (p.M ^ 3) ‖P‖;
      let aux4_39 := @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ aux4_22.1 (hx 0);
      let aux4_40 : ℝ := c.gap⁻¹ * (c.Ix.hi * P.ofLp 0);
      let aux4_41 : ℝ := @Rules.L true aux4_40;
      let aux4_42 := aux4_38.2.2.2.2.1 (aux4_30.1 (@RealTerm.weaken ((0 : ℝ)) p.M aux4_33)) aux4_39;
      let aux4_43 : ℝ := P.ofLp 1 - c.Ix.hi * P.ofLp 0;
      let aux4_44 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * (c.gap⁻¹ * 1);
      let aux4_45 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * 1;
      let aux4_46 := @Monomial.Proof.single c.gap⁻¹;
      let aux4_47 := @Monomial.Proof.single aux4_43;
      let aux4_48 := @Monomial.Proof.dist c.gap⁻¹ aux4_43 ((P.ofLp 1) + (-(c.Ix.hi * P.ofLp 0))) aux4_25 ((c.gap⁻¹ * P.ofLp 1) +
          (-aux4_40)) (@Monomial.Proof.join (c.gap⁻¹ * (P.ofLp 1 - c.Ix.hi * P.ofLp 0)) aux4_25 aux4_44
          (@Monomial.Proof.merge c.gap⁻¹ aux4_43 (c.gap⁻¹ * 1) aux4_45 aux4_44 aux4_46 aux4_47
          (@Monomial.Proof.takeR aux4_43 (c.gap⁻¹ * 1) 1 (c.gap⁻¹ * 1) (@Monomial.Proof.right (c.gap⁻¹ * 1))))
          (@Monomial.Proof.merge aux4_43 c.gap⁻¹ aux4_45 (c.gap⁻¹ * 1) aux4_44 aux4_47 aux4_46
          (@Monomial.Proof.takeL aux4_43 1 (c.gap⁻¹ * 1) (c.gap⁻¹ * 1) (@Monomial.Proof.left (c.gap⁻¹ * 1)))))
          (@Monomial.Proof.add c.gap⁻¹ (P.ofLp 1) (-(c.Ix.hi * P.ofLp 0)) (c.gap⁻¹ * P.ofLp 1) (-aux4_40)
          (@Monomial.Proof.rfl' (c.gap⁻¹ * P.ofLp 1)) (@Monomial.Proof.neg c.gap⁻¹ (c.Ix.hi * P.ofLp 0) aux4_40
          (@Monomial.Proof.rfl' aux4_40))) (@Rules.sub_rule (P.ofLp 1) (c.Ix.hi * P.ofLp 0));
      let aux4_49 : ℝ := @Rules.L true (c.Ix.hi * P.ofLp 0);
      let aux4_50 := (@Rules.mulAbs true c.gap⁻¹ (c.Ix.hi * P.ofLp 0)).2;
      let aux4_51 : ℝ := |c.gap⁻¹ * (c.Ix.hi * P.ofLp 0)|;
      let aux4_52 := show (((0 : ℝ)) : ℝ) < aux4_51 from by linarith only [(show ((p.M ^ 3 * ‖P‖) : ℝ) < aux4_23 from aux4_37),
          (show (aux4_25 : ℝ) = ((c.gap⁻¹ * P.ofLp 1) + (-aux4_40)) from aux4_48),
          (show ((-aux4_40) : ℝ) ≤ aux4_51 from (((@Rules.abs_rules true aux4_40).2).2).1),
          (show ((|p.M ^ 3 * ‖P‖|) : ℝ) = (p.M ^ 3 * ‖P‖) from ((((@Rules.abs_rules true (p.M ^ 3 * ‖P‖)).2).2).2).1 aux4_42),
          (show (aux4_23 : ℝ) = aux4_25 from aux4_27.1 premise2), (show (((0 : ℝ)) : ℝ) < (|p.M ^ 3 * ‖P‖|) from aux4_36),
          (show ((2 * (c.gap⁻¹ * P.ofLp 1)) : ℝ) < (p.M ^ 3 * ‖P‖) from premise4)];
      let aux4_53 := (@Rules.mulAbs true c.Ix.hi (P.ofLp 0)).2;
      show False from by
          have normalize0 := (show (aux4_26 : ℝ) ≤ (aux4_41 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false true 0 1 aux4_25 aux4_40 (@RealTerm.notLe aux4_25 ((0 : ℝ))
              (@revEq (@RealTerm.le aux4_25 ((0 : ℝ))) aux4_23 (-aux4_25) aux4_27.2.1
              (show ((-aux4_25) : ℝ) < aux4_23 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux4_25 from premise2),
              (show (((0 : ℝ)) : ℝ) < aux4_23 from @chainWS ((0 : ℝ)) (p.M ^ 3 * ‖P‖) aux4_23 aux4_42 aux4_37)])))
              (show (aux4_25 : ℝ) ≤ (2 * (-aux4_40)) from by linarith only [(show ((p.M ^ 3 * ‖P‖) : ℝ) < aux4_23 from aux4_37),
              (show (aux4_25 : ℝ) = ((c.gap⁻¹ * P.ofLp 1) + (-aux4_40)) from aux4_48),
              (show (aux4_23 : ℝ) = aux4_25 from aux4_27.1 premise2), (show ((2 * (c.gap⁻¹ * P.ofLp 1)) : ℝ) < (p.M ^ 3 * ‖P‖)
              from premise4)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux4_0 : ℝ) ≤ (@Rules.L true p.M) from @Rules.weak_le true |c.Ix.hi| p.M ha aux4_1.1
              (@RealTerm.weaken ((0 : ℝ)) (@Rules.L true p.M) (@chainSW ((0 : ℝ)) (@Rules.L true 1000) (@Rules.L true p.M)
              (@chainSW ((0 : ℝ)) aux4_2 (@Rules.L true 1000) (show (((0 : ℝ)) : ℝ) < aux4_2 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < aux4_3 from @chainSW ((0 : ℝ)) (@Rules.L true 2) aux4_3 aux4_5 (@RealTerm.eqGe aux4_3
              (@Rules.L true 2) aux4_6)), (show (((0 : ℝ)) : ℝ) ≤ aux4_7 from @RealTerm.weaken ((0 : ℝ)) aux4_7
              (show (((0 : ℝ)) : ℝ) < aux4_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux4_8 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (@Rules.L true 2) from aux4_5), (show ((594 *
              (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_8) from aux4_9)]), (show (aux4_7 : ℝ) = (3 * aux4_8) from aux4_10)])),
              (show (aux4_2 : ℝ) = ((3 * aux4_3) + aux4_7) from aux4_11)]) (@RealTerm.eqGe
              (@Rules.L true 1000) aux4_2 aux4_13)) aux4_15))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from aux4_4), (show (aux4_0 : ℝ) = aux4_16 from aux4_1.2.2.2.2.2),
              (show (aux4_18 : ℝ) = aux4_17 from @Rules.compareEq true (1 * p.M⁻¹) p.M⁻¹ aux4_19),
              (show (aux4_21 : ℝ) = aux4_20 from aux4_22.2.2.2.2.2), (show (aux4_24 : ℝ) = aux4_26 from aux4_27.2.2),
              (show (aux4_17 : ℝ) = (-(@Rules.L true p.M)) from aux4_28.1),
              (show (aux4_29 : ℝ) = (3 * (@Rules.L true p.M)) from aux4_30.2.2.1),
              (show (aux4_31 : ℝ) = (-aux4_32) from (@Rules.inv_rules true c.gap).1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_2 from aux4_13), (show (aux4_2 : ℝ) = ((3 * aux4_3) + aux4_7) from aux4_11),
              (show (aux4_3 : ℝ) = (@Rules.L true 2) from aux4_6), (show (aux4_7 : ℝ) = (3 * aux4_8) from aux4_10),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_8) from aux4_9),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from aux4_15),
              (show (aux4_18 : ℝ) ≤ aux4_32 from @liftLe true (1 * p.M⁻¹) c.gap hg
              (@chainSW ((0 : ℝ)) p.M⁻¹ (1 * p.M⁻¹) (aux4_28.2.1 aux4_33) (@RealTerm.eqGe (1 * p.M⁻¹) p.M⁻¹ aux4_19))),
              (show (aux4_34 : ℝ) = (aux4_29 + (@Rules.L true ‖P‖)) from aux4_35.2 aux4_36),
              (show (aux4_34 : ℝ) < aux4_24 from @liftLt true (p.M ^ 3 * ‖P‖) aux4_23 aux4_37 (aux4_38.1 (aux4_30.2.1 aux4_33)
              (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖)
              ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1) (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ ‖P‖ from aux4_39), (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)]))))), normalize0,
              (show (aux4_41 : ℝ) = (aux4_31 + aux4_49) from aux4_50.2.2 aux4_52),
              (show (aux4_49 : ℝ) = (aux4_16 + aux4_20) from aux4_53.2.2 (aux4_50.1 aux4_52)),
              (show (aux4_21 : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true (|P.ofLp 0|) ‖P‖ (hx 0) (aux4_53.1
              (aux4_50.1 aux4_52)))]))) (fun premise2 => @splitGuard |‖P‖| ((0 : ℝ))
              (fun premise3 => let aux3_0 : ℝ := |c.Ix.hi * P.ofLp 0|;
      let aux3_1 := @chainWW ‖P‖ |‖P‖| ((0 : ℝ)) (((@Rules.abs_rules true ‖P‖).2).1) premise3;
      let aux3_2 : ℝ := P.ofLp 1 - c.Ix.hi * P.ofLp 0;
      let aux3_3 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹;
      show False from by linarith only [(show (aux3_0 : ℝ) ≤ ((0 : ℝ)) from @RealTerm.notLt ((0 : ℝ)) aux3_0 (@revLt
          (@RealTerm.lt ((0 : ℝ)) aux3_0) ((0 : ℝ)) (|P.ofLp 0|) (((@Rules.mulAbs true c.Ix.hi (P.ofLp 0)).2).1)
          (@chainWW (|P.ofLp 0|) ‖P‖ ((0 : ℝ)) (hx 0) aux3_1))), (show (((0 : ℝ)) : ℝ) < (c.Ix.hi * P.ofLp 0)
          from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (P.ofLp 1) from by linarith only [
          (show ((|P.ofLp 1|) : ℝ) ≤ ((0 : ℝ)) from @chainWW (|P.ofLp 1|) ‖P‖ ((0 : ℝ)) (hx 1) aux3_1),
          (show ((-(P.ofLp 1)) : ℝ) ≤ (|P.ofLp 1|) from (((@Rules.abs_rules true (P.ofLp 1)).2).2).1)]),
          (show (aux3_2 : ℝ) < ((0 : ℝ)) from @RealTerm.notLe ((0 : ℝ)) aux3_2 (@revLe
          (@RealTerm.le ((0 : ℝ)) aux3_2) ((0 : ℝ)) aux3_3 (@skipGuard (@RealTerm.le ((0 : ℝ)) aux3_2)
          (@RealTerm.le ((0 : ℝ)) c.gap⁻¹) (@RealTerm.le ((0 : ℝ)) aux3_3) ((((((@Rules.mul_rules true aux3_2
          c.gap⁻¹).2).2).2).2).1) (@RealTerm.weaken ((0 : ℝ)) c.gap⁻¹ (((@Rules.inv_rules true c.gap).2).1
          (@chainSW ((0 : ℝ)) (1 * p.M⁻¹) c.gap (@chainSW ((0 : ℝ)) p.M⁻¹ (1 * p.M⁻¹) (((@Rules.inv_rules true p.M).2).1
          (@chainSW ((0 : ℝ)) 1000 p.M (show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (1000 : ℝ) = (1000 * 1)
          from @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000))]) (M_large p))) (@RealTerm.eqGe (1 * p.M⁻¹) p.M⁻¹
          (@Rules.Scale.linear (1 * p.M⁻¹) p.M⁻¹ false 1 0 (@Rules.Scale.left 1 p.M⁻¹ false 1 1 @Rules.Scale.one)))) hg))))
          premise2)), (show (aux3_2 : ℝ) = ((P.ofLp 1) + (-(c.Ix.hi * P.ofLp 0)))
          from @Rules.sub_rule (P.ofLp 1) (c.Ix.hi * P.ofLp 0))]), (show ((c.Ix.hi * P.ofLp 0) : ℝ) ≤ aux3_0
          from ((@Rules.abs_rules true (c.Ix.hi * P.ofLp 0)).2).1)]) (fun premise3 => @splitGuard (p.M ^ 3 * ‖P‖) (2 *
          (-(c.gap⁻¹ * P.ofLp 1))) (fun premise4 => let aux4_0 : ℝ := @Rules.L true (1 * p.M⁻¹);
      let aux4_1 : ℝ := @Rules.L true c.gap;
      let aux4_2 := @Rules.inv_rules true p.M;
      let aux4_3 := @Rules.Scale.nat 1000;
      let aux4_4 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_3)];
      let aux4_5 := @chainSW ((0 : ℝ)) 1000 p.M aux4_4 (M_large p);
      let aux4_6 := @Rules.Scale.linear (1 * p.M⁻¹) p.M⁻¹ false 1 0 (@Rules.Scale.left 1 p.M⁻¹ false 1 1 @Rules.Scale.one);
      let aux4_7 : ℝ := @Rules.L true p.M⁻¹;
      let aux4_8 : ℝ := @Rules.L true (P.ofLp 1);
      let aux4_9 : ℝ := @Rules.L true (|P.ofLp 1|);
      let aux4_10 : ℝ := @Rules.L true (p.M ^ 3);
      let aux4_11 := (@Rules.npowLit true p.M 3 rfl).2;
      let aux4_12 : ℝ := @Rules.L true c.gap⁻¹;
      let aux4_13 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_14 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_15 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_16 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_17 : ℝ := @Rules.L true (p.M ^ 3 * ‖P‖);
      let aux4_18 := ((@Rules.mulAbs true (p.M ^ 3) ‖P‖).2).2;
      let aux4_19 : ℝ := @Rules.L true (c.gap⁻¹ * P.ofLp 1);
      let aux4_20 := (@Rules.mul_rules true (p.M ^ 3) ‖P‖).1 (aux4_11.1 aux4_5) (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq
          (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖) ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1)
          (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ ‖P‖
          from @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ ((@Rules.abs_rules true (P.ofLp 0)).1) (hx 0)),
          (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)])));
      let aux4_21 := show ((c.gap⁻¹ * P.ofLp 1) : ℝ) < ((0 : ℝ)) from by linarith only [
          (show (((0 : ℝ)) : ℝ) < (p.M ^ 3 * ‖P‖) from aux4_20), (show ((p.M ^ 3 * ‖P‖) : ℝ) ≤ (2 * (-(c.gap⁻¹ * P.ofLp 1)))
          from premise4)];
      let aux4_22 : ℝ := |c.gap⁻¹ * P.ofLp 1|;
      show False from by
          have normalize0 := (show (aux4_17 : ℝ) ≤ (aux4_19 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false true 0 1 (p.M ^ 3 * ‖P‖) (c.gap⁻¹ * P.ofLp 1) aux4_20 premise4)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux4_0 : ℝ) ≤ aux4_1 from @liftLe true (1 * p.M⁻¹) c.gap hg
              (@chainSW ((0 : ℝ)) p.M⁻¹ (1 * p.M⁻¹) (aux4_2.2.1 aux4_5) (@RealTerm.eqGe (1 * p.M⁻¹) p.M⁻¹ aux4_6))),
              (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
              (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux4_0 : ℝ) = aux4_7
              from @Rules.compareEq true (1 * p.M⁻¹) p.M⁻¹ aux4_6), (show (aux4_9 : ℝ) = aux4_8
              from (((((@Rules.abs_rules true (P.ofLp 1)).2).2).2).2).2), (show (aux4_7 : ℝ) = (-(@Rules.L true p.M))
              from aux4_2.1), (show (aux4_10 : ℝ) = (3 * (@Rules.L true p.M)) from aux4_11.2.1),
              (show (aux4_12 : ℝ) = (-aux4_1) from (@Rules.inv_rules true c.gap).1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_13 from @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_3),
              (show (aux4_13 : ℝ) = ((3 * aux4_14) + aux4_15) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux4_14 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux4_15 : ℝ) = (3 * aux4_16) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_16) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from @liftLe true 1000 p.M (M_large p) aux4_4),
              (show (aux4_17 : ℝ) = (aux4_10 + (@Rules.L true ‖P‖)) from aux4_18.2 (aux4_18.1 (@Rules.powAbs p.M 3
              (@chainSW ((0 : ℝ)) p.M |p.M| aux4_5 (((@Rules.abs_rules true p.M).2).1))) premise3)),
              (show (aux4_19 : ℝ) = (aux4_12 + aux4_8) from (((((((((((@Rules.mul_rules true c.gap⁻¹
              (P.ofLp 1)).2).2).2).2).2).2).2).2).2).2).2 aux4_21), normalize0,
              (show (aux4_9 : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true (|P.ofLp 1|) ‖P‖ (hx 1) (((@Rules.mulAbs true c.gap⁻¹
              (P.ofLp 1)).2).1 (show (((0 : ℝ)) : ℝ) < aux4_22 from by linarith only [
              (show ((c.gap⁻¹ * P.ofLp 1) : ℝ) < ((0 : ℝ)) from aux4_21), (show ((-(c.gap⁻¹ * P.ofLp 1)) : ℝ) ≤ aux4_22
              from (((@Rules.abs_rules true (c.gap⁻¹ * P.ofLp 1)).2).2).1)])))])
              (fun premise4 => let aux4_0 : ℝ := @Rules.L true |c.Ix.hi|;
      let aux4_1 := @Rules.abs_rules true c.Ix.hi;
      let aux4_2 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_3 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_4 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux4_5 := @chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule (@RealTerm.eqGe (@Rules.L true 2) 1 aux4_4);
      let aux4_6 := @Rules.Scale.K2 true;
      let aux4_7 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_8 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_9 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
      let aux4_10 := @Rules.Scale.Kpower true 125 3 5 rfl;
      let aux4_11 := @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl;
      let aux4_12 := @Rules.Scale.nat 1000;
      let aux4_13 := @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_12;
      let aux4_14 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_12)];
      let aux4_15 := @liftLe true 1000 p.M (M_large p) aux4_14;
      let aux4_16 : ℝ := @Rules.L true c.Ix.hi;
      let aux4_17 : ℝ := @Rules.L true p.M⁻¹;
      let aux4_18 : ℝ := @Rules.L true (1 * p.M⁻¹);
      let aux4_19 := @Rules.Scale.linear (1 * p.M⁻¹) p.M⁻¹ false 1 0 (@Rules.Scale.left 1 p.M⁻¹ false 1 1 @Rules.Scale.one);
      let aux4_20 : ℝ := @Rules.L true (P.ofLp 0);
      let aux4_21 : ℝ := @Rules.L true (|P.ofLp 0|);
      let aux4_22 := @Rules.abs_rules true (P.ofLp 0);
      let aux4_23 : ℝ := |(P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹|;
      let aux4_24 : ℝ := @Rules.L true aux4_23;
      let aux4_25 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * c.gap⁻¹;
      let aux4_26 : ℝ := @Rules.L true aux4_25;
      let aux4_27 := ((((@Rules.abs_rules true aux4_25).2).2).2).2;
      let aux4_28 := @Rules.inv_rules true p.M;
      let aux4_29 : ℝ := @Rules.L true (p.M ^ 3);
      let aux4_30 := @Rules.npowLit true p.M 3 rfl;
      let aux4_31 : ℝ := @Rules.L true c.gap⁻¹;
      let aux4_32 : ℝ := @Rules.L true c.gap;
      let aux4_33 := @chainSW ((0 : ℝ)) 1000 p.M aux4_14 (M_large p);
      let aux4_34 : ℝ := @Rules.L true (p.M ^ 3 * ‖P‖);
      let aux4_35 := ((@Rules.mulAbs true (p.M ^ 3) ‖P‖).2).2;
      let aux4_36 := aux4_35.1 (@Rules.powAbs p.M 3 (@chainSW ((0 : ℝ)) p.M |p.M| aux4_33
          (((@Rules.abs_rules true p.M).2).1))) premise3;
      let aux4_37 := @Asym.realNLe (|(P.ofLp 1 - c.Ix.hi * P.ofLp 0) / c.gap|) (p.M ^ 3 * ‖P‖) premise1;
      let aux4_38 := @Rules.mul_rules true (p.M ^ 3) ‖P‖;
      let aux4_39 := @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ aux4_22.1 (hx 0);
      let aux4_40 : ℝ := c.gap⁻¹ * (c.Ix.hi * P.ofLp 0);
      let aux4_41 : ℝ := @Rules.L true aux4_40;
      let aux4_42 : ℝ := P.ofLp 1 - c.Ix.hi * P.ofLp 0;
      let aux4_43 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * (c.gap⁻¹ * 1);
      let aux4_44 : ℝ := (P.ofLp 1 - c.Ix.hi * P.ofLp 0) * 1;
      let aux4_45 := @Monomial.Proof.single c.gap⁻¹;
      let aux4_46 := @Monomial.Proof.single aux4_42;
      let aux4_47 := @Monomial.Proof.dist c.gap⁻¹ aux4_42 ((P.ofLp 1) + (-(c.Ix.hi * P.ofLp 0))) aux4_25 ((c.gap⁻¹ * P.ofLp 1) +
          (-aux4_40)) (@Monomial.Proof.join (c.gap⁻¹ * (P.ofLp 1 - c.Ix.hi * P.ofLp 0)) aux4_25 aux4_43
          (@Monomial.Proof.merge c.gap⁻¹ aux4_42 (c.gap⁻¹ * 1) aux4_44 aux4_43 aux4_45 aux4_46
          (@Monomial.Proof.takeR aux4_42 (c.gap⁻¹ * 1) 1 (c.gap⁻¹ * 1) (@Monomial.Proof.right (c.gap⁻¹ * 1))))
          (@Monomial.Proof.merge aux4_42 c.gap⁻¹ aux4_44 (c.gap⁻¹ * 1) aux4_43 aux4_46 aux4_45
          (@Monomial.Proof.takeL aux4_42 1 (c.gap⁻¹ * 1) (c.gap⁻¹ * 1) (@Monomial.Proof.left (c.gap⁻¹ * 1)))))
          (@Monomial.Proof.add c.gap⁻¹ (P.ofLp 1) (-(c.Ix.hi * P.ofLp 0)) (c.gap⁻¹ * P.ofLp 1) (-aux4_40)
          (@Monomial.Proof.rfl' (c.gap⁻¹ * P.ofLp 1)) (@Monomial.Proof.neg c.gap⁻¹ (c.Ix.hi * P.ofLp 0) aux4_40
          (@Monomial.Proof.rfl' aux4_40))) (@Rules.sub_rule (P.ofLp 1) (c.Ix.hi * P.ofLp 0));
      let aux4_48 := aux4_27.1 (@RealTerm.weaken aux4_25 ((0 : ℝ)) premise2);
      let aux4_49 : ℝ := @Rules.L true (c.Ix.hi * P.ofLp 0);
      let aux4_50 := (@Rules.mulAbs true c.gap⁻¹ (c.Ix.hi * P.ofLp 0)).2;
      let aux4_51 : ℝ := |c.gap⁻¹ * (c.Ix.hi * P.ofLp 0)|;
      let aux4_52 := show (((0 : ℝ)) : ℝ) < aux4_51 from by linarith only [(show ((p.M ^ 3 * ‖P‖) : ℝ) < aux4_23 from aux4_37),
          (show (aux4_25 : ℝ) = ((c.gap⁻¹ * P.ofLp 1) + (-aux4_40)) from aux4_47),
          (show (aux4_40 : ℝ) ≤ aux4_51 from ((@Rules.abs_rules true aux4_40).2).1),
          (show ((|p.M ^ 3 * ‖P‖|) : ℝ) = (p.M ^ 3 * ‖P‖) from ((((@Rules.abs_rules true (p.M ^ 3 * ‖P‖)).2).2).2).1
          (aux4_38.2.2.2.2.1 (aux4_30.1 (@RealTerm.weaken ((0 : ℝ)) p.M aux4_33)) aux4_39)),
          (show (aux4_23 : ℝ) = (-aux4_25) from aux4_48), (show (((0 : ℝ)) : ℝ) < (|p.M ^ 3 * ‖P‖|) from aux4_36),
          (show ((2 * (-(c.gap⁻¹ * P.ofLp 1))) : ℝ) < (p.M ^ 3 * ‖P‖) from premise4)];
      let aux4_53 := (@Rules.mulAbs true c.Ix.hi (P.ofLp 0)).2;
      show False from by
          have normalize0 := (show (aux4_26 : ℝ) ≤ (aux4_41 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true true false 0 1 aux4_25 aux4_40
              (show (((0 : ℝ)) : ℝ) < (-aux4_25) from by linarith only [(show (aux4_25 : ℝ) < ((0 : ℝ)) from premise2)])
              (show ((-aux4_25) : ℝ) ≤ (2 * aux4_40) from by linarith only [(show ((p.M ^ 3 * ‖P‖) : ℝ) < aux4_23 from aux4_37),
              (show (aux4_25 : ℝ) = ((c.gap⁻¹ * P.ofLp 1) + (-aux4_40)) from aux4_47),
              (show (aux4_23 : ℝ) = (-aux4_25) from aux4_48), (show ((2 * (-(c.gap⁻¹ * P.ofLp 1))) : ℝ) < (p.M ^ 3 * ‖P‖)
              from premise4)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show (aux4_0 : ℝ) ≤ (@Rules.L true p.M) from @Rules.weak_le true |c.Ix.hi| p.M ha aux4_1.1
              (@RealTerm.weaken ((0 : ℝ)) (@Rules.L true p.M) (@chainSW ((0 : ℝ)) (@Rules.L true 1000) (@Rules.L true p.M)
              (@chainSW ((0 : ℝ)) aux4_2 (@Rules.L true 1000) (show (((0 : ℝ)) : ℝ) < aux4_2 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < aux4_3 from @chainSW ((0 : ℝ)) (@Rules.L true 2) aux4_3 aux4_5 (@RealTerm.eqGe aux4_3
              (@Rules.L true 2) aux4_6)), (show (((0 : ℝ)) : ℝ) ≤ aux4_7 from @RealTerm.weaken ((0 : ℝ)) aux4_7
              (show (((0 : ℝ)) : ℝ) < aux4_7 from by linarith only [(show (((0 : ℝ)) : ℝ) < aux4_8 from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (@Rules.L true 2) from aux4_5), (show ((594 *
              (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_8) from aux4_9)]), (show (aux4_7 : ℝ) = (3 * aux4_8) from aux4_10)])),
              (show (aux4_2 : ℝ) = ((3 * aux4_3) + aux4_7) from aux4_11)]) (@RealTerm.eqGe
              (@Rules.L true 1000) aux4_2 aux4_13)) aux4_15))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from aux4_4), (show (aux4_0 : ℝ) = aux4_16 from aux4_1.2.2.2.2.2),
              (show (aux4_18 : ℝ) = aux4_17 from @Rules.compareEq true (1 * p.M⁻¹) p.M⁻¹ aux4_19),
              (show (aux4_21 : ℝ) = aux4_20 from aux4_22.2.2.2.2.2), (show (aux4_24 : ℝ) = aux4_26 from aux4_27.2),
              (show (aux4_17 : ℝ) = (-(@Rules.L true p.M)) from aux4_28.1),
              (show (aux4_29 : ℝ) = (3 * (@Rules.L true p.M)) from aux4_30.2.2.1),
              (show (aux4_31 : ℝ) = (-aux4_32) from (@Rules.inv_rules true c.gap).1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_2 from aux4_13), (show (aux4_2 : ℝ) = ((3 * aux4_3) + aux4_7) from aux4_11),
              (show (aux4_3 : ℝ) = (@Rules.L true 2) from aux4_6), (show (aux4_7 : ℝ) = (3 * aux4_8) from aux4_10),
              (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_8) from aux4_9),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from aux4_15),
              (show (aux4_18 : ℝ) ≤ aux4_32 from @liftLe true (1 * p.M⁻¹) c.gap hg
              (@chainSW ((0 : ℝ)) p.M⁻¹ (1 * p.M⁻¹) (aux4_28.2.1 aux4_33) (@RealTerm.eqGe (1 * p.M⁻¹) p.M⁻¹ aux4_19))),
              (show (aux4_34 : ℝ) = (aux4_29 + (@Rules.L true ‖P‖)) from aux4_35.2 aux4_36),
              (show (aux4_34 : ℝ) < aux4_24 from @liftLt true (p.M ^ 3 * ‖P‖) aux4_23 aux4_37 (aux4_38.1 (aux4_30.2.1 aux4_33)
              (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖)
              ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1) (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ ‖P‖ from aux4_39), (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)]))))), normalize0,
              (show (aux4_41 : ℝ) = (aux4_31 + aux4_49) from aux4_50.2.2 aux4_52),
              (show (aux4_49 : ℝ) = (aux4_16 + aux4_20) from aux4_53.2.2 (aux4_50.1 aux4_52)),
              (show (aux4_21 : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true (|P.ofLp 0|) ‖P‖ (hx 0) (aux4_53.1
              (aux4_50.1 aux4_52)))])))))

lemma abs_lag_le {t : ℝ} (ht : |t| ≤ 2) (P : Plane) :
    |c.lag t P| ≤ p.M ^ 4 * ‖P‖ := by
  have hx : |P 0| ≤ ‖P‖ := PiLp.norm_apply_le P 0
  exact (Classical.byContradiction (fun premise1 => @splitGuard ((0 : ℝ)) (P.ofLp 0 - t * c.ell P)
      (fun premise2 => @splitGuard |‖P‖| ((0 : ℝ)) (fun premise3
      => let aux3_0 := @chainWW ‖P‖ |‖P‖| ((0 : ℝ)) (((@Rules.abs_rules true ‖P‖).2).1) premise3;
      let aux3_1 := @Rules.abs_rules true (P.ofLp 0);
      let aux3_2 : ℝ := P.ofLp 0 - t * c.ell P;
      let aux3_3 : ℝ := |P.ofLp 0 - t * c.ell P|;
      show False from by linarith only [(show ((|t * c.ell P|) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.notLt ((0 : ℝ)) (|t * c.ell P|)
          (@revLt (@RealTerm.lt ((0 : ℝ)) (|t * c.ell P|)) ((0 : ℝ)) (|c.ell P|) (((@Rules.mulAbs true t (c.ell P)).2).1)
          (@chainWW (|c.ell P|) (p.M ^ 3 * ‖P‖) ((0 : ℝ)) (abs_ell_le c P) (((((((@Rules.mul_rules true
          (p.M ^ 3) ‖P‖).2).2).2).2).2).1 ((@Rules.npowLit true p.M 3 rfl).1 (@RealTerm.weaken ((0 : ℝ)) p.M
          (@chainSW ((0 : ℝ)) 1000 p.M (show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (1000 : ℝ) = (1000 * 1)
          from @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000))]) (M_large p)))) aux3_0)))),
          (show ((t * c.ell P) : ℝ) < ((0 : ℝ)) from by linarith only [(show ((P.ofLp 0) : ℝ) ≤ ((0 : ℝ))
          from @chainWW (P.ofLp 0) (|P.ofLp 0|) ((0 : ℝ)) aux3_1.2.1 (@chainWW (|P.ofLp 0|) ‖P‖ ((0 : ℝ)) hx aux3_0)),
          (show (((0 : ℝ)) : ℝ) < aux3_2 from @RealTerm.notLe aux3_2 ((0 : ℝ)) (@revEq
          (@RealTerm.le aux3_2 ((0 : ℝ))) aux3_3 (-aux3_2) ((((((@Rules.abs_rules true aux3_2).2).2).2).2).1)
          (show ((-aux3_2) : ℝ) < aux3_3 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux3_2 from premise2),
          (show (((0 : ℝ)) : ℝ) < aux3_3 from @chainWS ((0 : ℝ)) (p.M ^ 4 * ‖P‖) aux3_3 ((((((@Rules.mul_rules true
          (p.M ^ 4) ‖P‖).2).2).2).2).1 ((@Rules.powEvenRules p.M 4 (@Rules.powEven 2)).1)
          (@chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ aux3_1.1 hx)) (@Asym.realNLe aux3_3 (p.M ^ 4 * ‖P‖) premise1))]))),
          (show (aux3_2 : ℝ) = ((P.ofLp 0) + (-(t * c.ell P))) from @Rules.sub_rule (P.ofLp 0) (t * c.ell P))]),
          (show ((-(t * c.ell P)) : ℝ) ≤ (|t * c.ell P|) from (((@Rules.abs_rules true (t * c.ell P)).2).2).1)])
          (fun premise3 => @splitGuard (p.M ^ 4 * ‖P‖) (2 * (P.ofLp 0)) (fun premise4 => let aux4_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_1 : ℝ := @Rules.L true (P.ofLp 0);
      let aux4_2 : ℝ := @Rules.L true (|P.ofLp 0|);
      let aux4_3 := @Rules.abs_rules true (P.ofLp 0);
      let aux4_4 : ℝ := @Rules.L true (p.M ^ 4);
      let aux4_5 := (@Rules.npowLit true p.M 4 rfl).2;
      let aux4_6 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_7 := @Rules.Scale.nat 1000;
      let aux4_8 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_9 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_10 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_7)];
      let aux4_11 : ℝ := @Rules.L true (p.M ^ 4 * ‖P‖);
      let aux4_12 := ((@Rules.mulAbs true (p.M ^ 4) ‖P‖).2).2;
      let aux4_13 := @chainSW ((0 : ℝ)) 1000 p.M aux4_10 (M_large p);
      let aux4_14 := (@Rules.mul_rules true (p.M ^ 4) ‖P‖).1 (aux4_5.1 aux4_13) (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq
          (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖) ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1)
          (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ ‖P‖
          from @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ aux4_3.1 hx), (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)])));
      show False from by
          have normalize0 := (show (aux4_11 : ℝ) ≤ (aux4_1 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 (p.M ^ 4 * ‖P‖) (P.ofLp 0) aux4_14 premise4)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_0) from
              (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
              (show (aux4_2 : ℝ) = aux4_1 from aux4_3.2.2.2.2.2), (show (aux4_4 : ℝ) = (4 * (@Rules.L true p.M)) from aux4_5.2.1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_6 from @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_7),
              (show (aux4_6 : ℝ) = ((3 * aux4_8) + aux4_9) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux4_8 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux4_9 : ℝ) = (3 * aux4_0) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from @liftLe true 1000 p.M (M_large p) aux4_10),
              (show (aux4_11 : ℝ) = (aux4_4 + (@Rules.L true ‖P‖)) from aux4_12.2 (aux4_12.1 (@Rules.powAbs p.M 4
              (@chainSW ((0 : ℝ)) p.M |p.M| aux4_13 (((@Rules.abs_rules true p.M).2).1))) premise3)), normalize0,
              (show (aux4_2 : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true (|P.ofLp 0|) ‖P‖ hx
              (@chainSW ((0 : ℝ)) (P.ofLp 0) (|P.ofLp 0|) (show (((0 : ℝ)) : ℝ) < (P.ofLp 0) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (p.M ^ 4 * ‖P‖) from aux4_14), (show ((p.M ^ 4 * ‖P‖) : ℝ) ≤ (2 * (P.ofLp 0))
              from premise4)]) aux4_3.2.1))]) (fun premise4 => let aux4_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_1 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux4_2 := @Rules.abs_rules true t;
      let aux4_3 : ℝ := @Rules.L true (c.ell P);
      let aux4_4 : ℝ := @Rules.L true (|c.ell P|);
      let aux4_5 : ℝ := |P.ofLp 0 - t * c.ell P|;
      let aux4_6 : ℝ := @Rules.L true aux4_5;
      let aux4_7 : ℝ := P.ofLp 0 - t * c.ell P;
      let aux4_8 : ℝ := @Rules.L true aux4_7;
      let aux4_9 := (((@Rules.abs_rules true aux4_7).2).2).2;
      let aux4_10 : ℝ := @Rules.L true (p.M ^ 3);
      let aux4_11 : ℝ := @Rules.L true (p.M ^ 4);
      let aux4_12 := (@Rules.npowLit true p.M 4 rfl).2;
      let aux4_13 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_14 := @Rules.Scale.nat 1000;
      let aux4_15 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_16 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_17 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_14)];
      let aux4_18 : ℝ := @Rules.L true (p.M ^ 3 * ‖P‖);
      let aux4_19 := ((@Rules.mulAbs true (p.M ^ 3) ‖P‖).2).2;
      let aux4_20 := @chainSW ((0 : ℝ)) 1000 p.M aux4_17 (M_large p);
      let aux4_21 := @chainSW ((0 : ℝ)) p.M |p.M| aux4_20 (((@Rules.abs_rules true p.M).2).1);
      let aux4_22 : ℝ := @Rules.L true (p.M ^ 4 * ‖P‖);
      let aux4_23 := ((@Rules.mulAbs true (p.M ^ 4) ‖P‖).2).2;
      let aux4_24 := aux4_23.1 (@Rules.powAbs p.M 4 aux4_21) premise3;
      let aux4_25 := @Asym.realNLe aux4_5 (p.M ^ 4 * ‖P‖) premise1;
      let aux4_26 := @Rules.mul_rules true (p.M ^ 4) ‖P‖;
      let aux4_27 := @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ ((@Rules.abs_rules true (P.ofLp 0)).1) hx;
      let aux4_28 : ℝ := @Rules.L true (t * c.ell P);
      let aux4_29 := aux4_26.2.2.2.2.1 ((@Rules.powEvenRules p.M 4 (@Rules.powEven 2)).1) aux4_27;
      let aux4_30 := @Rules.sub_rule (P.ofLp 0) (t * c.ell P);
      let aux4_31 := (@Rules.mulAbs true t (c.ell P)).2;
      let aux4_32 := show (((0 : ℝ)) : ℝ) < (|t * c.ell P|) from by linarith only [
          (show ((p.M ^ 4 * ‖P‖) : ℝ) < aux4_5 from aux4_25), (show (aux4_7 : ℝ) = ((P.ofLp 0) + (-(t * c.ell P))) from aux4_30),
          (show ((-(t * c.ell P)) : ℝ) ≤ (|t * c.ell P|) from (((@Rules.abs_rules true (t * c.ell P)).2).2).1),
          (show ((|p.M ^ 4 * ‖P‖|) : ℝ) = (p.M ^ 4 * ‖P‖) from ((((@Rules.abs_rules true (p.M ^ 4 * ‖P‖)).2).2).2).1 aux4_29),
          (show (aux4_5 : ℝ) = aux4_7 from aux4_9.1 premise2), (show (((0 : ℝ)) : ℝ) < (|p.M ^ 4 * ‖P‖|) from aux4_24),
          (show ((2 * (P.ofLp 0)) : ℝ) < (p.M ^ 4 * ‖P‖) from premise4)];
      show False from by
          have normalize0 := (show (aux4_8 : ℝ) ≤ (aux4_28 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false true 0 1 aux4_7 (t * c.ell P)
              (@RealTerm.notLe aux4_7 ((0 : ℝ)) (@revEq (@RealTerm.le aux4_7 ((0 : ℝ))) aux4_5 (-aux4_7) aux4_9.2.1
              (show ((-aux4_7) : ℝ) < aux4_5 from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ aux4_7 from premise2),
              (show (((0 : ℝ)) : ℝ) < aux4_5 from @chainWS ((0 : ℝ)) (p.M ^ 4 * ‖P‖) aux4_5 aux4_29 aux4_25)])))
              (show (aux4_7 : ℝ) ≤ (2 * (-(t * c.ell P))) from by linarith only [(show ((p.M ^ 4 * ‖P‖) : ℝ) < aux4_5
              from aux4_25), (show (aux4_7 : ℝ) = ((P.ofLp 0) + (-(t * c.ell P))) from aux4_30),
              (show (aux4_5 : ℝ) = aux4_7 from aux4_9.1 premise2), (show ((2 * (P.ofLp 0)) : ℝ) < (p.M ^ 4 * ‖P‖) from premise4)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_0) from
              (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from aux4_1), (show ((@Rules.L true |t|) : ℝ) =
              (@Rules.L true t) from aux4_2.2.2.2.2.2), (show (aux4_4 : ℝ) = aux4_3
              from (((((@Rules.abs_rules true (c.ell P)).2).2).2).2).2), (show (aux4_6 : ℝ) = aux4_8 from aux4_9.2.2),
              (show (aux4_10 : ℝ) = (3 * (@Rules.L true p.M)) from (((@Rules.npowLit true p.M 3 rfl).2).2).1),
              (show (aux4_11 : ℝ) = (4 * (@Rules.L true p.M)) from aux4_12.2.1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_13 from @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_14),
              (show (aux4_13 : ℝ) = ((3 * aux4_15) + aux4_16) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux4_15 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux4_16 : ℝ) = (3 * aux4_0) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from @liftLe true 1000 p.M (M_large p) aux4_17),
              (show ((@Rules.L true |t|) : ℝ) ≤ (@Rules.L true 2) from @Rules.weak_le true |t| 2 ht aux4_2.1
              (@RealTerm.weaken ((0 : ℝ)) (@Rules.L true 2) (@chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule
              (@RealTerm.eqGe (@Rules.L true 2) 1 aux4_1)))), (show (aux4_18 : ℝ) = (aux4_10 +
              (@Rules.L true ‖P‖)) from aux4_19.2 (aux4_19.1 (@Rules.powAbs p.M 3 aux4_21) premise3)),
              (show (aux4_22 : ℝ) = (aux4_11 + (@Rules.L true ‖P‖)) from aux4_23.2 aux4_24),
              (show (aux4_22 : ℝ) < aux4_6 from @liftLt true (p.M ^ 4 * ‖P‖) aux4_5 aux4_25 (aux4_26.1 (aux4_12.1 aux4_20)
              (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖)
              ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1) (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ ‖P‖ from aux4_27), (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)]))))), normalize0,
              (show (aux4_4 : ℝ) ≤ aux4_18 from @liftLe true (|c.ell P|) (p.M ^ 3 * ‖P‖) (abs_ell_le c P) (aux4_31.1 aux4_32)),
              (show (aux4_28 : ℝ) = ((@Rules.L true t) + aux4_3) from aux4_31.2.2 aux4_32)]))) (fun premise2 => @splitGuard |‖P‖|
              ((0 : ℝ)) (fun premise3 => let aux3_0 := @chainWW ‖P‖ |‖P‖| ((0 : ℝ)) (((@Rules.abs_rules true ‖P‖).2).1) premise3;
      let aux3_1 : ℝ := P.ofLp 0 - t * c.ell P;
      show False from by linarith only [(show ((|t * c.ell P|) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.notLt ((0 : ℝ)) (|t * c.ell P|)
          (@revLt (@RealTerm.lt ((0 : ℝ)) (|t * c.ell P|)) ((0 : ℝ)) (|c.ell P|) (((@Rules.mulAbs true t (c.ell P)).2).1)
          (@chainWW (|c.ell P|) (p.M ^ 3 * ‖P‖) ((0 : ℝ)) (abs_ell_le c P) (((((((@Rules.mul_rules true
          (p.M ^ 3) ‖P‖).2).2).2).2).2).1 ((@Rules.npowLit true p.M 3 rfl).1 (@RealTerm.weaken ((0 : ℝ)) p.M
          (@chainSW ((0 : ℝ)) 1000 p.M (show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [
          (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (1000 : ℝ) = (1000 * 1)
          from @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000))]) (M_large p)))) aux3_0)))),
          (show (((0 : ℝ)) : ℝ) < (t * c.ell P) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ (P.ofLp 0) from by linarith only [
          (show ((|P.ofLp 0|) : ℝ) ≤ ((0 : ℝ)) from @chainWW (|P.ofLp 0|) ‖P‖ ((0 : ℝ)) hx aux3_0),
          (show ((-(P.ofLp 0)) : ℝ) ≤ (|P.ofLp 0|) from (((@Rules.abs_rules true (P.ofLp 0)).2).2).1)]),
          (show (aux3_1 : ℝ) < ((0 : ℝ)) from premise2), (show (aux3_1 : ℝ) = ((P.ofLp 0) + (-(t * c.ell P)))
          from @Rules.sub_rule (P.ofLp 0) (t * c.ell P))]), (show ((t * c.ell P) : ℝ) ≤ (|t * c.ell P|)
          from ((@Rules.abs_rules true (t * c.ell P)).2).1)]) (fun premise3 => @splitGuard (p.M ^ 4 * ‖P‖) (2 * (-(P.ofLp 0)))
          (fun premise4 => let aux4_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_1 : ℝ := @Rules.L true (P.ofLp 0);
      let aux4_2 : ℝ := @Rules.L true (|P.ofLp 0|);
      let aux4_3 := @Rules.abs_rules true (P.ofLp 0);
      let aux4_4 : ℝ := @Rules.L true (p.M ^ 4);
      let aux4_5 := (@Rules.npowLit true p.M 4 rfl).2;
      let aux4_6 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_7 := @Rules.Scale.nat 1000;
      let aux4_8 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_9 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_10 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_7)];
      let aux4_11 : ℝ := @Rules.L true (p.M ^ 4 * ‖P‖);
      let aux4_12 := ((@Rules.mulAbs true (p.M ^ 4) ‖P‖).2).2;
      let aux4_13 := @chainSW ((0 : ℝ)) 1000 p.M aux4_10 (M_large p);
      let aux4_14 := (@Rules.mul_rules true (p.M ^ 4) ‖P‖).1 (aux4_5.1 aux4_13) (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq
          (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖) ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1)
          (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ ‖P‖
          from @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ aux4_3.1 hx), (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)])));
      show False from by
          have normalize0 := (show (aux4_11 : ℝ) ≤ (aux4_1 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true false true 0 1 (p.M ^ 4 * ‖P‖) (P.ofLp 0) aux4_14 premise4)
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_0) from
              (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
              (show (aux4_2 : ℝ) = aux4_1 from aux4_3.2.2.2.2.2), (show (aux4_4 : ℝ) = (4 * (@Rules.L true p.M)) from aux4_5.2.1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_6 from @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_7),
              (show (aux4_6 : ℝ) = ((3 * aux4_8) + aux4_9) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux4_8 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux4_9 : ℝ) = (3 * aux4_0) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from @liftLe true 1000 p.M (M_large p) aux4_10),
              (show (aux4_11 : ℝ) = (aux4_4 + (@Rules.L true ‖P‖)) from aux4_12.2 (aux4_12.1 (@Rules.powAbs p.M 4
              (@chainSW ((0 : ℝ)) p.M |p.M| aux4_13 (((@Rules.abs_rules true p.M).2).1))) premise3)), normalize0,
              (show (aux4_2 : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true (|P.ofLp 0|) ‖P‖ hx
              (show (((0 : ℝ)) : ℝ) < (|P.ofLp 0|) from by linarith only [(show ((P.ofLp 0) : ℝ) < ((0 : ℝ)) from by linarith only [
              (show (((0 : ℝ)) : ℝ) < (p.M ^ 4 * ‖P‖) from aux4_14), (show ((p.M ^ 4 * ‖P‖) : ℝ) ≤ (2 * (-(P.ofLp 0)))
              from premise4)]), (show ((-(P.ofLp 0)) : ℝ) ≤ (|P.ofLp 0|) from aux4_3.2.2.1)]))])
              (fun premise4 => let aux4_0 : ℝ := @Rules.Scale.K true 5 1;
      let aux4_1 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
      let aux4_2 := @Rules.abs_rules true t;
      let aux4_3 : ℝ := @Rules.L true (c.ell P);
      let aux4_4 : ℝ := @Rules.L true (|c.ell P|);
      let aux4_5 : ℝ := |P.ofLp 0 - t * c.ell P|;
      let aux4_6 : ℝ := @Rules.L true aux4_5;
      let aux4_7 : ℝ := P.ofLp 0 - t * c.ell P;
      let aux4_8 : ℝ := @Rules.L true aux4_7;
      let aux4_9 := ((((@Rules.abs_rules true aux4_7).2).2).2).2;
      let aux4_10 : ℝ := @Rules.L true (p.M ^ 3);
      let aux4_11 : ℝ := @Rules.L true (p.M ^ 4);
      let aux4_12 := (@Rules.npowLit true p.M 4 rfl).2;
      let aux4_13 : ℝ := @Rules.Scale.K true 1000 1;
      let aux4_14 := @Rules.Scale.nat 1000;
      let aux4_15 : ℝ := @Rules.Scale.K true 2 1;
      let aux4_16 : ℝ := @Rules.Scale.K true 125 1;
      let aux4_17 := show (((0 : ℝ)) : ℝ) < 1000 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show (1000 : ℝ) = (1000 * 1) from @Rules.Scale.linear 1000 1 false 1000 0 aux4_14)];
      let aux4_18 : ℝ := @Rules.L true (p.M ^ 3 * ‖P‖);
      let aux4_19 := ((@Rules.mulAbs true (p.M ^ 3) ‖P‖).2).2;
      let aux4_20 := @chainSW ((0 : ℝ)) 1000 p.M aux4_17 (M_large p);
      let aux4_21 := @chainSW ((0 : ℝ)) p.M |p.M| aux4_20 (((@Rules.abs_rules true p.M).2).1);
      let aux4_22 : ℝ := @Rules.L true (p.M ^ 4 * ‖P‖);
      let aux4_23 := ((@Rules.mulAbs true (p.M ^ 4) ‖P‖).2).2;
      let aux4_24 := aux4_23.1 (@Rules.powAbs p.M 4 aux4_21) premise3;
      let aux4_25 := @Asym.realNLe aux4_5 (p.M ^ 4 * ‖P‖) premise1;
      let aux4_26 := @Rules.mul_rules true (p.M ^ 4) ‖P‖;
      let aux4_27 := @chainWW ((0 : ℝ)) (|P.ofLp 0|) ‖P‖ ((@Rules.abs_rules true (P.ofLp 0)).1) hx;
      let aux4_28 : ℝ := @Rules.L true (t * c.ell P);
      let aux4_29 := @Rules.sub_rule (P.ofLp 0) (t * c.ell P);
      let aux4_30 := aux4_9.1 (@RealTerm.weaken aux4_7 ((0 : ℝ)) premise2);
      let aux4_31 := (@Rules.mulAbs true t (c.ell P)).2;
      let aux4_32 := show (((0 : ℝ)) : ℝ) < (|t * c.ell P|) from by linarith only [
          (show ((p.M ^ 4 * ‖P‖) : ℝ) < aux4_5 from aux4_25), (show (aux4_7 : ℝ) = ((P.ofLp 0) + (-(t * c.ell P))) from aux4_29),
          (show ((t * c.ell P) : ℝ) ≤ (|t * c.ell P|) from ((@Rules.abs_rules true (t * c.ell P)).2).1),
          (show ((|p.M ^ 4 * ‖P‖|) : ℝ) = (p.M ^ 4 * ‖P‖) from ((((@Rules.abs_rules true (p.M ^ 4 * ‖P‖)).2).2).2).1
          (aux4_26.2.2.2.2.1 ((@Rules.powEvenRules p.M 4 (@Rules.powEven 2)).1) aux4_27)),
          (show (aux4_5 : ℝ) = (-aux4_7) from aux4_30), (show (((0 : ℝ)) : ℝ) < (|p.M ^ 4 * ‖P‖|) from aux4_24),
          (show ((2 * (-(P.ofLp 0))) : ℝ) < (p.M ^ 4 * ‖P‖) from premise4)];
      show False from by
          have normalize0 := (show (aux4_8 : ℝ) ≤ (aux4_28 + ((↑(1 : ℕ) : ℝ) *
              (@Rules.L true 2))) from @Rules.compareLe true true false 0 1 aux4_7 (t * c.ell P)
              (show (((0 : ℝ)) : ℝ) < (-aux4_7) from by linarith only [(show (aux4_7 : ℝ) < ((0 : ℝ)) from premise2)])
              (show ((-aux4_7) : ℝ) ≤ (2 * (t * c.ell P)) from by linarith only [(show ((p.M ^ 4 * ‖P‖) : ℝ) < aux4_5
              from aux4_25), (show (aux4_7 : ℝ) = ((P.ofLp 0) + (-(t * c.ell P))) from aux4_29),
              (show (aux4_5 : ℝ) = (-aux4_7) from aux4_30), (show ((2 * (-(P.ofLp 0))) : ℝ) < (p.M ^ 4 * ‖P‖) from premise4)]))
          simp only [Nat.cast_zero, Nat.cast_one] at normalize0
          linarith only [(show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux4_0) from
              (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
              (show ((@Rules.L true 2) : ℝ) = 1 from aux4_1), (show ((@Rules.L true |t|) : ℝ) =
              (@Rules.L true t) from aux4_2.2.2.2.2.2), (show (aux4_4 : ℝ) = aux4_3
              from (((((@Rules.abs_rules true (c.ell P)).2).2).2).2).2), (show (aux4_6 : ℝ) = aux4_8 from aux4_9.2),
              (show (aux4_10 : ℝ) = (3 * (@Rules.L true p.M)) from (((@Rules.npowLit true p.M 3 rfl).2).2).1),
              (show (aux4_11 : ℝ) = (4 * (@Rules.L true p.M)) from aux4_12.2.1),
              (show ((@Rules.L true 1000) : ℝ) = aux4_13 from @Rules.Scale.liftUnit true 1000 false 1000 1 aux4_14),
              (show (aux4_13 : ℝ) = ((3 * aux4_15) + aux4_16) from @Rules.Scale.Kproduct true 1000 3 2 125 rfl rfl),
              (show (aux4_15 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
              (show (aux4_16 : ℝ) = (3 * aux4_0) from @Rules.Scale.Kpower true 125 3 5 rfl),
              (show ((@Rules.L true 1000) : ℝ) ≤ (@Rules.L true p.M) from @liftLe true 1000 p.M (M_large p) aux4_17),
              (show ((@Rules.L true |t|) : ℝ) ≤ (@Rules.L true 2) from @Rules.weak_le true |t| 2 ht aux4_2.1
              (@RealTerm.weaken ((0 : ℝ)) (@Rules.L true 2) (@chainSW ((0 : ℝ)) 1 (@Rules.L true 2) @Rules.one_rule
              (@RealTerm.eqGe (@Rules.L true 2) 1 aux4_1)))), (show (aux4_18 : ℝ) = (aux4_10 +
              (@Rules.L true ‖P‖)) from aux4_19.2 (aux4_19.1 (@Rules.powAbs p.M 3 aux4_21) premise3)),
              (show (aux4_22 : ℝ) = (aux4_11 + (@Rules.L true ‖P‖)) from aux4_23.2 aux4_24),
              (show (aux4_22 : ℝ) < aux4_6 from @liftLt true (p.M ^ 4 * ‖P‖) aux4_5 aux4_25 (aux4_26.1 (aux4_12.1 aux4_20)
              (@RealTerm.notLe ‖P‖ ((0 : ℝ)) (@revEq (@RealTerm.le ‖P‖ ((0 : ℝ))) |‖P‖| (-‖P‖)
              ((((((@Rules.abs_rules true ‖P‖).2).2).2).2).1) (show ((-‖P‖) : ℝ) < |‖P‖| from by linarith only [
              (show (((0 : ℝ)) : ℝ) ≤ ‖P‖ from aux4_27), (show (((0 : ℝ)) : ℝ) < |‖P‖| from premise3)]))))), normalize0,
              (show (aux4_4 : ℝ) ≤ aux4_18 from @liftLe true (|c.ell P|) (p.M ^ 3 * ‖P‖) (abs_ell_le c P) (aux4_31.1 aux4_32)),
              (show (aux4_28 : ℝ) = ((@Rules.L true t) + aux4_3) from aux4_31.2.2 aux4_32)])))))

/- ## Slope geometry -/

/- Second-to-first coordinate ratio (`ell/s`) as a function of slope. -/
def ratio (t : ℝ) : ℝ := (t - c.Ix.hi) / c.gap

lemma strictMono_ratio : StrictMono c.ratio := by
  intro a b hab
  exact (div_lt_div_iff_of_pos_right c.gap_pos).mpr (by linarith)

lemma ell_of_ratio {P : Plane} (h : 0 < P 0) :
    c.ell P = c.ratio (P 1 / P 0) * P 0 := by
  rw [ell_eq, ratio]
  field_simp

lemma ell_bit {P : Plane} (hx : c.Ix.interior P) :
    -(ρ p ^ 2) * P 0 ≤ c.ell P ∧ c.ell P ≤ 0 := by
  rw [c.ell_of_ratio hx.1]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hx.1.le, mul_nonpos_of_nonpos_of_nonneg ?_ hx.1.le⟩
  · apply (le_div_iff₀ c.gap_pos).mpr
    have h : c.Ix.hi - c.Ix.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.nx
    linarith only [h, hx.2.1]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2.2]) c.gap_pos.le

lemma ell_anchor {P : Plane} (hy : c.Iy.interior P) :
    P 0 ≤ c.ell P ∧ c.ell P ≤ (1 + ρ p ^ 2) * P 0 := by
  rw [c.ell_of_ratio hy.1]
  constructor
  · apply le_mul_of_one_le_left hy.1.le
    apply (le_div_iff₀ c.gap_pos).mpr
    rw [gap]
    linarith only [hy.2.1]
  · refine mul_le_mul_of_nonneg_right ((div_le_iff₀ c.gap_pos).mpr ?_) hy.1.le
    have h : c.Iy.hi - c.Iy.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.ny
    linarith only [h, hy.2.2, show c.gap = c.Iy.lo - c.Ix.hi from rfl]

lemma ratio_output {t : ℝ} (ht : t ∈ Set.Icc c.Iw.lo c.Iw.hi) :
    c.ratio t ∈ Set.Icc (1 - 2 * ρ p) (1 - ρ p / 2) := by
  unfold ρ
  rw [show 2 * (1 / (p.q : ℝ)) = 2 / p.q by ring,
    show 1 / (p.q : ℝ) / 2 = 1 / (2 * p.q) by ring]
  exact c.triple.fw t ht

lemma ell_output {P : Plane} (hw : c.Iw.interior P) :
    (1 - 2 * ρ p) * P 0 ≤ c.ell P := by
  rw [c.ell_of_ratio hw.1]
  exact mul_le_mul_of_nonneg_right (c.ratio_output ⟨hw.2.1.le, hw.2.2.le⟩).1 hw.1.le

/- Lower endpoint of times in the output sector. -/
def openTime : ℝ := (c.ratio c.Iw.hi)⁻¹

/- Upper endpoint of times in the output sector. -/
def closeTime : ℝ := (c.ratio c.Iw.lo)⁻¹

private lemma ratio_lo : 1 - 2 * ρ p ≤ c.ratio c.Iw.lo :=
  (c.ratio_output ⟨le_rfl, c.Iw.sep.le⟩).1

private lemma ratio_hi : c.ratio c.Iw.hi ≤ 1 - ρ p / 2 :=
  (c.ratio_output ⟨c.Iw.sep.le, le_rfl⟩).2

private lemma pos_lo : 0 < c.ratio c.Iw.lo := by
  linarith only [rates p, c.ratio_lo]

private lemma pos_hi : 0 < c.ratio c.Iw.hi :=
  c.pos_lo.trans (c.strictMono_ratio c.Iw.sep)

lemma output_times :
    1 + ρ p / 2 ≤ c.openTime ∧ c.openTime < c.closeTime ∧
      c.closeTime ≤ 1 + 2.5 * ρ p := by
  rcases rates p with ⟨hr, hr', _⟩
  refine ⟨?_, (inv_lt_inv₀ c.pos_hi c.pos_lo).mpr (c.strictMono_ratio c.Iw.sep), ?_⟩
  · rw [openTime, ← one_div]
    apply (le_div_iff₀ c.pos_hi).mpr
    refine (mul_le_mul_of_nonneg_left c.ratio_hi (by positivity)).trans ?_
    nlinarith
  · rw [closeTime, ← one_div]
    apply (div_le_iff₀ c.pos_lo).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c.ratio_lo (by positivity))
    nlinarith

lemma interior_output_iff {P : Plane} (h : 0 < P 0) :
    c.Iw.interior P ↔ c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
  rw [openTime, closeTime, inv_mul_lt_iff₀ c.pos_hi, lt_inv_mul_iff₀ c.pos_lo,
    ell_of_ratio _ h, mul_lt_mul_iff_left₀ h, mul_lt_mul_iff_left₀ h,
    c.strictMono_ratio.lt_iff_lt, c.strictMono_ratio.lt_iff_lt]
  exact ((and_iff_right h).trans and_comm)

/- In the bit sector the Euclidean size is controlled by the horizontal coordinate. -/
lemma norm_bit {P : Plane} (hx : c.Ix.interior P) : ‖P‖ ≤ (1 + p.M) * P 0 := by
  have h1 := (lt_div_iff₀ hx.1).mp (c.triple.Mx.1.trans_lt hx.2.1)
  have h2 := (div_lt_iff₀ hx.1).mp (hx.2.2.trans_le c.triple.Mx.2)
  have hp := hx.1
  have hm : 0 ≤ p.M := by linarith only [M_large p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_sq]
  have : P 1 ^ 2 ≤ (p.M * P 0) ^ 2 := sq_le_sq' (by linarith only [h1]) h2.le
  linarith only [this, mul_nonneg hm (sq_nonneg (P 0))]

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

end

end

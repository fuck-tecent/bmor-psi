import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part116CloseE

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Close
section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.LiftBounds OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker

variable (P : Config)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma waste_small : P.L.book.waste ≤ P.dust := by
  have h : card P.L.Cell * P.pages ≤ P.degree := by
    exact (Classical.byContradiction (fun hyp0 =>
        let w112 := stack (@Rules.L false ((Nat.cast (P.B.b ^ 10502) : ℝ))) (stack (@Rules.L false ((Nat.cast
            (P.pages * P.B.b ^ 50000) : ℝ))) (stack (@Rules.L false ((Nat.cast P.degree : ℝ))) (stack (@Rules.L
            false ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000)) (stack (@Rules.L false ((Nat.cast
            P.B.b : ℝ) ^ 50000)) (stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ))) (stack (@Rules.L false
            ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b :
            ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10502)) (stack (@Rules.L false ((Nat.cast
            P.pages : ℝ))) (stack 1000 (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L false ((Nat.cast
            (card P.L.Cell * P.pages) : ℝ))) (stack 1 (@Pack.Slots.nil 158508024))))))))))))));
        let w185 := step (start w112);
        let w187 := step (step w185);
        let w189 := step (step w187);
        let w195 := @RealTerm.le ((Nat.cast (card P.L.Cell) : ℝ)) @RealTerm.zero;
        let w203 := (((((@strongRulesmul_rules false ((Nat.cast (card P.L.Cell) : ℝ)) ((Nat.cast P.pages :
            ℝ))).2).2).2).2).2;
        let w213 := (@strongAsymnatNLe (card P.L.Cell * P.pages) P.degree hyp0).1;
        let w215 := @Rules.nat_mul (card P.L.Cell) P.pages;
        let w217 := @strongchainSW @RealTerm.zero ((Nat.cast (card P.L.Cell * P.pages) : ℝ)) ((Nat.cast (card
            P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ)) (@strongchainWS @RealTerm.zero ((Nat.cast P.degree : ℝ))
            ((Nat.cast (card P.L.Cell * P.pages) : ℝ)) ((@strongRulesnat_rules P.degree).1) w213)
            (@RealTerm.eqLe ((Nat.cast (card P.L.Cell * P.pages) : ℝ)) ((Nat.cast (card P.L.Cell) : ℝ) *
            (Nat.cast P.pages : ℝ)) w215);
        let w224 := step (step w189);
        let w226 := step (step w224);
        let w228 := step (step w226);
        let w230 := step (step w228);
        let w238 := @Asym.natEq P.degree (P.pages * P.B.b ^ 50000) (powerPage P);
        let w250 := @strongRulesexp_false 1000;
        let w286 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 50000 rfl).2;
        let w294 := @Rules.nat_mul P.pages (P.B.b ^ 50000);
        let w299 := @Rules.nat_pow P.B.b 50000;
        let w329 := @strongRulesmul_rules false ((Nat.cast P.pages : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 50000);
        let w345 := @strongRealTermnotLe ((Nat.cast P.pages : ℝ)) @RealTerm.zero (@strongrevLe (@RealTerm.le
            ((Nat.cast P.pages : ℝ)) @RealTerm.zero) ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ))
            @RealTerm.zero (w203.1 ((@strongRulesnat_rules (card P.L.Cell)).1)) w217);
        let w347 := w286.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w250.1 P.large);
        endW (sumW (sumW (sumW (testLE (minusW w189) (plusW (start w112)) (@strongliftLe false ((Nat.cast (card
            P.L.Cell) : ℝ)) ((Nat.cast (P.B.b ^ 10502) : ℝ)) (@Asym.natLe (card P.L.Cell) (P.B.b ^ 10502)
            (cardCell P)) (@strongRealTermnotLe ((Nat.cast (card P.L.Cell) : ℝ)) @RealTerm.zero (@strongrevLe
            w195 ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ)) @RealTerm.zero (@skipGuard w195
            (@RealTerm.le @RealTerm.zero ((Nat.cast P.pages : ℝ))) (@RealTerm.le ((Nat.cast (card P.L.Cell) : ℝ)
            * (Nat.cast P.pages : ℝ)) @RealTerm.zero) w203.2.1 ((@strongRulesnat_rules P.pages).1)) w217))))
            (sumW (mulW 39497999 (strongTest (Pack.zeroM (Pack.Env.mk 158508024 (Pack.up 158508024 (Pack.up
            158508024 (Pack.up 158508024 (Pack.up 158508024 (Pack.up 158508024 (Pack.up 158508024 (Pack.up
            158508024 (Pack.up 158508024 (Pack.up 158508024 (Pack.up 158508024 (Pack.up 158508024 (Pack.up
            158508024 (Pack.up 158508024 (Pack.up 158508024 1)))))))))))))) w112)) (plusW w230)
            @strongRulesone_rule)) (testRev (minusW w185) (plusW (step w185)) (@Rules.compareEq false ((Nat.cast
            P.degree : ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) w238)))) (sumW (sumW (testEq (minusW
            (start w112)) (plusW (step w224)) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 10502) : ℝ))
            ((Nat.cast P.B.b : ℝ) ^ 10502) (@Rules.nat_pow P.B.b 10502))) (mulW 39497 (testRev (minusW (step
            w226)) (plusW w228) w250.2))) (sumW (testEq (minusW (step w228)) (plusW (step w189))
            (@Rules.compareEq false ((Nat.cast (card P.L.Cell * P.pages) : ℝ)) ((Nat.cast (card P.L.Cell) : ℝ) *
            (Nat.cast P.pages : ℝ)) w215)) (testEq (minusW (step w224)) (sP 10502 (plusW w224))
            ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2).2).1))))) (sumW (sumW (mulW 39497
            (testRev (sM 1000 (minusW w230)) (plusW (step w226)) (@Rules.Scale.linear 1000 1 false 1000 0
            (@Rules.Scale.nat 1000)))) (sumW (testRev (sM 50000 (minusW w224)) (plusW (step w187)) w286.2.1)
            (testRev (minusW w187) (plusW w185) (@Rules.compareEq false ((Nat.cast (P.pages * P.B.b ^ 50000) :
            ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000) (@eqComp ((Nat.cast (P.pages * P.B.b ^
            50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) *
            (Nat.cast P.B.b : ℝ) ^ 50000) (@eqFlip ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ))
            ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) (@eqFlip ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ))
            ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) w294)) (@Monomial.Proof.dist ((Nat.cast
            P.pages : ℝ)) ((Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 50000) ((Nat.cast P.pages :
            ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000)
            (@Monomial.Proof.rfl' ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)))
            (@Monomial.Proof.rfl' ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000)) w299)))))) (sumW
            (sumW (mulW 39497 (testLE (minusW w228) (plusW w224) (@strongliftLe false (rexp 1000) ((Nat.cast
            P.B.b : ℝ)) P.large w250.1))) (testEq (minusW (step w189)) (aP (plusW w189) (plusW w226))
            (w203.2.2.2.2.2.1 w217))) (sumW (testRev (aM (minusW w226) (minusW (step w187))) (plusW w187)
            (w329.2.2.2.2.2.2.2.2.2.2.1 (w329.1 w345 w347))) (strongTest (minusW (step w185)) (plusW (step
            w228)) (@strongliftLt false ((Nat.cast P.degree : ℝ)) ((Nat.cast (card P.L.Cell * P.pages) : ℝ))
            w213 (@strongchainSW @RealTerm.zero ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) ((Nat.cast P.degree :
            ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ))
            ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) ((@strongRulesmul_rules false ((Nat.cast P.pages : ℝ))
            ((Nat.cast (P.B.b ^ 50000) : ℝ))).1 w345 (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^
            50000) ((Nat.cast (P.B.b ^ 50000) : ℝ)) w347 (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 50000) : ℝ))
            ((Nat.cast P.B.b : ℝ) ^ 50000) w299))) (@RealTerm.eqGe ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ))
            ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) w294)) (@RealTerm.eqGe ((Nat.cast P.degree
            : ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) w238)))))))) rfl))
  refine (P.L.book.waste_le P.degree_pos h).trans ?_
  change (card P.L.Cell * (P.pages : ℝ) * card P.L.Axis) / P.degree ≤ _
  exact (Classical.byContradiction (fun hyp0 =>
      let w161 := stack (@Rules.L false ((Nat.cast P.pages : ℝ))) (stack (@Rules.L false (((Nat.cast P.degree :
          ℝ))⁻¹)) (stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast
          (card P.L.Axis) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ)
          * (Nat.cast (card P.L.Axis) : ℝ) * ((Nat.cast P.degree : ℝ))⁻¹)) (stack (@Rules.L false ((Nat.cast
          P.B.b : ℝ) ^ 30000)) (stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack 1000 (stack
          (@Rules.L false (rexp 1000)) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 502) : ℝ))) (stack (@Rules.L
          false ((Nat.cast (P.B.b ^ 10502) : ℝ))) (stack (@Rules.L false ((Nat.cast (P.pages * P.B.b ^ 50000) :
          ℝ))) (stack (@Rules.L false ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000)) (stack (@Rules.L
          false ((Nat.cast P.B.b : ℝ) ^ 50000)) (stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ))) (stack
          (@Rules.L false ((Nat.cast P.degree : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.L.Axis) : ℝ)))
          (stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ))) (stack (@Rules.L
          false ((Nat.cast P.B.b : ℝ) ^ 502)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ))) (stack (@Rules.L
          false ((Nat.cast P.B.b : ℝ) ^ 10502)) (stack 1 (@Pack.Slots.nil 36256036)))))))))))))))))))));
      let w266 := step (start w161);
      let w268 := step (step w266);
      let w270 := step (step w268);
      let w272 := step (step w270);
      let w274 := step (step w272);
      let w276 := step (step w274);
      let w278 := step (step w276);
      let w284 := @RealTerm.le ((Nat.cast (card P.L.Cell) : ℝ)) @RealTerm.zero;
      let w286 := @RealTerm.le ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ)) @RealTerm.zero;
      let w291 := ((((@strongRulesmul_rules false ((Nat.cast (card P.L.Cell) : ℝ)) ((Nat.cast P.pages :
          ℝ))).2).2).2).2;
      let w296 := (@strongRulesnat_rules P.pages).1;
      let w299 := @RealTerm.le ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast (card
          P.L.Axis) : ℝ)) @RealTerm.zero;
      let w305 := (((((@strongRulesmul_rules false ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ))
          ((Nat.cast (card P.L.Axis) : ℝ))).2).2).2).2).2;
      let w319 := ((((((@strongRulesmul_rules false ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) *
          (Nat.cast (card P.L.Axis) : ℝ)) (((Nat.cast P.degree : ℝ))⁻¹)).2).2).2).2).2).2;
      let w321 := @strongRulesinv_rules false ((Nat.cast P.degree : ℝ));
      let w329 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 30000);
      let w339 := @strongAsymrealNLe ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast (card
          P.L.Axis) : ℝ) / (Nat.cast P.degree : ℝ)) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) hyp0;
      let w340 := @strongchainWS @RealTerm.zero (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) ((Nat.cast (card P.L.Cell) :
          ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast (card P.L.Axis) : ℝ) * ((Nat.cast P.degree : ℝ))⁻¹)
          (w329.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 30000 (@Rules.powEven 15000)).1))
          w339;
      let w342 := @strongRealTermnotLe ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast
          (card P.L.Axis) : ℝ)) @RealTerm.zero (@strongrevLe w299 ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast
          P.pages : ℝ) * (Nat.cast (card P.L.Axis) : ℝ) * ((Nat.cast P.degree : ℝ))⁻¹) @RealTerm.zero
          (@skipGuard w299 (@RealTerm.le @RealTerm.zero (((Nat.cast P.degree : ℝ))⁻¹)) (@RealTerm.le ((Nat.cast
          (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast (card P.L.Axis) : ℝ) * ((Nat.cast P.degree :
          ℝ))⁻¹) @RealTerm.zero) w319.1 (w321.2.2.2.1 ((@strongRulesnat_rules P.degree).1))) w340);
      let w344 := @strongRealTermnotLe ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ)) @RealTerm.zero
          (@strongrevLe w286 ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast (card
          P.L.Axis) : ℝ)) @RealTerm.zero (@skipGuard w286 (@RealTerm.le @RealTerm.zero ((Nat.cast (card
          P.L.Axis) : ℝ))) w299 w305.2.1 ((@strongRulesnat_rules (card P.L.Axis)).1)) w342);
      let w351 := step (step w278);
      let w353 := step (step w351);
      let w355 := step (step w353);
      let w383 := @strongRulesexp_false 1000;
      let w396 := plusW (step w353);
      let w429 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 30000 rfl).2;
      let w444 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 50000 rfl).2;
      let w498 := @strongRulesmul_rules false ((Nat.cast P.pages : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 50000);
      let w519 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w383.1 P.large;
      endW (sumW (sumW (sumW (sumW (testLE (minusW w278) (plusW w274) (@strongliftLe false ((Nat.cast (card
          P.L.Cell) : ℝ)) ((Nat.cast (P.B.b ^ 10502) : ℝ)) (@Asym.natLe (card P.L.Cell) (P.B.b ^ 10502)
          (cardCell P)) (@strongRealTermnotLe ((Nat.cast (card P.L.Cell) : ℝ)) @RealTerm.zero (@strongrevLe w284
          ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ)) @RealTerm.zero (@skipGuard w284
          (@RealTerm.le @RealTerm.zero ((Nat.cast P.pages : ℝ))) w286 w291.2.2.1 w296) w344)))) (mulW 8995999
          (strongTest (Pack.zeroM (Pack.Env.mk 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036
          (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up
          36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036
          (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up 36256036 (Pack.up
          36256036 (Pack.up 36256036 1))))))))))))))))))))) w161)) (plusW (step w355)) @strongRulesone_rule)))
          (sumW (testRev (minusW (step w274)) (plusW (step w278)) (@Rules.compareEq false ((Nat.cast P.degree :
          ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) (@Asym.natEq P.degree (P.pages * P.B.b ^ 50000)
          (powerPage P)))) (sumW (testEq (minusW w274) (plusW w355) (@Rules.compareEq false ((Nat.cast (P.B.b ^
          10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502) (@Rules.nat_pow P.B.b 10502))) (testEq (minusW (step
          w272)) (plusW w353) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^
          502) (@Rules.nat_pow P.B.b 502)))))) (sumW (sumW (mulW 8995 (testRev (minusW (step w270)) (plusW w272)
          w383.2)) (testRev (nM (plusW (step w268))) (plusW w270) w329.1)) (sumW (testEq (minusW w355) (sP 10502
          w396) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2).2).1)) (sumW (testEq (minusW
          w353) (sP 502 w396) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 502 rfl).2).2).1)) (mulW 8995
          (testRev (sM 1000 (minusW (step w355))) (plusW (step w270)) (@Rules.Scale.linear 1000 1 false 1000 0
          (@Rules.Scale.nat 1000)))))))) (sumW (sumW (sumW (testEq (minusW (step w268)) (sP 30000 w396)
          w429.2.1) (testEq (minusW w266) (minusW (step w278)) w321.1)) (sumW (testRev (sM 50000 (minusW (step
          w353))) (plusW (step w276)) w444.2.1) (sumW (testRev (minusW w276) (plusW (step w274))
          (@Rules.compareEq false ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast
          P.B.b : ℝ) ^ 50000) (@eqComp ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) *
          (Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000) (@eqFlip
          ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ))
          (@eqFlip ((Nat.cast (P.pages * P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^
          50000) : ℝ)) (@Rules.nat_mul P.pages (P.B.b ^ 50000)))) (@Monomial.Proof.dist ((Nat.cast P.pages : ℝ))
          ((Nat.cast (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 50000) ((Nat.cast P.pages : ℝ) * (Nat.cast
          (P.B.b ^ 50000) : ℝ)) ((Nat.cast P.pages : ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000) (@Monomial.Proof.rfl'
          ((Nat.cast P.pages : ℝ) * (Nat.cast (P.B.b ^ 50000) : ℝ))) (@Monomial.Proof.rfl' ((Nat.cast P.pages :
          ℝ) * (Nat.cast P.B.b : ℝ) ^ 50000)) (@Rules.nat_pow P.B.b 50000))))) (mulW 8995 (testLE (minusW w272)
          w396 (@strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w383.1)))))) (sumW (sumW (testEq
          (minusW w268) (aP (plusW (step w266)) (plusW w266)) (w319.2.2.2.2.1 w340)) (sumW (testEq (minusW (step
          w266)) (aP (plusW (step w351)) (plusW w351)) (w305.2.2.2.2.2.1 w342)) (testRev (aM (minusW (start
          w161)) (minusW (step w276))) (plusW w276) (w498.2.2.2.2.2.2.2.2.2.2.1 (w498.1 (@strongchainWS
          @RealTerm.zero ((Nat.cast 0 : ℝ)) ((Nat.cast P.pages : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ))
          @RealTerm.zero (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0)))
          ((@strongAsymnatLt 0 P.pages (pages_pos P)).1)) (w444.1 w519)))))) (sumW (testLE (minusW w351) (plusW
          (step w272)) (@strongliftLe false ((Nat.cast (card P.L.Axis) : ℝ)) ((Nat.cast (P.B.b ^ 502) : ℝ))
          (@Asym.natLe (card P.L.Axis) (P.B.b ^ 502) (cardAxis P)) (@strongRealTermnotLe ((Nat.cast (card
          P.L.Axis) : ℝ)) @RealTerm.zero (@strongrevLe (@RealTerm.le ((Nat.cast (card P.L.Axis) : ℝ))
          @RealTerm.zero) ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast (card P.L.Axis) :
          ℝ)) @RealTerm.zero (w305.1 (w291.1 ((@strongRulesnat_rules (card P.L.Cell)).1) w296)) w342)))) (sumW
          (strongTest (minusW w270) (plusW w268) (@strongliftLt false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)
          ((Nat.cast (card P.L.Cell) : ℝ) * (Nat.cast P.pages : ℝ) * (Nat.cast (card P.L.Axis) : ℝ) * ((Nat.cast
          P.degree : ℝ))⁻¹) w339 (w329.2.1 (w429.1 w519)))) (testEq (minusW (step w351)) (aP (plusW w278) (plusW
          (start w161))) (w291.2.2.2.2.2.2.1 w344))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma fee_small : P.fee ≤ P.rate / 2 := by
  rw [fee, rate, dust, div_eq_mul_inv];
      exact (Classical.byContradiction (fun hyp0 => @strongsplitGuard P.L.book.waste @RealTerm.zero (fun hyp1 =>
      let w100 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10502);
      let w101 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w114 := @Rules.L false (rexp 1000);
      let w132 := @Rules.L false ((Nat.cast (P.B.b ^ 10502) : ℝ));
      let w160 := stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ))) (stack (@Rules.L false ((Nat.cast
          (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹))) (stack
          (@Rules.L false ((Nat.cast P.A : ℝ))) (stack (@Rules.L false (((Nat.cast P.A : ℝ))⁻¹)) (stack
          (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000)) (stack w100 (stack w101 (stack 1000 (stack w114 (stack
          (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 30000)) (stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^
          30000)⁻¹)) (stack (@Rules.Scale.K false 2 1) (stack (@Rules.Scale.K false 1 2) (stack (@Rules.L false
          (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b :
          ℝ) ^ 30000)⁻¹))) (stack (@Rules.L false (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹)) (stack (@Rules.L false
          ((Nat.cast (P.B.b ^ 5000) : ℝ))) (stack w132 (stack (@Rules.L false 2) (stack (@Rules.L false
          ((Nat.cast (card P.B.W) : ℝ))) (stack 1 (stack (@Rules.L false ((Nat.cast (card P.B.W) : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (@Pack.Slots.nil 5822404400)))))))))))))))))))));
      let w287 := step (start w160);
      let w289 := step (step w287);
      let w291 := step (step w289);
      let w293 := step (step w291);
      let w295 := step (step w293);
      let w297 := step (step w295);
      let w299 := step (step w297);
      let w301 := step (step w299);
      let w303 := step (step w301);
      let w306 := plusW (step w291);
      let w316 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w327 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w316;
      let w334 := step (start w316);
      let w336 := @strongRulesone_rule;
      let w344 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w348 := @strongRulesexp_false 1000;
      let w354 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w348.1;
      let w355 := @strongchainSW @RealTerm.zero w114 w101 (@strongchainSW @RealTerm.zero 1000 w114 (strongEndLT
          (Pack.zeroP w327) (minusW (start w316)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w327) (plusW w334)
          w336)) (testRev (sM 1000 (minusW w334)) (plusW (start w316)) w344)) rfl) (@RealTerm.eqGe w114 1000
          w348.2)) w354;
      let w361 := step (step w303);
      let w377 := @Asym.natEq P.A (P.B.b ^ 5000) P.Aeq;
      let w394 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502)
          (@Rules.nat_pow P.B.b 10502);
      let w399 := @Rules.nat_pow P.B.b 5000;
      let w425 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2).2).1;
      let w432 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2;
      let w450 := @strongRulesinv_rules false ((Nat.cast P.A : ℝ));
      let w480 := @Rules.Scale.right (((Nat.cast P.A : ℝ))⁻¹) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1
          (@Rules.Scale.nat 2));
      let w489 := w450.2.1 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.A : ℝ))
          (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5000) ((Nat.cast (P.B.b ^ 5000) : ℝ)) (w432.1
          (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w348.1 P.large)) (@RealTerm.eqGe
          ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w399)) (@RealTerm.eqGe ((Nat.cast P.A :
          ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w377));
      let w496 := @strongAsymrealNLe (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W)
          : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) hyp0;
      let w500 := @Pack.Slots.nil 12;
      let w502 := stack (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (stack (((Nat.cast P.A : ℝ))⁻¹) w500);
      let w511 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w502;
      let w512 := Pack.zeroP w511;
      let w514 := minusW (start w502);
      let w515 := Pack.zeroM w511;
      let w516 := step (start w502);
      let w524 := testRev (minusW w516) (sP 2 (plusW (start w502))) (@Rules.Scale.linear (((Nat.cast P.A : ℝ))⁻¹
          * 2⁻¹) (((Nat.cast P.A : ℝ))⁻¹) false 1 1 w480);
      let w535 := (@strongRulesnat_rules (card P.L.Cell)).1;
      let w541 := stack w100 (stack w101 (@Pack.Slots.nil 42012));
      let w553 := Pack.Env.mk 42012 (Pack.up 42012 (Pack.up 42012 1)) w541;
      let w558 := step (start w541);
      let w587 := (((((@strongRulesmul_rules false ((Nat.cast (card P.L.Cell) : ℝ)) ((Nat.cast (card P.B.W) : ℝ)
          * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)).2).2).2).2).2;
      let w596 := stack (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack ((Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) :
          ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack P.L.book.waste w500));
      let w609 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w596;
      let w610 := Pack.zeroP w609;
      let w612 := step (start w596);
      let w617 := testLE (minusW (step w612)) w610 hyp1;
      let w619 := plusW (start w596);
      let w628 := @strongchainWS @RealTerm.zero (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (P.L.book.waste + (Nat.cast (card
          P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (endLE w512 w514 1
          (sumW (testLE w515 (plusW w516) (w450.2.2.2.1 ((@strongRulesnat_rules P.A).1))) w524) rfl) w496;
      let w636 := testEq (minusW (start w596)) (aP (plusW (step w612)) (plusW w612)) (@Rules.add_rule
          P.L.book.waste ((Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ)
          ^ 30000)⁻¹)));
      let w639 := strongEndLT w610 (minusW w612) 0 (sumW w617 (sumW (strongTest (Pack.zeroM w609) w619 w628)
          w636)) rfl;
      endW (sumW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step w303)) w306 (@Rules.weak_le false ((Nat.cast
          (card P.B.W) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.B.W) P.B.b (cardW P))
          ((@strongRulesnat_rules (card P.B.W)).1) (@strongRealTermweaken @RealTerm.zero w101 w355)))) (mulW
          1449699929 (strongTest (Pack.zeroM (Pack.Env.mk 5822404400 (Pack.up 5822404400 (Pack.up 5822404400
          (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400
          (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400
          (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400
          (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 (Pack.up 5822404400 1)))))))))))))))))))))
          w160)) (plusW w361) w336))) (sumW (strongTest (sM 100 (minusW w303)) (sP 70 (plusW w361))
          @strongRuleslog_two_false.2) (sumW (mulW 99 (testEq (minusW (step w287)) (plusW w301)
          (@Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w377))) (mulW 99 (testEq
          (minusW (step w295)) (minusW w295) ((@strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^
          30000)).1)))))) (sumW (sumW (mulW 99 (testEq (minusW (step w301)) (plusW w291) w394)) (sumW (mulW 99
          (testEq (minusW w301) (plusW (step w289)) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ))
          ((Nat.cast P.B.b : ℝ) ^ 5000) w399))) (mulW 1449699 (testRev (minusW w293) (plusW (step w293))
          w348.2)))) (sumW (mulW 99 (testRev (sM 30000 (minusW (step w291))) (plusW w295)
          ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 30000 rfl).2).2).1))) (sumW (mulW 99 (testEq
          (minusW w291) (sP 10502 w306) w425)) (mulW 99 (testEq (minusW (step w289)) (sP 5000 w306)
          w432.2.1)))))) (sumW (sumW (sumW (mulW 1449699 (testRev (sM 1000 (minusW w361)) (plusW w293) w344))
          (mulW 99 (testRev (nM (plusW (step w287))) (plusW w289) w450.1))) (sumW (mulW 99 (testRev (nM (plusW
          w297)) (plusW (step w297)) (@Rules.Scale.Kinv false 2))) (sumW (mulW 99 (testEq (minusW w297) (plusW
          w303) (@Rules.Scale.K2 false))) (mulW 1449699 (testLE (minusW (step w293)) w306 w354))))) (sumW (sumW
          (mulW 99 (testRev (aM (minusW w289) (minusW (step w297))) (plusW (step w299)) ((@strongRulesScalelift
          false (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (((Nat.cast P.A : ℝ))⁻¹) false 1 2 w480 rfl).1 w489))) (sumW
          (mulW 99 (strongTest (minusW (step w299)) (plusW w299) (@strongliftLt false (((Nat.cast P.A : ℝ))⁻¹ *
          2⁻¹) (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast
          P.B.b : ℝ) ^ 30000)⁻¹)) w496 (strongEndLT w512 w514 1 (sumW (strongTest w515 (plusW w516) w489) w524)
          rfl)))) (mulW 99 (testLE (minusW (start w160)) (plusW (step w301)) (@Rules.weak_le false ((Nat.cast
          (card P.L.Cell) : ℝ)) ((Nat.cast (P.B.b ^ 10502) : ℝ)) (@Asym.natLe (card P.L.Cell) (P.B.b ^ 10502)
          (cardCell P)) w535 (@strongRealTermweaken @RealTerm.zero w132 (@strongchainSW @RealTerm.zero w100 w132
          (strongEndLT (Pack.zeroP w553) (minusW (start w541)) 0 (sumW (mulW 10501 (strongTest (Pack.zeroM w553)
          (plusW w558) w355)) (testRev (sM 10502 (minusW w558)) (plusW (start w541)) w425)) rfl) (@RealTerm.eqGe
          w132 w100 w394)))))))) (sumW (mulW 99 (testEq (minusW w287) (aP (plusW (start w160)) (plusW (step
          w361))) (w587.2.2.2.2.2.1 w639))) (sumW (mulW 99 (testEq (minusW (step w361)) (aP (plusW (step w303))
          (plusW (step w295))) ((((((((((((@strongRulesmul_rules false ((Nat.cast (card P.B.W) : ℝ)) (((Nat.cast
          P.B.b : ℝ) ^ 30000)⁻¹)).2).2).2).2).2).2).2).2).2).2).1 (@strongRealTermnotLe ((Nat.cast (card P.B.W)
          : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) @RealTerm.zero (@strongrevLe (@RealTerm.le ((Nat.cast (card
          P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) @RealTerm.zero) ((Nat.cast (card P.L.Cell) : ℝ) *
          ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) @RealTerm.zero (w587.1 w535)
          w639))))) (mulW 99 (testLE (minusW w299) (plusW w287) (@strongRulescompareLe false false false 0 0
          (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b :
          ℝ) ^ 30000)⁻¹)) ((Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ)
          ^ 30000)⁻¹)) w628 (endLE w619 (minusW w612) 0 (sumW w636 w617) rfl))))))))) rfl) (fun hyp1 =>
      let w89 := @Rules.L false ((Nat.cast P.A : ℝ));
      let w90 := @Rules.L false (((Nat.cast P.A : ℝ))⁻¹);
      let w95 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000);
      let w100 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10502);
      let w101 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w114 := @Rules.L false (rexp 1000);
      let w115 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 30000);
      let w116 := @Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹);
      let w129 := @Rules.L false ((Nat.cast (P.B.b ^ 5000) : ℝ));
      let w132 := @Rules.L false ((Nat.cast (P.B.b ^ 10502) : ℝ));
      let w133 := @Rules.L false 2;
      let w316 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w327 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w316;
      let w334 := step (start w316);
      let w336 := @strongRulesone_rule;
      let w344 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w348 := @strongRulesexp_false 1000;
      let w354 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w348.1;
      let w355 := @strongchainSW @RealTerm.zero w114 w101 (@strongchainSW @RealTerm.zero 1000 w114 (strongEndLT
          (Pack.zeroP w327) (minusW (start w316)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w327) (plusW w334)
          w336)) (testRev (sM 1000 (minusW w334)) (plusW (start w316)) w344)) rfl) (@RealTerm.eqGe w114 1000
          w348.2)) w354;
      let w372 := @strongRuleslog_two_false.2;
      let w377 := @Asym.natEq P.A (P.B.b ^ 5000) P.Aeq;
      let w378 := @Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w377;
      let w385 := (@strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 30000)).1;
      let w394 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502)
          (@Rules.nat_pow P.B.b 10502);
      let w399 := @Rules.nat_pow P.B.b 5000;
      let w400 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w399;
      let w416 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 30000 rfl).2).2).1;
      let w425 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2).2).1;
      let w432 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2;
      let w450 := @strongRulesinv_rules false ((Nat.cast P.A : ℝ));
      let w489 := w450.2.1 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.A : ℝ))
          (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5000) ((Nat.cast (P.B.b ^ 5000) : ℝ)) (w432.1
          (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w348.1 P.large)) (@RealTerm.eqGe
          ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w399)) (@RealTerm.eqGe ((Nat.cast P.A :
          ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w377));
      let w496 := @strongAsymrealNLe (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W)
          : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) hyp0;
      let w523 := @Rules.Scale.linear (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (((Nat.cast P.A : ℝ))⁻¹) false 1 1
          (@Rules.Scale.right (((Nat.cast P.A : ℝ))⁻¹) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1
          (@Rules.Scale.nat 2)));
      let w535 := (@strongRulesnat_rules (card P.L.Cell)).1;
      let w541 := stack w100 (stack w101 (@Pack.Slots.nil 42012));
      let w553 := Pack.Env.mk 42012 (Pack.up 42012 (Pack.up 42012 1)) w541;
      let w558 := step (start w541);
      let w587 := (((((@strongRulesmul_rules false ((Nat.cast (card P.L.Cell) : ℝ)) ((Nat.cast (card P.B.W) : ℝ)
          * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)).2).2).2).2).2;
      let w635 := @Rules.add_rule P.L.book.waste ((Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ)
          * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹));
      let w717 := stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ))) (stack (@Rules.L false ((Nat.cast
          (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹))) (stack w89
          (stack w90 (stack w95 (stack w100 (stack w101 (stack 1000 (stack w114 (stack w115 (stack w116 (stack
          w129 (stack w132 (stack w133 (stack (@Rules.L false ((Nat.cast (card P.B.W) : ℝ))) (stack 1 (stack
          (@Rules.L false ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (@Pack.Slots.nil
          2911201600)))))))))))))))));
      let w822 := step (start w717);
      let w824 := step (step w822);
      let w826 := step (step w824);
      let w828 := step (step w826);
      let w830 := step (step w828);
      let w832 := step (step w830);
      let w834 := step (step w832);
      let w837 := plusW (step w826);
      let w841 := step (step w834);
      let w927 := stack (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (stack ((Nat.cast (card
          P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (((Nat.cast
          P.A : ℝ))⁻¹) (stack P.L.book.waste (@Pack.Slots.nil 44)))));
      let w955 := Pack.Env.mk 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 1))))) w927;
      let w958 := step (start w927);
      let w965 := step (step w958);
      let w973 := plusW (step w965);
      let w981 := @RealTerm.scale 4 P.L.book.waste;
      let w986 := @Rules.L false P.L.book.waste;
      let w1015 := stack w116 (stack w89 (stack w90 (stack w95 (stack w101 (stack 1000 (stack w114 (stack w129
          (stack w133 (stack w986 (stack w115 (stack 1 (@Pack.Slots.nil 5016001800))))))))))));
      let w1087 := step (start w1015);
      let w1089 := step (step w1087);
      let w1091 := step (step w1089);
      let w1093 := step (step w1091);
      let w1095 := step (step w1093);
      let w1102 := plusW (step w1089);
      let w1107 := step (step w1095);
      let w1169 := @strongRealTermnotLe (((Nat.cast P.A : ℝ))⁻¹) w981 (@strongrevLe (@RealTerm.le (((Nat.cast
          P.A : ℝ))⁻¹) w981) w90 (@RealTerm.add w986 (@RealTerm.scale 2 w133)) (@strongRulescompareLe false
          false false 0 2 (((Nat.cast P.A : ℝ))⁻¹) P.L.book.waste w489) (strongEndLT (aP (plusW w1095) (sP 2
          (plusW (step w1093)))) (minusW (step w1087)) 49 (sumW (sumW (sumW (mulW 1249999 (testLE (minusW (step
          w1091)) w1102 w354)) (sumW (mulW 1249999929 (strongTest (Pack.zeroM (Pack.Env.mk 5016001800 (Pack.up
          5016001800 (Pack.up 5016001800 (Pack.up 5016001800 (Pack.up 5016001800 (Pack.up 5016001800 (Pack.up
          5016001800 (Pack.up 5016001800 (Pack.up 5016001800 (Pack.up 5016001800 (Pack.up 5016001800 (Pack.up
          5016001800 (Pack.up 5016001800 1)))))))))))) w1015)) (plusW w1107) w336)) (strongTest (sM 100 (minusW
          (step w1093))) (sP 70 (plusW w1107)) w372))) (sumW (mulW 49 (testEq (minusW w1087) (plusW w1093)
          w378)) (sumW (mulW 49 (testEq (minusW (start w1015)) (minusW (step w1095)) w385)) (mulW 49 (testEq
          (minusW w1093) (plusW w1089) w400))))) (sumW (sumW (mulW 1249999 (testRev (minusW w1091) (plusW (step
          w1091)) w348.2)) (sumW (mulW 49 (testRev (sM 30000 (minusW (step w1089))) (plusW (step w1095)) w416))
          (mulW 49 (testEq (minusW w1089) (sP 5000 w1102) w432.2.1)))) (sumW (mulW 1249999 (testRev (sM 1000
          (minusW w1107)) (plusW w1091) w344)) (sumW (mulW 49 (testRev (nM (plusW w1087)) (plusW (step w1087))
          w450.1)) (mulW 49 (testLE (minusW w1095) (plusW (start w1015)) (@strongliftLe false P.L.book.waste
          (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) (waste_small P) hyp1))))))) rfl));
      let w1174 := strongEndLT (Pack.zeroP w955) (minusW (step w958)) 1 (sumW (sumW (mulW 1 (strongTest (minusW
          w958) (plusW (start w927)) w496)) (testRev (minusW w965) (sP 2 (plusW w958)) w523)) (sumW (mulW 1
          (testEq (minusW (start w927)) (aP w973 (plusW (step w958))) w635)) (sumW (mulW 1 (strongTest
          (Pack.zeroM w955) w973 hyp1)) (strongTest (sM 4 (minusW (step w965))) (plusW w965) w1169)))) rfl;
      let w1232 := start (stack (P.L.book.waste + (Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ)
          * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (stack ((Nat.cast (card
          P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (((Nat.cast
          P.A : ℝ))⁻¹) (stack P.L.book.waste (@Pack.Slots.nil 72))))));
      let w1234 := step (step w1232);
      let w1236 := plusW (step w1234);
      let w1251 := step (step w1234);
      endW (sumW (sumW (sumW (sumW (mulW 49 (testLE (minusW (step w834)) w837 (@Rules.weak_le false ((Nat.cast
          (card P.B.W) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.B.W) P.B.b (cardW P))
          ((@strongRulesnat_rules (card P.B.W)).1) (@strongRealTermweaken @RealTerm.zero w101 w355)))) (mulW
          724849929 (strongTest (Pack.zeroM (Pack.Env.mk 2911201600 (Pack.up 2911201600 (Pack.up 2911201600
          (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600
          (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600
          (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600 (Pack.up 2911201600
          1))))))))))))))))) w717)) (plusW w841) w336))) (sumW (strongTest (sM 100 (minusW w834)) (sP 70 (plusW
          w841)) w372) (mulW 49 (testEq (minusW (step w822)) (plusW w832) w378)))) (sumW (sumW (mulW 49 (testEq
          (minusW (step w830)) (minusW w830) w385)) (mulW 49 (testEq (minusW (step w832)) (plusW w826) w394)))
          (sumW (mulW 49 (testEq (minusW w832) (plusW (step w824)) w400)) (sumW (mulW 724849 (testRev (minusW
          w828) (plusW (step w828)) w348.2)) (mulW 49 (testRev (sM 30000 (minusW (step w826))) (plusW w830)
          w416)))))) (sumW (sumW (sumW (mulW 49 (testEq (minusW w826) (sP 10502 w837) w425)) (mulW 49 (testEq
          (minusW (step w824)) (sP 5000 w837) w432.2.1))) (sumW (mulW 724849 (testRev (sM 1000 (minusW w841))
          (plusW w828) w344)) (mulW 49 (testRev (nM (plusW (step w822))) (plusW w824) w450.1)))) (sumW (sumW
          (mulW 724849 (testLE (minusW (step w828)) w837 w354)) (mulW 49 (testLE (minusW (start w717)) (plusW
          (step w832)) (@Rules.weak_le false ((Nat.cast (card P.L.Cell) : ℝ)) ((Nat.cast (P.B.b ^ 10502) : ℝ))
          (@Asym.natLe (card P.L.Cell) (P.B.b ^ 10502) (cardCell P)) w535 (@strongRealTermweaken @RealTerm.zero
          w132 (@strongchainSW @RealTerm.zero w100 w132 (strongEndLT (Pack.zeroP w553) (minusW (start w541)) 0
          (sumW (mulW 10501 (strongTest (Pack.zeroM w553) (plusW w558) w355)) (testRev (sM 10502 (minusW w558))
          (plusW (start w541)) w425)) rfl) (@RealTerm.eqGe w132 w100 w394))))))) (sumW (mulW 49 (testEq (minusW
          w822) (aP (plusW (start w717)) (plusW (step w841))) (w587.2.2.2.2.2.1 w1174))) (sumW (mulW 49 (testEq
          (minusW (step w841)) (aP (plusW (step w834)) (plusW (step w830))) ((((((((((((@strongRulesmul_rules
          false ((Nat.cast (card P.B.W) : ℝ)) (((Nat.cast P.B.b : ℝ) ^
          30000)⁻¹)).2).2).2).2).2).2).2).2).2).2).1 (@strongRealTermnotLe ((Nat.cast (card P.B.W) : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) @RealTerm.zero (@strongrevLe (@RealTerm.le ((Nat.cast (card P.B.W) :
          ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) @RealTerm.zero) ((Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast
          (card P.B.W) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) @RealTerm.zero (w587.1 w535) w1174))))) (mulW
          49 (testLE (minusW w824) (aP (plusW w822) (sP 2 (plusW w834))) (@strongRulescompareLe false false
          false 0 2 (((Nat.cast P.A : ℝ))⁻¹) ((Nat.cast (card P.L.Cell) : ℝ) * ((Nat.cast (card P.B.W) : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) w489 (endLE w1236 (sM 4 (minusW w1234)) 0 (sumW (sumW (mulW 3
          (strongTest (minusW (step w1232)) (plusW w1232) w496)) (mulW 1 (testRev (minusW (step w1234)) (sP 2
          (plusW (step w1232))) w523))) (sumW (mulW 3 (testEq (minusW w1232) (aP (plusW w1251) (plusW w1234))
          w635)) (strongTest (sM 4 (minusW w1251)) w1236 w1169))) rfl))))))))) rfl)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma tight_proven : P.Tight where
  hits d a := P.hits d a false _ (P.aim_small d)
  kick d a b h xy := P.hits d a b _ (P.localY_small h xy)
  x := P.x_carry
  y := P.y_carry
  xFee := by
    rw [card_prod]
    exact (Classical.byContradiction (fun hyp0 =>
        let w98 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w103 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10010);
        let w118 := @Rules.L false (rexp 1000);
        let w128 := @Rules.L false ((Nat.cast (P.B.b ^ 10010) : ℝ));
        let w171 := stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (@Rules.L false ((Nat.cast
            (card P.V * card P.L.Lens) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.V * card P.L.Lens) : ℝ)
            * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000)) (stack
            w98 (stack w103 (stack (@Rules.L false ((Nat.cast P.A : ℝ))) (stack (@Rules.L false (((Nat.cast P.A
            : ℝ))⁻¹)) (stack 1000 (stack w118 (stack (@Rules.L false ((Nat.cast (P.B.b ^ 5000) : ℝ))) (stack
            w128 (stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * ((Nat.cast (card P.V) : ℝ) *
            (Nat.cast (card P.L.Lens) : ℝ)))) (stack (@Rules.L false 2) (stack (@Rules.L false ((Nat.cast (card
            P.L.Lens) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ))) (stack (@Rules.L false
            ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens) : ℝ))) (stack 1 (stack (@Rules.L false
            ((Nat.cast P.B.b : ℝ) ^ 30000)) (@Pack.Slots.nil 6019597200)))))))))))))))))));
        let w289 := step (start w171);
        let w291 := step (step w289);
        let w293 := step (step w291);
        let w295 := step (step w293);
        let w297 := step (step w295);
        let w299 := plusW (step w291);
        let w301 := @strongRulesexp_false 1000;
        let w303 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w301.1;
        let w309 := step (step w297);
        let w311 := step (step w309);
        let w313 := step (step w311);
        let w315 := step (step w313);
        let w317 := @strongRulesone_rule;
        let w332 := @Asym.natEq P.A (P.B.b ^ 5000) P.Aeq;
        let w339 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 10010) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10010)
            (@Rules.nat_pow P.B.b 10010);
        let w347 := @Rules.nat_pow P.B.b 5000;
        let w361 := @strongRulesinv_rules false ((Nat.cast P.A : ℝ));
        let w373 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10010 rfl).2).2).1;
        let w380 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2;
        let w394 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w399 := @Rules.nat_mul (card P.V) (card P.L.Lens);
        let w408 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 30000);
        let w428 := @Monomial.Proof.single (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹);
        let w429 := @Monomial.Proof.single ((Nat.cast (card P.V * card P.L.Lens) : ℝ));
        let w438 := @Monomial.Proof.dist (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) ((Nat.cast (card P.V * card
            P.L.Lens) : ℝ)) ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens) : ℝ)) ((Nat.cast (card P.V *
            card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ *
            ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens) : ℝ))) (@Monomial.Proof.join (((Nat.cast
            P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast (card P.V * card P.L.Lens) : ℝ)) ((Nat.cast (card P.V * card
            P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) ((Nat.cast (card P.V * card P.L.Lens) : ℝ) *
            (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1)) (@Monomial.Proof.merge (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)
            ((Nat.cast (card P.V * card P.L.Lens) : ℝ)) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1) ((Nat.cast (card
            P.V * card P.L.Lens) : ℝ) * 1) ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * (((Nat.cast P.B.b : ℝ) ^
            30000)⁻¹ * 1)) w428 w429 (@Monomial.Proof.takeR ((Nat.cast (card P.V * card P.L.Lens) : ℝ))
            (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1) 1 (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1)
            (@Monomial.Proof.right (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1)))) (@Monomial.Proof.merge ((Nat.cast
            (card P.V * card P.L.Lens) : ℝ)) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) ((Nat.cast (card P.V * card
            P.L.Lens) : ℝ) * 1) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1) ((Nat.cast (card P.V * card P.L.Lens) :
            ℝ) * (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1)) w429 w428 (@Monomial.Proof.takeL ((Nat.cast (card P.V *
            card P.L.Lens) : ℝ)) 1 (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1)
            (@Monomial.Proof.left (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * 1))))) (@Monomial.Proof.rfl' (((Nat.cast
            P.B.b : ℝ) ^ 30000)⁻¹ * ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens) : ℝ)))) w399;
        let w456 := stack w98 (stack w103 (@Pack.Slots.nil 40044));
        let w468 := Pack.Env.mk 40044 (Pack.up 40044 (Pack.up 40044 1)) w456;
        let w471 := step (start w456);
        let w480 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let w491 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w480;
        let w496 := step (start w480);
        let w508 := @strongchainSW @RealTerm.zero w118 w98 (@strongchainSW @RealTerm.zero 1000 w118 (strongEndLT
            (Pack.zeroP w491) (minusW (start w480)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w491) (plusW w496)
            w317)) (testRev (sM 1000 (minusW w496)) (plusW (start w480)) w394)) rfl) (@RealTerm.eqGe w118 1000
            w301.2)) w303;
        let w544 := ((((((@strongRulesmul_rules false ((Nat.cast (card P.V * card P.L.Lens) : ℝ)) (((Nat.cast
            P.B.b : ℝ) ^ 30000)⁻¹)).2).2).2).2).2).2;
        let w562 := stack ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ + P.fee)
            (stack (((Nat.cast P.A : ℝ))⁻¹) (stack (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (stack P.fee (stack ((Nat.cast
            (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) (@Pack.Slots.nil 40)))));
        let w588 := Pack.Env.mk 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 1))))) w562;
        let w591 := step (start w562);
        let w593 := step (step w591);
        let w603 := @strongAsymrealNLe ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^
            30000)⁻¹ + P.fee) (((Nat.cast P.A : ℝ))⁻¹) hyp0;
        let w614 := @Rules.Scale.linear (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (((Nat.cast P.A : ℝ))⁻¹) false 1 1
            (@Rules.Scale.right (((Nat.cast P.A : ℝ))⁻¹) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1
            (@Rules.Scale.nat 2)));
        let w621 := @Rules.add_rule ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^
            30000)⁻¹) P.fee;
        let w632 := w361.2.1 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.A : ℝ))
            (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5000) ((Nat.cast (P.B.b ^ 5000) : ℝ)) (w380.1
            (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w301.1 P.large)) (@RealTerm.eqGe
            ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w347)) (@RealTerm.eqGe ((Nat.cast P.A
            : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w332));
        let w637 := strongEndLT (Pack.zeroP w588) (minusW (step w593)) 1 (sumW (sumW (mulW 1 (testLE (minusW
            w593) (plusW (step w591)) (fee_small P))) (mulW 1 (strongTest (minusW w591) (plusW (start w562))
            w603))) (sumW (testEq (sM 2 (minusW (step w591))) (plusW w591) w614) (sumW (mulW 1 (testEq (minusW
            (start w562)) (aP (plusW (step w593)) (plusW w593)) w621)) (strongTest (Pack.zeroM w588) (plusW
            w591) w632)))) rfl;
        let w657 := @RealTerm.le ((Nat.cast (card P.V * card P.L.Lens) : ℝ)) @RealTerm.zero;
        let w727 := start (stack ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ +
            P.fee) (stack (((Nat.cast P.A : ℝ))⁻¹) (stack (((Nat.cast P.A : ℝ))⁻¹ * 2⁻¹) (stack P.fee (stack
            ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) (stack (((Nat.cast
            P.B.b : ℝ) ^ 30000)⁻¹ * ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens) : ℝ)))
            (@Pack.Slots.nil 48)))))));
        let w729 := plusW (step w727);
        let w731 := step (step w727);
        let w733 := step (step w731);
        endW (sumW (sumW (sumW (sumW (mulW 1498899 (testLE (minusW w297) w299 w303)) (mulW 1498899929
            (strongTest (Pack.zeroM (Pack.Env.mk 6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up
            6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up
            6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up
            6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up 6019597200 (Pack.up
            6019597200 (Pack.up 6019597200 1))))))))))))))))))) w171)) (plusW w315) w317))) (sumW (strongTest
            (sM 100 (minusW w311)) (sP 70 (plusW w315)) @strongRuleslog_two_false.2) (sumW (mulW 99 (testEq
            (minusW (step w293)) (plusW (step w297)) (@Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast
            (P.B.b ^ 5000) : ℝ)) w332))) (mulW 99 (testEq (minusW w309) (plusW w293) w339))))) (sumW (sumW (mulW
            99 (testEq (minusW (step w297)) (plusW w291) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ))
            ((Nat.cast P.B.b : ℝ) ^ 5000) w347))) (mulW 1498899 (testRev (minusW (step w295)) (plusW w297)
            w301.2))) (sumW (mulW 99 (testRev (nM (plusW (step w293))) (plusW w295) w361.1)) (sumW (mulW 99
            (testEq (minusW w293) (sP 10010 w299) w373)) (mulW 99 (testEq (minusW w291) (sP 5000 w299)
            w380.2.1)))))) (sumW (sumW (sumW (mulW 1498899 (testRev (sM 1000 (minusW w315)) (plusW (step w295))
            w394)) (mulW 99 (testEq (minusW w289) (plusW (step w313)) (@Rules.compareEq false ((Nat.cast (card
            P.V * card P.L.Lens) : ℝ)) ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens) : ℝ)) w399))))
            (sumW (mulW 99 (testEq (minusW (start w171)) (minusW (step w315)) w408.1)) (sumW (mulW 99 (testRev
            (sM 30000 (minusW (step w291))) (plusW (step w315)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b :
            ℝ)) 30000 rfl).2).2).1))) (mulW 99 (testRev (minusW (step w309)) (plusW (step w289))
            (@Rules.compareEq false ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^
            30000)⁻¹) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens)
            : ℝ))) w438)))))) (sumW (sumW (mulW 99 (testLE (minusW (step w311)) (plusW w309) (@Rules.weak_le
            false ((Nat.cast (card P.L.Lens) : ℝ)) ((Nat.cast (P.B.b ^ 10010) : ℝ)) (@Asym.natLe (card P.L.Lens)
            (P.B.b ^ 10010) (cardLens P)) ((@strongRulesnat_rules (card P.L.Lens)).1) (@strongRealTermweaken
            @RealTerm.zero w128 (@strongchainSW @RealTerm.zero w103 w128 (strongEndLT (Pack.zeroP w468) (minusW
            w471) 0 (sumW (mulW 10009 (strongTest (Pack.zeroM w468) (plusW (start w456)) w508)) (testRev (sM
            10010 (minusW (start w456))) (plusW w471) w373)) rfl) (@RealTerm.eqGe w128 w103 w339)))))) (mulW 99
            (testLE (minusW w313) w299 (@Rules.weak_le false ((Nat.cast (card P.V) : ℝ)) ((Nat.cast P.B.b : ℝ))
            (@Asym.natLe (card P.V) P.B.b (cardV P)) ((@strongRulesnat_rules (card P.V)).1)
            (@strongRealTermweaken @RealTerm.zero w98 w508))))) (sumW (mulW 99 (testEq (minusW (step w289)) (aP
            (plusW w289) (plusW (start w171))) (w544.2.2.2.2.1 w637))) (sumW (mulW 99 (testEq (minusW (step
            w313)) (aP (plusW w313) (plusW (step w311))) ((((((((((((@strongRulesmul_rules false ((Nat.cast
            (card P.V) : ℝ)) ((Nat.cast (card P.L.Lens) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@strongchainSW
            @RealTerm.zero ((Nat.cast (card P.V * card P.L.Lens) : ℝ)) ((Nat.cast (card P.V) : ℝ) * (Nat.cast
            (card P.L.Lens) : ℝ)) (@strongRealTermnotLe ((Nat.cast (card P.V * card P.L.Lens) : ℝ))
            @RealTerm.zero (@strongrevLe w657 ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ)
            ^ 30000)⁻¹) @RealTerm.zero (@skipGuard w657 (@RealTerm.le @RealTerm.zero (((Nat.cast P.B.b : ℝ) ^
            30000)⁻¹)) (@RealTerm.le ((Nat.cast (card P.V * card P.L.Lens) : ℝ) * ((Nat.cast P.B.b : ℝ) ^
            30000)⁻¹) @RealTerm.zero) w544.1 (w408.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ))
            30000 (@Rules.powEven 15000)).1))) w637)) (@RealTerm.eqLe ((Nat.cast (card P.V * card P.L.Lens) :
            ℝ)) ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.L.Lens) : ℝ)) w399))))) (mulW 99 (testLE (minusW
            w295) (aP (plusW (step w309)) (sP 1 (plusW w311))) (@strongRulescompareLe false false false 0 1
            (((Nat.cast P.A : ℝ))⁻¹) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * ((Nat.cast (card P.V) : ℝ) * (Nat.cast
            (card P.L.Lens) : ℝ))) w632 (endLE w729 (sM 2 (minusW (step w733))) 0 (sumW (sumW (mulW 1 (testLE
            (minusW (step w731)) (plusW w731) (fee_small P))) (mulW 1 (strongTest (minusW (step w727)) (plusW
            w727) w603))) (sumW (testEq (sM 2 (minusW w731)) w729 w614) (sumW (mulW 1 (testEq (minusW w727) (aP
            (plusW w733) (plusW (step w731))) w621)) (mulW 1 (testEq (minusW w733) (plusW (step w733)) w438)))))
            rfl))))))))) rfl))
  yFee := by exact (Classical.byContradiction (fun hyp0 =>
      let w115 := stack (@Rules.L false ((Nat.cast (P.B.b ^ 5000) : ℝ))) (stack (@Rules.L false ((Nat.cast
          (P.B.b ^ 502) : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 30000)) (stack (@Rules.L false
          ((Nat.cast P.B.b : ℝ) ^ 5000)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ))) (stack (@Rules.L false
          ((Nat.cast P.B.b : ℝ) ^ 502)) (stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack
          (@Rules.L false ((Nat.cast (card P.L.Axis) : ℝ))) (stack (@Rules.L false ((Nat.cast (card P.L.Axis) :
          ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack (@Rules.L false ((Nat.cast P.A : ℝ))) (stack (@Rules.L
          false (((Nat.cast P.A : ℝ))⁻¹)) (stack 1000 (stack (@Rules.L false (rexp 1000)) (stack 1
          (@Pack.Slots.nil 98308024))))))))))))));
      let w190 := step (start w115);
      let w192 := step (step w190);
      let w194 := step (step w192);
      let w196 := step (step w194);
      let w202 := @RealTerm.le ((Nat.cast (card P.L.Axis) : ℝ)) @RealTerm.zero;
      let w211 := ((((((@strongRulesmul_rules false ((Nat.cast (card P.L.Axis) : ℝ)) (((Nat.cast P.B.b : ℝ) ^
          30000)⁻¹)).2).2).2).2).2).2;
      let w213 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 30000);
      let w223 := @strongRulesinv_rules false ((Nat.cast P.A : ℝ));
      let w231 := @strongAsymrealNLe ((Nat.cast (card P.L.Axis) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)
          (((Nat.cast P.A : ℝ))⁻¹) hyp0;
      let w232 := @strongchainWS @RealTerm.zero (((Nat.cast P.A : ℝ))⁻¹) ((Nat.cast (card P.L.Axis) : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) (w223.2.2.2.1 ((@strongRulesnat_rules P.A).1)) w231;
      let w239 := step (step w196);
      let w241 := step (step w239);
      let w243 := step (step w241);
      let w251 := @Asym.natEq P.A (P.B.b ^ 5000) P.Aeq;
      let w263 := @Rules.nat_pow P.B.b 5000;
      let w269 := @strongRulesexp_false 1000;
      let w284 := plusW (step w192);
      let w297 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2;
      endW (sumW (sumW (sumW (testLE (minusW w196) (plusW w190) (@strongliftLe false ((Nat.cast (card P.L.Axis)
          : ℝ)) ((Nat.cast (P.B.b ^ 502) : ℝ)) (@Asym.natLe (card P.L.Axis) (P.B.b ^ 502) (cardAxis P))
          (@strongRealTermnotLe ((Nat.cast (card P.L.Axis) : ℝ)) @RealTerm.zero (@strongrevLe w202 ((Nat.cast
          (card P.L.Axis) : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) @RealTerm.zero (@skipGuard w202 (@RealTerm.le
          @RealTerm.zero (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (@RealTerm.le ((Nat.cast (card P.L.Axis) : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) @RealTerm.zero) w211.1 (w213.2.2.2.1 ((@strongRulespowEvenRules
          ((Nat.cast P.B.b : ℝ)) 30000 (@Rules.powEven 15000)).1))) w232)))) (sumW (mulW 24497999 (strongTest
          (Pack.zeroM (Pack.Env.mk 98308024 (Pack.up 98308024 (Pack.up 98308024 (Pack.up 98308024 (Pack.up
          98308024 (Pack.up 98308024 (Pack.up 98308024 (Pack.up 98308024 (Pack.up 98308024 (Pack.up 98308024
          (Pack.up 98308024 (Pack.up 98308024 (Pack.up 98308024 (Pack.up 98308024 (Pack.up 98308024
          1)))))))))))))) w115)) (plusW w243) @strongRulesone_rule)) (testEq (minusW w239) (plusW (start w115))
          (@Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w251)))) (sumW (sumW
          (testEq (minusW w190) (plusW w194) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 502) : ℝ)) ((Nat.cast
          P.B.b : ℝ) ^ 502) (@Rules.nat_pow P.B.b 502))) (testEq (minusW (start w115)) (plusW w192)
          (@Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w263))) (sumW
          (mulW 24497 (testRev (minusW w241) (plusW (step w241)) w269.2)) (testRev (nM (plusW w239)) (plusW
          (step w239)) w223.1)))) (sumW (sumW (sumW (testEq (minusW w194) (sP 502 w284) ((((@strongRulesnpowLit
          false ((Nat.cast P.B.b : ℝ)) 502 rfl).2).2).1)) (testEq (minusW w192) (sP 5000 w284) w297.2.1)) (sumW
          (mulW 24497 (testRev (sM 1000 (minusW w243)) (plusW w241) (@Rules.Scale.linear 1000 1 false 1000 0
          (@Rules.Scale.nat 1000)))) (testEq (minusW (step w194)) (minusW (step w190)) w213.1))) (sumW (sumW
          (testRev (sM 30000 (minusW (step w192))) (plusW (step w190)) ((((@strongRulesnpowLit false ((Nat.cast
          P.B.b : ℝ)) 30000 rfl).2).2).1)) (mulW 24497 (testLE (minusW (step w241)) w284 (@strongliftLe false
          (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w269.1)))) (sumW (testEq (minusW (step w196)) (aP (plusW
          w196) (plusW (step w194))) (w211.2.2.2.2.1 w232)) (strongTest (minusW (step w239)) (plusW (step w196))
          (@strongliftLt false (((Nat.cast P.A : ℝ))⁻¹) ((Nat.cast (card P.L.Axis) : ℝ) * ((Nat.cast P.B.b : ℝ)
          ^ 30000)⁻¹) w231 (w223.2.1 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast
          P.A : ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5000) ((Nat.cast (P.B.b ^ 5000) : ℝ))
          (w297.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w269.1 P.large))
          (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w263)) (@RealTerm.eqGe
          ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w251))))))))) rfl))
  fee := P.fee_small.trans (half_le_self P.rate_pos.le)

end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

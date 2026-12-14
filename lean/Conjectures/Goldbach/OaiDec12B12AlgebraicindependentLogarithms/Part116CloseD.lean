import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part116CloseC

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
/-! ### Tile, window and carry estimates -/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma tile_small (h : P.H) (i j) :
    ‖(P.tile h).val i j‖ ≤ exp ((P.B.b : ℝ)^8) ∧
      ‖(P.tile h)⁻¹.val i j‖ ≤ exp ((P.B.b : ℝ)^8) := by
  have ht (k) :
      ‖(P.deck.tile P.A h).coord k‖ ≤ exp ((P.B.b : ℝ)^4) := by
    rw [Int.norm_eq_abs]
    exact (Classical.byContradiction (fun hyp0 =>
        let w64 := @Rules.L false (rexp 1000);
        let w66 := @Rules.L false ((Nat.cast P.A : ℝ));
        let w76 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w81 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000);
        let w88 := @Rules.L false ((Nat.cast (P.B.b ^ 5000) : ℝ));
        let w103 := stack w64 (stack (@Rules.L false w66) (stack (@Rules.L false ((Nat.cast P.cost : ℝ))) (stack
            (@Rules.L false ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast P.A : ℝ))) (stack w66 (stack
            (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 4)) (stack w76 (stack w81 (stack w88 (stack 1 (stack 1000
            (@Pack.Slots.nil 770062028)))))))))));
        let w179 := step (start w103);
        let w183 := step (step w179);
        let w186 := step (step w183);
        let w188 := step (step w186);
        let w190 := step (step w188);
        let w202 := stack w76 (stack w81 (@Pack.Slots.nil 20004));
        let w214 := Pack.Env.mk 20004 (Pack.up 20004 (Pack.up 20004 1)) w202;
        let w217 := step (start w202);
        let w228 := stack 1 (stack 1000 (@Pack.Slots.nil 4004));
        let w239 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w228;
        let w242 := step (start w228);
        let w246 := @strongRulesone_rule;
        let w254 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w258 := @strongRulesexp_false 1000;
        let w264 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w258.1;
        let w275 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2).2).1;
        let w280 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000)
            (@Rules.nat_pow P.B.b 5000);
        let w285 := @Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) (@Asym.natEq P.A
            (P.B.b ^ 5000) P.Aeq);
        let w288 := @strongRealTermweaken @RealTerm.zero w66 (@strongchainSW @RealTerm.zero w88 w66
            (@strongchainSW @RealTerm.zero w81 w88 (strongEndLT (Pack.zeroP w214) (minusW w217) 0 (sumW (mulW
            4999 (strongTest (Pack.zeroM w214) (plusW (start w202)) (@strongchainSW @RealTerm.zero w64 w76
            (@strongchainSW @RealTerm.zero 1000 w64 (strongEndLT (Pack.zeroP w239) (minusW w242) 0 (sumW (mulW
            999 (strongTest (Pack.zeroM w239) (plusW (start w228)) w246)) (testRev (sM 1000 (minusW (start
            w228))) (plusW w242) w254)) rfl) (@RealTerm.eqGe w64 1000 w258.2)) w264))) (testRev (sM 5000 (minusW
            (start w202))) (plusW w217) w275)) rfl) (@RealTerm.eqGe w88 w81 w280)) (@RealTerm.eqGe w66 w88
            w285));
        let w316 := plusW (step w186);
        let w324 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 4 rfl).2;
        let w345 := ((((((@strongRulesmul_rules false ((Nat.cast P.cost : ℝ)) w66).2).2).2).2).2).2;
        let w351 := @Rules.L false ((Nat.cast P.A : ℝ) ^ P.cost);
        let w354 := @Rules.L false ((Nat.cast (P.A ^ P.cost) : ℝ));
        let w357 := @Rules.L false ((Nat.cast ((P.deck.tile P.A h).coord k).natAbs : ℝ));
        let w358 := @Rules.L false (|(Int.cast ((P.deck.tile P.A h).coord k) : ℝ)|);
        let w359 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4));
        let w364 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 4);
        let w369 := @strongAsymrealNLe (|(Int.cast ((P.deck.tile P.A h).coord k) : ℝ)|) (rexp ((Nat.cast P.B.b :
            ℝ) ^ 4)) hyp0;
        let w371 := @strongliftLt false (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (|(Int.cast ((P.deck.tile P.A h).coord
            k) : ℝ)|) w369 w364.1;
        let w373 := @Rules.int_natAbs ((P.deck.tile P.A h).coord k);
        let w374 := @Rules.compareEq false ((Nat.cast ((P.deck.tile P.A h).coord k).natAbs : ℝ)) (|(Int.cast
            ((P.deck.tile P.A h).coord k) : ℝ)|) w373;
        let w393 := @strongliftLe false ((Nat.cast ((P.deck.tile P.A h).coord k).natAbs : ℝ)) ((Nat.cast (P.A ^
            P.cost) : ℝ)) (@Asym.natLe (((P.deck.tile P.A h).coord k).natAbs) (P.A ^ P.cost) (P.works.small P.A2
            le_rfl h k)) (@strongchainSW @RealTerm.zero (|(Int.cast ((P.deck.tile P.A h).coord k) : ℝ)|)
            ((Nat.cast ((P.deck.tile P.A h).coord k).natAbs : ℝ)) (@strongchainWS @RealTerm.zero (rexp
            ((Nat.cast P.B.b : ℝ) ^ 4)) (|(Int.cast ((P.deck.tile P.A h).coord k) : ℝ)|) (@strongRealTermweaken
            @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) w364.1) w369) (@RealTerm.eqGe ((Nat.cast
            ((P.deck.tile P.A h).coord k).natAbs : ℝ)) (|(Int.cast ((P.deck.tile P.A h).coord k) : ℝ)|) w373));
        let w396 := @Rules.compareEq false ((Nat.cast (P.A ^ P.cost) : ℝ)) ((Nat.cast P.A : ℝ) ^ P.cost)
            (@Rules.nat_pow P.A P.cost);
        let w402 := (((@strongRulespow_rules false ((Nat.cast P.A : ℝ)) P.cost).2).2).1;
        let w404 := @strongchainSW @RealTerm.zero w351 ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast P.A :
            ℝ)) (@strongchainSW @RealTerm.zero w354 w351 (@strongchainSW @RealTerm.zero w357 w354
            (@strongchainSW @RealTerm.zero w358 w357 (@strongchainWS @RealTerm.zero w359 w358 (@chainWW
            @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 4) w359 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 4
            (@Rules.powEven 2)).1) (@RealTerm.eqGe w359 ((Nat.cast P.B.b : ℝ) ^ 4) w364.2)) w371)
            (@RealTerm.eqGe w357 w358 w374)) w393) (@RealTerm.eqLe w354 w351 w396)) (@RealTerm.eqLe w351
            ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast P.A : ℝ)) w402);
        let w411 := @RealTerm.le ((Nat.cast P.cost : ℝ)) @RealTerm.zero;
        let w466 := start (stack w357 (stack ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast P.A : ℝ)) (stack
            w351 (stack w358 (stack ((Nat.cast P.B.b : ℝ) ^ 4) (stack w359 (stack w354 (@Pack.Slots.nil
            28))))))));
        let w468 := step (step w466);
        let w470 := step (step w468);
        let w478 := step (step w470);
        endW (sumW (sumW (sumW (strongTest (sM 65536 (minusW w179)) (aP (plusW (step w183)) (sP 1048576 (plusW
            w190))) (((@strongRuleslog_rules false w66).2).1 w288)) (sumW (mulW 190559423 (strongTest
            (Pack.zeroM (Pack.Env.mk 770062028 (Pack.up 770062028 (Pack.up 770062028 (Pack.up 770062028 (Pack.up
            770062028 (Pack.up 770062028 (Pack.up 770062028 (Pack.up 770062028 (Pack.up 770062028 (Pack.up
            770062028 (Pack.up 770062028 (Pack.up 770062028 1))))))))))) w103)) (plusW w190) w246)) (testEq
            (minusW (step w183)) (plusW (step w188)) w285))) (sumW (mulW 191607 (testRev (minusW (step w190))
            (plusW (start w103)) w258.2)) (sumW (testEq (minusW (step w188)) (plusW w188) w280) (mulW 191607
            (testRev (sM 1000 (minusW w190)) (plusW (step w190)) w254))))) (sumW (sumW (testEq (minusW w188) (sP
            5000 w316) w275) (sumW (mulW 65535 (testRev (sM 4 (minusW (step w186))) (plusW w186) w324.2.1))
            (mulW 191607 (testLE (minusW (start w103)) w316 w264)))) (sumW (mulW 65535 (testEq (minusW w183) (aP
            (plusW (step w179)) (plusW w179)) (w345.2.2.2.2.1 w404))) (sumW (mulW 65535 (testLE (minusW (step
            w179)) w316 (@strongliftLe false ((Nat.cast P.cost : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe P.cost
            P.B.b P.cost_le) (@strongRealTermnotLe ((Nat.cast P.cost : ℝ)) @RealTerm.zero (@strongrevLe w411
            ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast P.A : ℝ)) @RealTerm.zero (@skipGuard w411
            (@RealTerm.le @RealTerm.zero w66) (@RealTerm.le ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast P.A
            : ℝ)) @RealTerm.zero) w345.1 w288) w404))))) (mulW 65535 (testLE (minusW w186) (plusW w183)
            (@strongRulescompareLe false false false 0 0 ((Nat.cast P.B.b : ℝ) ^ 4) ((Nat.cast P.cost : ℝ) *
            Rules.L false (Nat.cast P.A : ℝ)) (w324.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast
            P.B.b : ℝ)) w258.1 P.large)) (endLE (plusW w470) (minusW (step w466)) 0 (sumW (sumW (testRev (minusW
            (step w468)) (plusW w466) w374) (sumW (testEq (minusW w478) (plusW w468) w396) (testRev (minusW
            w470) (plusW (step w470)) w364.2))) (sumW (testEq (minusW w468) (plusW (step w466)) w402) (sumW
            (strongTest (minusW (step w470)) (plusW (step w468)) w371) (testLE (minusW w466) (plusW w478)
            w393)))) rfl)))))))) rfl))
  have ho : 1 ≤ exp ((P.B.b : ℝ)^4) := one_le_exp (by positivity)
  have up :
      ((card P.s.ι + 1) * exp ((P.B.b : ℝ)^4)) ^ P.s.d ≤ exp ((P.B.b : ℝ)^8) := by
    exact (Classical.byContradiction (fun hyp0 =>
        let w50 := @Rules.L false ((((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4)) ^
            P.s.d);
        let w52 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4));
        let w54 := @Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1);
        let w56 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 8));
        let w57 := @Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4));
        let w105 := start (stack w50 (stack ((Nat.cast P.s.d : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^
            4))) (stack ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) (stack
            ((Nat.cast P.B.b : ℝ) ^ 8) (stack w56 (stack ((Nat.cast P.s.d : ℝ) * Rules.L false (((Nat.cast (card
            P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (stack ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b
            : ℝ) ^ 4) (@Pack.Slots.nil 44))))))));
        let w107 := step (step w105);
        let w111 := step (step w107);
        let w113 := plusW (step w111);
        let w119 := @RealTerm.le ((Nat.cast P.s.d : ℝ)) @RealTerm.zero;
        let w127 := (((((@strongRulesmul_rules false ((Nat.cast P.s.d : ℝ)) w57).2).2).2).2).2;
        let w131 := @strongRulesnat_rules P.s.d;
        let w137 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 8);
        let w144 := @strongliftLt false (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) ((((Nat.cast (card P.s.ι) : ℝ) + 1) *
            rexp ((Nat.cast P.B.b : ℝ) ^ 4)) ^ P.s.d) (@strongAsymrealNLe ((((Nat.cast (card P.s.ι) : ℝ) + 1) *
            rexp ((Nat.cast P.B.b : ℝ) ^ 4)) ^ P.s.d) (rexp ((Nat.cast P.B.b : ℝ) ^ 8)) hyp0) w137.1;
        let w149 := (((@strongRulespow_rules false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b :
            ℝ) ^ 4)) P.s.d).2).2).1;
        let w151 := @strongchainSW @RealTerm.zero w50 ((Nat.cast P.s.d : ℝ) * Rules.L false (((Nat.cast (card
            P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (@strongchainWS @RealTerm.zero w56 w50
            (@chainWW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 8) w56 ((@strongRulespowEvenRules ((Nat.cast P.B.b
            : ℝ)) 8 (@Rules.powEven 4)).1) (@RealTerm.eqGe w56 ((Nat.cast P.B.b : ℝ) ^ 8) w137.2)) w144)
            (@RealTerm.eqLe w50 ((Nat.cast P.s.d : ℝ) * Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp
            ((Nat.cast P.B.b : ℝ) ^ 4))) w149);
        let w157 := @strongRealTermnotLe ((Nat.cast P.s.d : ℝ)) @RealTerm.zero (@strongrevLe w119 ((Nat.cast
            P.s.d : ℝ) * Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4)))
            @RealTerm.zero (@skipGuard w119 (@RealTerm.le @RealTerm.zero w57) (@RealTerm.le ((Nat.cast P.s.d :
            ℝ) * Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4)))
            @RealTerm.zero) w127.2.1 (@strongRealTermweaken @RealTerm.zero w57 (@strongRealTermnotLe w57
            @RealTerm.zero (@strongrevLe (@RealTerm.le w57 @RealTerm.zero) ((Nat.cast P.s.d : ℝ) * Rules.L false
            (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4))) @RealTerm.zero (w127.1
            w131.1) w151)))) w151);
        let w168 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 4);
        let w178 := @Rules.L false 2;
        let w179 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w190 := stack w168 (stack ((Nat.cast P.B.b : ℝ) ^ 4) (stack w52 (stack w54 (stack w57 (stack w178
            (stack w179 (stack (@Rules.L false ((Nat.cast (card P.s.ι) : ℝ))) (stack 1 (@Pack.Slots.nil
            483568483171444299143577600)))))))));
        let w265 := step (start w190);
        let w267 := step (step w265);
        let w280 := step (step w267);
        let w282 := step (step w280);
        let w284 := plusW (step w282);
        let w296 := @strongRulesone_rule;
        let w306 := @strongRuleslog_two_false.2;
        let w311 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 4);
        let w322 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 4 rfl).2;
        let w332 := @strongRulesmul_rules false ((Nat.cast (card P.s.ι) : ℝ) + 1) (rexp ((Nat.cast P.B.b : ℝ) ^
            4));
        let w350 := stack ((Nat.cast (card P.s.ι) : ℝ)) (stack ((Nat.cast (card P.s.ι) : ℝ) + 1) (stack 1
            (@Pack.Slots.nil 12)));
        let w363 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w350;
        let w364 := Pack.zeroP w363;
        let w366 := step (start w350);
        let w368 := Pack.zeroM w363;
        let w369 := plusW (start w350);
        let w370 := @strongRulesnat_rules (card P.s.ι);
        let w374 := plusW (step w366);
        let w377 := minusW (start w350);
        let w378 := minusW (step w366);
        let w381 := @Rules.add_rule ((Nat.cast (card P.s.ι) : ℝ)) 1;
        let w385 := strongEndLT w364 (minusW w366) 0 (sumW (testLE w368 w369 w370.1) (sumW (strongTest w368 w374
            w296) (testRev (aM w377 w378) (plusW w366) w381))) rfl;
        let w387 := w332.1 w385 w311.1;
        let w392 := @RealTerm.scale 18446744073709551616 1;
        let w396 := @Rules.L false 1;
        let w399 := @RealTerm.add w396 (@RealTerm.scale 64 w178);
        let w412 := @strongRulesexp_false 1000;
        let w415 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w412.1 P.large;
        let w426 := stack w178 (stack w396 (stack 1 (@Pack.Slots.nil 162640)));
        let w427 := stack w168 w426;
        let w461 := Pack.Env.mk 162640 (Pack.up 162640 (Pack.up 162640 (Pack.up 162640 (Pack.up 162640 1))))
            w427;
        let w463 := step (start w427);
        let w472 := @Rules.log_one_rule false;
        let w473 := @RealTerm.eqLe w396 @RealTerm.zero w472;
        let w480 := step (step w463);
        let w499 := start (stack w178 (stack 1 (@Pack.Slots.nil 680)));
        let w510 := strongEndLT (sP 10 (plusW w499)) (sM 7 (minusW (step w499))) 9 (strongTest (sM 100 (minusW
            w499)) (sP 70 (plusW (step w499))) w306) rfl;
        let w542 := start (stack w168 (stack w179 (stack 1 (@Pack.Slots.nil 16020))));
        let w544 := step (step w542);
        let w548 := @RealTerm.scale 1000 1;
        let w552 := @Rules.L false (rexp 1000);
        let w554 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w557 := @RealTerm.eqGe w552 1000 w412.2;
        let w559 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w412.1;
        let w568 := endLE (sP 4000 (plusW w544)) (minusW w542) 0 (sumW (mulW 3 (testLE (sM 1000 (minusW w544))
            (plusW (step w542)) (@chainWW w548 w552 w179 (@chainWW w548 1000 w552 (@RealTerm.eqGe 1000 w548
            w554) w557) w559))) (testRev (sM 4 (minusW (step w542))) (plusW w542) w322.2.1)) rfl;
        let w590 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
        let w601 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w590;
        let w606 := step (start w590);
        let w648 := start (stack ((Nat.cast (card P.s.ι) : ℝ)) (stack ((Nat.cast (card P.s.ι) : ℝ) + 1) (stack 1
            (@Pack.Slots.nil 16))));
        let w656 := step (step w648);
        let w692 := stack w50 (stack ((Nat.cast P.s.d : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4)))
            (stack ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) (stack ((Nat.cast
            P.B.b : ℝ) ^ 8) (stack w56 (stack 1 (stack ((Nat.cast P.s.d : ℝ) * Rules.L false (((Nat.cast (card
            P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (stack ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b
            : ℝ) ^ 4) (@Pack.Slots.nil 73786976294838206496))))))));
        let w730 := Pack.Env.mk 73786976294838206496 (Pack.up 73786976294838206496 (Pack.up 73786976294838206496
            (Pack.up 73786976294838206496 (Pack.up 73786976294838206496 (Pack.up 73786976294838206496 (Pack.up
            73786976294838206496 (Pack.up 73786976294838206496 (Pack.up 73786976294838206496 1)))))))) w692;
        let w733 := step (start w692);
        let w737 := step (step w733);
        let w739 := step (step w737);
        let w752 := step (step w739);
        let w756 := @Monomial.Proof.dist ((Nat.cast P.s.d : ℝ)) w52 ((Nat.cast P.B.b : ℝ) ^ 4) ((Nat.cast P.s.d
            : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4))) ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ)
            ^ 4) (@Monomial.Proof.rfl' ((Nat.cast P.s.d : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4))))
            (@Monomial.Proof.rfl' ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4)) w311.2;
        let w779 := @Rules.L false ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4);
        let w780 := @strongRulesmul_rules false ((Nat.cast P.s.d : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 4);
        let w781 := w780.1 w157 (w322.1 w415);
        let w783 := stack w779 w426;
        let w784 := Pack.Env.mk 162640 (Pack.up 162640 (Pack.up 162640 (Pack.up 162640 (Pack.up 162640 1))))
            w783;
        let w786 := step (start w783);
        let w799 := step (step w786);
        let w813 := @Rules.L false ((Nat.cast P.s.d : ℝ));
        let w818 := stack w168 (stack w813 (stack w779 (stack 1 (@Pack.Slots.nil 16012))));
        let w837 := step (start w818);
        let w839 := step (step w837);
        let w869 := w780.2.2.2.2.2.2.2.2.2.2.1 w781;
        let w885 := @RealTerm.scale 2 ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4);
        let w890 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 8);
        let w893 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 8 rfl).2;
        let w915 := stack w168 (stack 1000 (stack w552 (stack w813 (stack w779 (stack w178 (stack w179 (stack
            w890 (stack 1 (@Pack.Slots.nil 1207600)))))))));
        let w975 := step (start w915);
        let w977 := step (step w975);
        let w980 := step (step w977);
        let w985 := step (step w980);
        let w989 := plusW (step w985);
        let w1017 := plusW (step w980);
        let w1043 := @strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 8) w885 (@strongrevLe (@RealTerm.le ((Nat.cast
            P.B.b : ℝ) ^ 8) w885) w890 (@RealTerm.add w779 (@RealTerm.scale 1 w178)) (@strongRulescompareLe
            false false false 0 1 ((Nat.cast P.B.b : ℝ) ^ 8) ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4)
            (w893.1 w415)) (strongEndLT (aP (plusW (step w977)) (sP 1 (plusW w980))) (minusW w985) 99 (sumW
            (sumW (sumW (mulW 299929 (strongTest (Pack.zeroM (Pack.Env.mk 1207600 (Pack.up 1207600 (Pack.up
            1207600 (Pack.up 1207600 (Pack.up 1207600 (Pack.up 1207600 (Pack.up 1207600 (Pack.up 1207600
            (Pack.up 1207600 (Pack.up 1207600 1))))))))) w915)) w989 w296)) (strongTest (sM 100 (minusW w980))
            (sP 70 w989) w306)) (sumW (mulW 299 (testRev (minusW w975) (plusW (step w975)) w412.2)) (mulW 299
            (testRev (sM 1000 (minusW (step w985))) (plusW w975) w554)))) (sumW (sumW (mulW 99 (testRev (sM 8
            (minusW (step w980))) (plusW w985) w893.2.1)) (mulW 99 (testEq (minusW (start w915)) (sP 4 w1017)
            w322.2.1))) (sumW (mulW 299 (testLE (minusW (step w975)) w1017 w559)) (sumW (mulW 99 (testEq (minusW
            (step w977)) (aP (plusW w977) (plusW (start w915))) w869)) (mulW 99 (testLE (minusW w977) w1017
            (@strongliftLe false ((Nat.cast P.s.d : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe P.s.d P.B.b
            P.s.d_le) w157))))))) rfl));
        let w1081 := step (step w111);
        endW (sumW (sumW (testLE (sM 2 (minusW w107)) w113 (@strongProjectposLe ((Nat.cast P.s.d : ℝ))
            (@RealTerm.scale 2 w54) w57 (@RealTerm.scale 2 ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast
            (card P.s.ι) : ℝ) + 1))) ((Nat.cast P.s.d : ℝ) * Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) *
            rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (@Monomial.Proof.scale ((Nat.cast P.s.d : ℝ)) 2 w54 ((Nat.cast
            P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) (@Monomial.Proof.rfl' ((Nat.cast P.s.d
            : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)))) (@Monomial.Proof.rfl' ((Nat.cast P.s.d :
            ℝ) * Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4)))) w157
            (endLE (sP 2 (plusW w267)) (minusW (step w267)) 6553599 (sumW (sumW (sumW (mulW 24 (strongTest (sM
            65536 (minusW (start w190))) (aP (plusW w265) (sP 1048576 w284)) (((@strongRuleslog_rules false
            ((Nat.cast P.B.b : ℝ) ^ 4)).2).1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 4 (@Rules.powEven
            2)).1)))) (mulW 120892120792861074701025279 (strongTest (Pack.zeroM (Pack.Env.mk
            483568483171444299143577600 (Pack.up 483568483171444299143577600 (Pack.up
            483568483171444299143577600 (Pack.up 483568483171444299143577600 (Pack.up
            483568483171444299143577600 (Pack.up 483568483171444299143577600 (Pack.up
            483568483171444299143577600 (Pack.up 483568483171444299143577600 (Pack.up
            483568483171444299143577600 (Pack.up 483568483171444299143577600 1))))))))) w190)) w284 w296)))
            (sumW (mulW 65535 (strongTest (sM 100 (minusW w280)) (sP 70 w284) w306)) (mulW 6553599 (testRev
            (minusW w265) (plusW (step w265)) w311.2)))) (sumW (sumW (mulW 1638399 (testRev (sM 4 (minusW (step
            w280))) (plusW (start w190)) w322.2.1)) (mulW 6553599 (testRev (aM (minusW w267) (minusW (step
            w265))) (plusW (step w267)) (w332.2.2.2.2.2.2.2.2.2.2.1 w387)))) (sumW (mulW 6553574 (strongTest (sM
            18446744073709551616 (minusW (step w282))) (plusW w265) (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ)
            ^ 4) w392 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 4) w392) w168 w399
            (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 4) 1 (w322.1 w415))
            (strongEndLT (aP (plusW (step w463)) (sP 64 (plusW w463))) (minusW (start w427)) 9 (sumW (sumW (mulW
            9 (testLE (minusW (step w463)) (Pack.zeroP w461) w473)) (mulW 63 (strongTest (sM 10 (minusW w463))
            (sP 7 (plusW w480)) w510))) (sumW (mulW 9 (testLE (sM 4000 (minusW w480)) (plusW (start w427))
            w568)) (mulW 39551 (strongTest (Pack.zeroM w461) (plusW w480) w296)))) rfl))))) (sumW (mulW 6553599
            (testLE (minusW w282) (plusW (step w280)) (@Rules.weak_le false ((Nat.cast (card P.s.ι) : ℝ))
            ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.s.ι) P.B.b (cardInputs P)) w370.1 (@strongRealTermweaken
            @RealTerm.zero w179 (@strongchainSW @RealTerm.zero w552 w179 (@strongchainSW @RealTerm.zero 1000
            w552 (strongEndLT (Pack.zeroP w601) (minusW (start w590)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM
            w601) (plusW w606) w296)) (testRev (sM 1000 (minusW w606)) (plusW (start w590)) w554)) rfl) w557)
            w559))))) (mulW 6553599 (testLE (minusW w267) (aP (plusW w282) (sP 1 (plusW w280)))
            (@strongRulescompareLe false false false 0 1 ((Nat.cast (card P.s.ι) : ℝ) + 1) ((Nat.cast (card
            P.s.ι) : ℝ)) w385 (endLE (plusW (step w648)) (sM 2 (minusW w648)) 0 (sumW (testEq (minusW (step
            w648)) (aP (plusW w648) (plusW w656)) w381) (testLE (minusW w656) (plusW w648) (w370.2 (strongEndLT
            w364 w377 0 (sumW (strongTest w378 (plusW w366) (@strongRealTermnotLe ((Nat.cast (card P.s.ι) : ℝ) +
            1) 1 (@strongrevLe (@RealTerm.le ((Nat.cast (card P.s.ι) : ℝ) + 1) 1) w54 w396
            (@strongRulescompareLe false false false 0 0 ((Nat.cast (card P.s.ι) : ℝ) + 1) 1 w385)
            (@strongchainWS w396 @RealTerm.zero w54 w473 (@strongRealTermnotLe w54 @RealTerm.zero (@strongrevLe
            (@RealTerm.le w54 @RealTerm.zero) ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ)
            + 1)) @RealTerm.zero (((((((@strongRulesmul_rules false ((Nat.cast P.s.d : ℝ)) w54).2).2).2).2).2).1
            w131.1) (strongEndLT (Pack.zeroP w730) (minusW (step w733)) 0 (sumW (sumW (sumW (mulW
            18446744073709551615 (strongTest (Pack.zeroM w730) (plusW w739) w296)) (testRev (minusW w737) (plusW
            (step w737)) w137.2)) (sumW (testEq (minusW (start w692)) (plusW (step w739)) w149) (testEq (minusW
            w733) (plusW w752) w756))) (sumW (sumW (strongTest (minusW (step w737)) (plusW (start w692)) w144)
            (testEq (minusW (step w739)) (aP (plusW (step w733)) (plusW w733)) ( (fun hyp1 =>
        let w52 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4));
        let w54 := @Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1);
        @Monomial.Proof.dist ((Nat.cast P.s.d : ℝ)) (@Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp
            ((Nat.cast P.B.b : ℝ) ^ 4))) (@RealTerm.add w54 w52) ((Nat.cast P.s.d : ℝ) * Rules.L false
            (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (@RealTerm.add ((Nat.cast
            P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) ((Nat.cast P.s.d : ℝ) * Rules.L false
            (rexp ((Nat.cast P.B.b : ℝ) ^ 4)))) (@Monomial.Proof.rfl' ((Nat.cast P.s.d : ℝ) * Rules.L false
            (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4)))) (@Monomial.Proof.add
            ((Nat.cast P.s.d : ℝ)) w54 w52 ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) +
            1)) ((Nat.cast P.s.d : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (@Monomial.Proof.rfl'
            ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1))) (@Monomial.Proof.rfl'
            ((Nat.cast P.s.d : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4)))))
            ((((((((((((@strongRulesmul_rules false ((Nat.cast (card P.s.ι) : ℝ) + 1) (rexp ((Nat.cast P.B.b :
            ℝ) ^ 4))).2).2).2).2).2).2).2).2).2).2).1 hyp1)) w387))) (sumW (strongTest (sM 18446744073709551616
            (minusW w739)) (plusW w752) (@strongRealTermnotLe ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4)
            w392 (@strongrevLe (@RealTerm.le ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4) w392) w779 w399
            (@strongRulescompareLe false false false 0 64 ((Nat.cast P.s.d : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4) 1
            w781) (strongEndLT (aP (plusW (step w786)) (sP 64 (plusW w786))) (minusW (start w783)) 9 (sumW (sumW
            (mulW 9 (testLE (minusW (step w786)) (Pack.zeroP w784) w473)) (mulW 63 (strongTest (sM 10 (minusW
            w786)) (sP 7 (plusW w799)) w510))) (sumW (mulW 9 (testLE (sM 4000 (minusW w799)) (plusW (start
            w783)) (endLE (sP 4000 (plusW w839)) (minusW (step w837)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk
            16012 (Pack.up 16012 (Pack.up 16012 (Pack.up 16012 (Pack.up 16012 1)))) w818)) (plusW w837)
            (@chainWW @RealTerm.zero w396 w813 (@RealTerm.eqGe w396 @RealTerm.zero w472) (@strongliftLe false 1
            ((Nat.cast P.s.d : ℝ)) (w131.2 w157) w296))) (sumW (testLE (sM 4000 (minusW w839)) (plusW (start
            w818)) w568) (testRev (aM (minusW w837) (minusW (start w818))) (plusW (step w837)) w869))) rfl)))
            (mulW 39551 (strongTest (Pack.zeroM w784) (plusW w799) w296)))) rfl)))) (strongTest (sM 2 (minusW
            w752)) (plusW w737) w1043)))) rfl))))))) (testEq (minusW w366) (aP w369 w374) w381)) rfl))))
            rfl)))))))) rfl))) (sumW (testRev (minusW (step w107)) (plusW w111) w137.2) (testEq (minusW w105)
            w113 w149))) (sumW (sumW (mulW 1 (testEq (minusW (step w105)) (plusW w1081) w756)) (strongTest
            (minusW w111) (plusW w105) w144)) (sumW (mulW 1 (testEq (minusW (step w111)) (aP (plusW w107) (plusW
            (step w105))) ( (fun hyp1 =>
        let w52 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4));
        let w54 := @Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1);
        @Monomial.Proof.dist ((Nat.cast P.s.d : ℝ)) (@Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp
            ((Nat.cast P.B.b : ℝ) ^ 4))) (@RealTerm.add w54 w52) ((Nat.cast P.s.d : ℝ) * Rules.L false
            (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (@RealTerm.add ((Nat.cast
            P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) ((Nat.cast P.s.d : ℝ) * Rules.L false
            (rexp ((Nat.cast P.B.b : ℝ) ^ 4)))) (@Monomial.Proof.rfl' ((Nat.cast P.s.d : ℝ) * Rules.L false
            (((Nat.cast (card P.s.ι) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 4)))) (@Monomial.Proof.add
            ((Nat.cast P.s.d : ℝ)) w54 w52 ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) +
            1)) ((Nat.cast P.s.d : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (@Monomial.Proof.rfl'
            ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1))) (@Monomial.Proof.rfl'
            ((Nat.cast P.s.d : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4)))))
            ((((((((((((@strongRulesmul_rules false ((Nat.cast (card P.s.ι) : ℝ) + 1) (rexp ((Nat.cast P.B.b :
            ℝ) ^ 4))).2).2).2).2).2).2).2).2).2).2).1 hyp1)) w387))) (strongTest (sM 2 (minusW w1081)) (plusW
            (step w107)) w1043)))) rfl))
  rw [tile, ← map_inv]
  exact ⟨(AGL.norm_sym_le ho ht i j).trans up, (AGL.norm_sym_inv_le ho ht i j).trans up⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma window_bounds :
    exp ((P.B.b : ℝ)^20) ≤ P.window ∧ (P.window : ℝ) ≤ exp ((P.B.b : ℝ)^21) := by
  unfold window;
      exact (@And.intro (rexp ((Nat.cast P.B.b : ℝ) ^ 20) ≤ (Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^
          20)⌉₊) : ℝ)) ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ) ≤ rexp ((Nat.cast P.B.b :
          ℝ) ^ 21)) (Classical.byContradiction (fun hyp0 =>
      let w59 := @Rules.L false (rexp 1000);
      let w60 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w67 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w69 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 20);
      let w80 := @Rules.L false 2;
      let w92 := stack 1000 (stack w59 (stack w60 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 100)) (stack
          (@Rules.L false w67) (stack w69 (stack w80 (stack 1 (@Pack.Slots.nil 32105600))))))));
      let w151 := step (start w92);
      let w154 := plusW (step w151);
      let w156 := @strongRulesexp_false 1000;
      let w158 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w156.1;
      let w163 := step (step w151);
      let w165 := step (step w163);
      let w167 := step (step w165);
      let w169 := @strongRulesone_rule;
      let w179 := @strongRuleslog_two_false.2;
      let w188 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 100 rfl).2;
      let w200 := @RealTerm.scale 1000 1;
      let w205 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w213 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 20 rfl).2;
      let w222 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w156.1 P.large;
      let w251 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 20));
      let w259 := stack (@Rules.L false (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0)) (stack (@Rules.L false
          (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊)) (stack w67 (stack w80 (stack ((Nat.cast P.B.b : ℝ) ^ 20)
          (stack w251 (stack 1 (@Pack.Slots.nil 7378697629483820649200)))))));
      let w304 := step (start w259);
      let w308 := step (step w304);
      let w313 := step (step w308);
      let w315 := @Rules.max_rules (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0;
      let w318 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 20);
      let w320 := @strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) w318.1;
      let w327 := plusW (step w313);
      let w337 := plusW (step w308);
      let w341 := @RealTerm.scale 18446744073709551616 1;
      let w345 := @Rules.L false 1;
      let w360 := stack w69 (stack w80 (stack w345 (stack 1 (@Pack.Slots.nil 802640))));
      let w394 := Pack.Env.mk 802640 (Pack.up 802640 (Pack.up 802640 (Pack.up 802640 (Pack.up 802640 1)))) w360;
      let w396 := step (start w360);
      let w413 := step (step w396);
      let w432 := start (stack w80 (stack 1 (@Pack.Slots.nil 680)));
      let w475 := start (stack w60 (stack w69 (stack 1 (@Pack.Slots.nil 80084))));
      let w477 := step (step w475);
      let w495 := endLE (sP 20000 (plusW w477)) (minusW (step w475)) 0 (sumW (mulW 19 (testLE (sM 1000 (minusW
          w477)) (plusW w475) (@chainWW w200 w59 w60 (@chainWW w200 1000 w59 (@RealTerm.eqGe 1000 w200 w205)
          (@RealTerm.eqGe w59 1000 w156.2)) w158))) (testRev (sM 20 (minusW w475)) (plusW (step w475))
          w213.2.1)) rfl;
      let w515 := @strongRulesnat_ceil (rexp ((Nat.cast P.B.b : ℝ) ^ 20));
      let w522 := @Pack.Slots.nil 16;
      let w538 := start (stack (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (stack (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^
          20)⌉₊) (stack 1 w522)));
      let w547 := step (step w538);
      let w559 := stack (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (stack 1 (@Pack.Slots.nil 343322501578756));
      let w573 := step (start w559);
      let w610 := start (stack (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) (stack w251 (stack 1 (@Pack.Slots.nil
          343322506035204))));
      let w612 := step (step w610);
      let w644 := start (stack w69 (stack ((Nat.cast P.B.b : ℝ) ^ 20) (stack 1 (@Pack.Slots.nil 5243142148))));
      let w646 := step (step w644);
      let w730 := start (stack (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) (stack ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast
          P.B.b : ℝ) ^ 20)⌉₊) : ℝ)) (stack (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (stack (min (Nat.cast P.B.n :
          ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) w522))));
      let w732 := step (step w730);
      endW (sumW (sumW (sumW (mulW 7999 (testLE (minusW w151) w154 w158)) (mulW 7999929 (strongTest (Pack.zeroM
          (Pack.Env.mk 32105600 (Pack.up 32105600 (Pack.up 32105600 (Pack.up 32105600 (Pack.up 32105600 (Pack.up
          32105600 (Pack.up 32105600 (Pack.up 32105600 (Pack.up 32105600 1)))))))) w92)) (plusW w167) w169)))
          (sumW (strongTest (sM 100 (minusW (step w165))) (sP 70 (plusW w167)) w179) (mulW 99 (testRev (sM 100
          (minusW (step w151))) (plusW w163) w188.2.1)))) (sumW (sumW (mulW 7999 (testRev (minusW (start w92))
          (plusW w151) w156.2)) (mulW 7999 (testRev (sM 1000 (minusW w167)) (plusW (start w92)) w205))) (sumW
          (mulW 99 (testEq (minusW w165) (sP 20 w154) w213.2.1)) (sumW (mulW 99 (testLE (minusW w163) (plusW
          (step w163)) (@strongliftLe false ((Nat.cast P.B.b : ℝ) ^ 100) w67 P.valid.n_low (w188.1 w222))))
          (mulW 99 (testLE (minusW (step w163)) (aP (plusW w165) (sP 1 (plusW (step w165))))
          (@strongRulescompareLe false false false 0 1 w67 ((Nat.cast P.B.b : ℝ) ^ 20) (@strongchainSW
          @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 100) w67 (w188.1 w222) P.valid.n_low) (endLE (plusW (step
          w304)) (sM 2 (minusW (step w308))) 99 (sumW (sumW (mulW 99 (testEq (minusW (start w259)) (plusW w313)
          (@Rules.compareEq false (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (rexp ((Nat.cast P.B.b : ℝ) ^ 20))
          (w315.2.2.2 w320)))) (sumW (mulW 1844674407370955161529 (strongTest (Pack.zeroM (Pack.Env.mk
          7378697629483820649200 (Pack.up 7378697629483820649200 (Pack.up 7378697629483820649200 (Pack.up
          7378697629483820649200 (Pack.up 7378697629483820649200 (Pack.up 7378697629483820649200 (Pack.up
          7378697629483820649200 (Pack.up 7378697629483820649200 1))))))) w259)) w327 w169)) (strongTest (sM 100
          (minusW w308)) (sP 70 w327) w179))) (sumW (sumW (mulW 99 (testEq (minusW w313) w337 w318.2)) (mulW 99
          (strongTest (sM 18446744073709551616 (minusW (step w313))) w337 (@strongRealTermnotLe ((Nat.cast P.B.b
          : ℝ) ^ 20) w341 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 20) w341) w69 (@RealTerm.add w345
          (@RealTerm.scale 64 w80)) (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 20) 1
          (w213.1 w222)) (strongEndLT (aP (plusW (step w396)) (sP 64 (plusW w396))) (minusW (start w360)) 9
          (sumW (sumW (mulW 9 (testLE (minusW (step w396)) (Pack.zeroP w394) (@RealTerm.eqLe w345 @RealTerm.zero
          (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW w396)) (sP 7 (plusW w413))
          (strongEndLT (sP 10 (plusW w432)) (sM 7 (minusW (step w432))) 9 (strongTest (sM 100 (minusW w432)) (sP
          70 (plusW (step w432))) w179) rfl)))) (sumW (mulW 9 (testLE (sM 20000 (minusW w413)) (plusW (start
          w360)) w495)) (mulW 199551 (strongTest (Pack.zeroM w394) (plusW w413) w169)))) rfl)))))) (sumW (mulW
          99 (strongTest (minusW w304) (aP (plusW (start w259)) (sP 1 (plusW w308))) (@strongRulescompareLt
          false false false 0 1 (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20))
          0) (@strongchainSW @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^
          20)⌉₊) w318.1 w515.1) (strongEndLT (plusW (step w538)) (sM 2 (minusW w538)) 0 (sumW (strongTest
          (minusW (step w538)) (aP (plusW w538) (plusW w547)) w515.2.1) (testLE (minusW w547) (plusW w538)
          (endLE (plusW w573) (minusW (start w559)) 0 (sumW (strongTest (sM 85830625394688 (minusW w573)) (plusW
          (start w559)) (@strongchainSW (@RealTerm.scale 85830625394688 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 20))
          (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (strongEndLT (sP 85830625394688 (plusW w612)) (minusW w610)
          0 (sumW (mulW 65535 (strongTest (sM 1309671424 (minusW w612)) (plusW (step w610)) (@strongchainSW
          (@RealTerm.scale 1309671424 1) ((Nat.cast P.B.b : ℝ) ^ 20) w251 (strongEndLT (sP 1309671424 (plusW
          w646)) (minusW (step w644)) 0 (sumW (mulW 65535 (testLE (sM 20000 (minusW w646)) (plusW w644) w495))
          (strongTest (sM 65536 (minusW w644)) (aP (plusW (step w644)) (sP 1048576 (plusW w646)))
          (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 20)).2).1 ((@strongRulespowEvenRules ((Nat.cast
          P.B.b : ℝ)) 20 (@Rules.powEven 10)).1)))) rfl) (@RealTerm.eqGe w251 ((Nat.cast P.B.b : ℝ) ^ 20)
          w318.2)))) (strongTest (sM 65536 (minusW (step w610))) (aP (plusW w610) (sP 1048576 (plusW w612)))
          (((@strongRuleslog_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 20))).2).1 w320))) rfl) w315.1)) (mulW
          85830625394686 (strongTest (Pack.zeroM (Pack.Env.mk 343322501578756 (Pack.up 343322501578756 (Pack.up
          343322501578756 1)) w559)) (plusW w573) w169))) rfl))) rfl)))) (mulW 99 (strongTest (minusW (step
          w304)) (plusW w304) (@strongliftLt false ((Nat.cast P.B.n : ℝ)) (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊)
          (@strongRealTermnotLe (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) ((Nat.cast P.B.n : ℝ)) (@strongrevEq'
          (@RealTerm.le (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) ((Nat.cast P.B.n : ℝ))) (min (Nat.cast P.B.n : ℝ)
          ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) ((((@Rules.min_rules
          ((Nat.cast P.B.n : ℝ)) (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊)).2).2).2) (strongEndLT (plusW (step
          w732)) (minusW w732) 0 (sumW (strongTest (minusW (step w730)) (plusW w730) (@strongAsymrealNLe (rexp
          ((Nat.cast P.B.b : ℝ) ^ 20)) ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ)) hyp0))
          (sumW (testRev (minusW (step w732)) (plusW (step w730)) (@Rules.nat_min P.B.n (⌈rexp ((Nat.cast P.B.b
          : ℝ) ^ 20)⌉₊))) (testLE (minusW w730) (plusW w732) w515.1))) rfl))) (@strongchainWS @RealTerm.zero
          ((Nat.cast 0 : ℝ)) ((Nat.cast P.B.n : ℝ)) (@RealTerm.eqGe ((Nat.cast 0 : ℝ)) @RealTerm.zero
          (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1 (@Rules.Scale.nat 0))) ((@strongAsymnatLt 0
          P.B.n (pop P)).1)))))))) rfl)))))))) rfl)) (Classical.byContradiction (fun hyp0 =>
      let w59 := @Rules.L false (rexp 1000);
      let w60 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w69 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 20);
      let w80 := @Rules.L false 2;
      let w156 := @strongRulesexp_false 1000;
      let w158 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w156.1;
      let w169 := @strongRulesone_rule;
      let w179 := @strongRuleslog_two_false.2;
      let w200 := @RealTerm.scale 1000 1;
      let w205 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w213 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 20 rfl).2;
      let w222 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w156.1 P.large;
      let w318 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 20);
      let w341 := @RealTerm.scale 18446744073709551616 1;
      let w345 := @Rules.L false 1;
      let w360 := stack w69 (stack w80 (stack w345 (stack 1 (@Pack.Slots.nil 802640))));
      let w394 := Pack.Env.mk 802640 (Pack.up 802640 (Pack.up 802640 (Pack.up 802640 (Pack.up 802640 1)))) w360;
      let w396 := step (start w360);
      let w413 := step (step w396);
      let w432 := start (stack w80 (stack 1 (@Pack.Slots.nil 680)));
      let w475 := start (stack w60 (stack w69 (stack 1 (@Pack.Slots.nil 80084))));
      let w477 := step (step w475);
      let w487 := @chainWW w200 w59 w60 (@chainWW w200 1000 w59 (@RealTerm.eqGe 1000 w200 w205) (@RealTerm.eqGe
          w59 1000 w156.2)) w158;
      let w538 := start (stack (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (stack (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^
          20)⌉₊) (stack 1 (@Pack.Slots.nil 16))));
      let w547 := step (step w538);
      let w551 := ((@strongRulesnat_ceil (rexp ((Nat.cast P.B.b : ℝ) ^ 20))).2).1;
      let w744 := @Rules.nat_min P.B.n (⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊);
      let w788 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 21);
      let w796 := stack 1000 (stack w59 (stack w60 (stack w69 (stack w80 (stack w788 (stack 1 (@Pack.Slots.nil
          410400)))))));
      let w844 := step (start w796);
      let w847 := plusW (step w844);
      let w851 := step (step w844);
      let w853 := step (step w851);
      let w855 := plusW (step w853);
      let w878 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 21 rfl;
      let w907 := @Rules.L false ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ));
      let w908 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 21));
      let w919 := stack (@Rules.L false (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊)) (stack (@Rules.L false (min
          (Nat.cast P.B.n : ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊)) (stack w907 (stack ((Nat.cast P.B.b : ℝ) ^
          20) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 20))) (stack w80 (stack ((Nat.cast P.B.b : ℝ)
          ^ 21) (stack (@Rules.L false (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0)) (stack 1 (stack w908
          (@Pack.Slots.nil 7378697629483820650400))))))))));
      let w975 := step (start w919);
      let w977 := step (step w975);
      let w979 := step (step w977);
      let w985 := step (step w979);
      let w992 := plusW (step w985);
      let w1001 := step (step w985);
      let w1003 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 21);
      let w1021 := @strongAsymrealNLe ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ)) (rexp
          ((Nat.cast P.B.b : ℝ) ^ 21)) hyp0;
      let w1023 := @strongliftLt false (rexp ((Nat.cast P.B.b : ℝ) ^ 21)) ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast
          P.B.b : ℝ) ^ 20)⌉₊) : ℝ)) w1021 w1003.1;
      let w1029 := ((@Rules.min_rules ((Nat.cast P.B.n : ℝ)) (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊)).2).1;
      let w1032 := @RealTerm.eqLe ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ)) (min
          (Nat.cast P.B.n : ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) w744;
      let w1033 := @strongchainSW @RealTerm.zero ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) :
          ℝ)) (min (Nat.cast P.B.n : ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (@strongchainWS @RealTerm.zero
          (rexp ((Nat.cast P.B.b : ℝ) ^ 21)) ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ))
          (@strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 21)) w1003.1) w1021) w1032;
      let w1052 := stack (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (stack 1 (@Pack.Slots.nil 360502370762752));
      let w1066 := step (start w1052);
      let w1096 := start (stack (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (stack (↑⌈rexp ((Nat.cast P.B.b : ℝ)
          ^ 20)⌉₊) (stack 1 (@Pack.Slots.nil 360502370762760))));
      let w1098 := step (step w1096);
      let w1102 := @RealTerm.scale 90125592690688 1;
      let w1131 := start (stack w907 (stack ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ))
          (stack 1 (@Pack.Slots.nil 360502375219204))));
      let w1133 := step (step w1131);
      let w1137 := @RealTerm.scale 1375207424 1;
      let w1166 := start (stack w788 (stack ((Nat.cast P.B.b : ℝ) ^ 21) (stack 1 (@Pack.Slots.nil
          5505286148))));
      let w1168 := step (step w1166);
      let w1199 := start (stack w60 (stack w788 (stack 1 (@Pack.Slots.nil 84088))));
      let w1201 := step (step w1199);
      endW (sumW (sumW (sumW (mulW 99 (testLE (minusW w844) w847 w158)) (mulW 99929 (strongTest (Pack.zeroM
          (Pack.Env.mk 410400 (Pack.up 410400 (Pack.up 410400 (Pack.up 410400 (Pack.up 410400 (Pack.up 410400
          (Pack.up 410400 (Pack.up 410400 1))))))) w796)) w855 w169))) (sumW (strongTest (sM 100 (minusW (step
          w851))) (sP 70 w855) w179) (mulW 99 (testRev (minusW (start w796)) (plusW w844) w156.2)))) (sumW (sumW
          (mulW 99 (testRev (sM 1000 (minusW (step w853))) (plusW (start w796)) w205)) (mulW 99 (testRev (sM 21
          (minusW (step w844))) (plusW w853) w878.2.2.1))) (sumW (mulW 99 (testEq (minusW w851) (sP 20 w847)
          w213.2.1)) (mulW 99 (testLE (minusW w853) (aP (plusW w851) (sP 1 (plusW (step w851))))
          (@strongRulescompareLe false false false 0 1 ((Nat.cast P.B.b : ℝ) ^ 21) ((Nat.cast P.B.b : ℝ) ^ 20)
          (w878.2.1 w222) (endLE (plusW (step w979)) (sM 2 (minusW w977)) 99 (sumW (sumW (sumW (mulW 99 (testEq
          (minusW w985) (plusW (step w977)) (@Rules.compareEq false (max (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0)
          (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) ((((@Rules.max_rules (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) 0).2).2).2
          (@strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 20)) w318.1))))) (mulW
          1844674407370955161529 (strongTest (Pack.zeroM (Pack.Env.mk 7378697629483820650400 (Pack.up
          7378697629483820650400 (Pack.up 7378697629483820650400 (Pack.up 7378697629483820650400 (Pack.up
          7378697629483820650400 (Pack.up 7378697629483820650400 (Pack.up 7378697629483820650400 (Pack.up
          7378697629483820650400 (Pack.up 7378697629483820650400 (Pack.up 7378697629483820650400 (Pack.up
          7378697629483820650400 1)))))))))) w919)) w992 w169))) (sumW (strongTest (sM 100 (minusW w979)) (sP 70
          w992) w179) (sumW (mulW 99 (testRev (minusW (step w979)) (plusW w1001) w1003.2)) (mulW 99 (testEq
          (minusW (step w975)) (plusW w975) (@Rules.compareEq false ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b
          : ℝ) ^ 20)⌉₊) : ℝ)) (min (Nat.cast P.B.n : ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) w744)))))) (sumW
          (sumW (mulW 99 (testEq (minusW (step w977)) (plusW w977) w318.2)) (mulW 99 (strongTest (minusW w1001)
          (plusW (step w975)) w1023))) (sumW (mulW 99 (testLE (minusW w975) (plusW (start w919)) (@strongliftLe
          false (min (Nat.cast P.B.n : ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^
          20)⌉₊) w1029 w1033))) (sumW (mulW 99 (strongTest (sM 18446744073709551616 (minusW (step w985))) (plusW
          w977) (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 20) w341 (@strongrevLe (@RealTerm.le ((Nat.cast
          P.B.b : ℝ) ^ 20) w341) w69 (@RealTerm.add w345 (@RealTerm.scale 64 w80)) (@strongRulescompareLe false
          false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 20) 1 (w213.1 w222)) (strongEndLT (aP (plusW (step w396)) (sP
          64 (plusW w396))) (minusW (start w360)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step w396)) (Pack.zeroP
          w394) (@RealTerm.eqLe w345 @RealTerm.zero (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10
          (minusW w396)) (sP 7 (plusW w413)) (strongEndLT (sP 10 (plusW w432)) (sM 7 (minusW (step w432))) 9
          (strongTest (sM 100 (minusW w432)) (sP 70 (plusW (step w432))) w179) rfl)))) (sumW (mulW 9 (testLE (sM
          20000 (minusW w413)) (plusW (start w360)) (endLE (sP 20000 (plusW w477)) (minusW (step w475)) 0 (sumW
          (mulW 19 (testLE (sM 1000 (minusW w477)) (plusW w475) w487)) (testRev (sM 20 (minusW w475)) (plusW
          (step w475)) w213.2.1)) rfl))) (mulW 199551 (strongTest (Pack.zeroM w394) (plusW w413) w169))))
          rfl))))) (mulW 99 (strongTest (minusW (start w919)) (aP (plusW w985) (sP 1 (plusW w979)))
          (@strongRulescompareLt false false false 0 1 (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (max (rexp
          ((Nat.cast P.B.b : ℝ) ^ 20)) 0) (@strongchainSW @RealTerm.zero (min (Nat.cast P.B.n : ℝ) ↑⌈rexp
          ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) w1033 w1029) (strongEndLT (plusW
          (step w538)) (sM 2 (minusW w538)) 0 (sumW (strongTest (minusW (step w538)) (aP (plusW w538) (plusW
          w547)) w551) (testLE (minusW w547) (plusW w538) (endLE (plusW w1066) (minusW (start w1052)) 0 (sumW
          (strongTest (sM 90125592690687 (minusW w1066)) (plusW (start w1052)) (strongEndLT (sP 90125592690687
          (plusW w1098)) (minusW w1096) 0 (sumW (strongTest (sM 90125592690688 (minusW w1098)) (plusW (step
          w1096)) (@strongchainSW w1102 (min (Nat.cast P.B.n : ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (↑⌈rexp
          ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (@strongchainSW w1102 ((Nat.cast (min P.B.n ⌈rexp ((Nat.cast P.B.b : ℝ)
          ^ 20)⌉₊) : ℝ)) (min (Nat.cast P.B.n : ℝ) ↑⌈rexp ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) (strongEndLT (sP
          90125592690688 (plusW w1133)) (minusW (step w1131)) 0 (sumW (mulW 65535 (strongTest (sM 1375207424
          (minusW w1133)) (plusW w1131) (@strongchainSW w1137 w908 w907 (@strongchainSW w1137 ((Nat.cast P.B.b :
          ℝ) ^ 21) w908 (strongEndLT (sP 1375207424 (plusW w1168)) (minusW (step w1166)) 0 (sumW (mulW 65535
          (testLE (sM 21000 (minusW w1168)) (plusW w1166) (endLE (sP 21000 (plusW w1201)) (minusW (step w1199))
          0 (sumW (mulW 20 (testLE (sM 1000 (minusW w1201)) (plusW w1199) w487)) (testRev (sM 21 (minusW w1199))
          (plusW (step w1199)) w878.2.2.1)) rfl))) (strongTest (sM 65536 (minusW w1166)) (aP (plusW (step
          w1166)) (sP 1048576 (plusW w1168))) (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 21)).2).1
          (w878.1 ((@strongRulesnat_rules P.B.b).1))))) rfl) (@RealTerm.eqGe w908 ((Nat.cast P.B.b : ℝ) ^ 21)
          w1003.2)) (@strongRealTermweaken w908 w907 w1023)))) (strongTest (sM 65536 (minusW w1131)) (aP (plusW
          (step w1131)) (sP 1048576 (plusW w1133))) (((@strongRuleslog_rules false ((Nat.cast (min P.B.n ⌈rexp
          ((Nat.cast P.B.b : ℝ) ^ 20)⌉₊) : ℝ))).2).1 ((@strongRulesnat_rules (min P.B.n ⌈rexp ((Nat.cast P.B.b :
          ℝ) ^ 20)⌉₊)).1)))) rfl) w1032) w1029)) (strongTest (minusW (step w1096)) (aP (plusW w1096) (plusW
          w1098)) w551)) rfl)) (mulW 90125592690685 (strongTest (Pack.zeroM (Pack.Env.mk 360502370762752
          (Pack.up 360502370762752 (Pack.up 360502370762752 1)) w1052)) (plusW w1066) w169))) rfl))) rfl))))))))
          rfl))))))) rfl)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma gap_tame {z : ℤ} (hz : ‖z‖ ≤ P.B.U * exp ((P.B.b : ℝ)^40)) :
    3 * |(z : ℝ)| ≤ P.dust * P.B.n := by
  rw [← Int.norm_eq_abs]
  exact (Classical.byContradiction (fun hyp0 =>
      let w55 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 40);
      let w56 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w61 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 50);
      let w74 := @Rules.L false (rexp 1000);
      let w82 := @Rules.L false 2;
      let w93 := stack w55 (stack w56 (stack w61 (stack 1000 (stack w74 (stack w82 (stack 1 (@Pack.Slots.nil
          1008000)))))));
      let w151 := step (start w93);
      let w153 := step (step w151);
      let w158 := @strongRulesexp_false 1000;
      let w160 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w158.1;
      let w165 := step (step w153);
      let w167 := plusW (step w165);
      let w168 := @strongRulesone_rule;
      let w178 := @strongRuleslog_two_false.2;
      let w195 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 50 rfl).2;
      let w200 := @RealTerm.scale 1000 1;
      let w205 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w213 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 40 rfl).2;
      let w225 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w158.1 P.large;
      let w287 := stack (@Rules.L false (‖z‖)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 30000)) (stack
          ((Nat.cast P.B.b : ℝ) ^ 40) (stack (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹)) (stack
          (@Rules.L false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.B.n : ℝ))) (stack (@Rules.L false
          ((Nat.cast P.B.n : ℝ))) (stack w56 (stack w61 (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^
          40))) (stack (@Rules.L false ((Nat.cast P.B.U : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.U : ℝ) *
          rexp ((Nat.cast P.B.b : ℝ) ^ 40))) (stack (log (Nat.cast P.B.n : ℝ) - log (Nat.cast P.B.U : ℝ)) (stack
          ((Nat.cast P.B.b : ℝ) ^ 50) (stack (@Rules.Scale.K false 3 1) (stack (rexp 1000) (stack w82 (stack
          (@Rules.L false (3 * ‖z‖)) (stack 1 (@Pack.Slots.nil 977416525158427687828215596800))))))))))))))))));
      let w413 := step (start w287);
      let w415 := step (step w413);
      let w417 := step (step w415);
      let w419 := step (step w417);
      let w421 := step (step w419);
      let w423 := step (step w421);
      let w425 := plusW (step w423);
      let w435 := step (step w423);
      let w437 := step (step w435);
      let w439 := step (step w437);
      let w485 := plusW (step w413);
      let w486 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 40);
      let w494 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 30000);
      let w506 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 30000 rfl).2;
      let w528 := @strongRulesmul_rules false ((Nat.cast P.B.U : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 40));
      let w542 := @RealTerm.eqGe ((Nat.cast 0 : ℝ)) @RealTerm.zero (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1
          false 1 (@Rules.Scale.nat 0));
      let w565 := @strongRulesmul_rules false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹) ((Nat.cast P.B.n : ℝ));
      let w583 := w565.1 (w494.2.1 (w506.1 w225)) (@strongchainWS @RealTerm.zero ((Nat.cast 0 : ℝ)) ((Nat.cast
          P.B.n : ℝ)) w542 ((@strongAsymnatLt 0 P.B.n (pop P)).1));
      let w597 := stack (3 * ‖z‖) (stack (‖z‖) (@Pack.Slots.nil 16));
      let w606 := Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 1)) w597;
      let w609 := step (start w597);
      let w624 := @strongAsymrealNLe (3 * ‖z‖) (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.B.n : ℝ)) hyp0;
      let w632 := @Rules.Scale.left 3 (‖z‖) false 3 1 (@Rules.Scale.nat 3);
      let w636 := strongEndLT (Pack.zeroP w606) (minusW w609) 2 (sumW (strongTest (Pack.zeroM w606) (plusW
          (start w597)) (@strongchainWS @RealTerm.zero (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.B.n : ℝ))
          (3 * ‖z‖) (w565.2.2.2.2.1 (w494.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 30000
          (@Rules.powEven 15000)).1)) ((@strongRulesnat_rules P.B.n).1)) w624)) (testEq (minusW (start w597))
          (sP 3 (plusW w609)) (@Rules.Scale.linear (3 * ‖z‖) (‖z‖) false 3 0 w632))) rfl;
      let w655 := @RealTerm.scale 18446744073709551616 1;
      let w660 := @Rules.L false 1;
      let w674 := stack w82 (stack w74 (stack w660 (stack 1 (@Pack.Slots.nil 42640))));
      let w707 := Pack.Env.mk 42640 (Pack.up 42640 (Pack.up 42640 (Pack.up 42640 (Pack.up 42640 1)))) w674;
      let w709 := step (start w674);
      let w726 := step (step w709);
      let w745 := start (stack w82 (stack 1 (@Pack.Slots.nil 680)));
      let w756 := strongEndLT (sP 10 (plusW w745)) (sM 7 (minusW (step w745))) 9 (strongTest (sM 100 (minusW
          w745)) (sP 70 (plusW (step w745))) w178) rfl;
      let w765 := @chainWW w200 1000 w74 (@RealTerm.eqGe 1000 w200 w205) (@RealTerm.eqGe w74 1000 w158.2);
      let w778 := @RealTerm.scale 256 (rexp 1000);
      let w794 := stack w55 (stack w74 (stack w82 (stack 1 (@Pack.Slots.nil 1600400))));
      let w826 := step (start w794);
      let w834 := step (step w826);
      let w876 := start (stack w55 (stack w56 (stack 1 (@Pack.Slots.nil 160164))));
      let w878 := step (step w876);
      endW (sumW (sumW (sumW (mulW 249 (testLE (minusW (step w153)) (plusW w151) w160)) (mulW 249859 (strongTest
          (Pack.zeroM (Pack.Env.mk 1008000 (Pack.up 1008000 (Pack.up 1008000 (Pack.up 1008000 (Pack.up 1008000
          (Pack.up 1008000 (Pack.up 1008000 (Pack.up 1008000 1))))))) w93)) w167 w168))) (sumW (mulW 1
          (strongTest (sM 100 (minusW w165)) (sP 70 w167) w178)) (mulW 249 (testRev (minusW w153) (plusW (step
          w153)) w158.2)))) (sumW (sumW (mulW 24 (testRev (sM 50 (minusW w151)) (plusW (step w151)) w195.2.1))
          (mulW 249 (testRev (sM 1000 (minusW (step w165))) (plusW w153) w205))) (sumW (mulW 24 (testEq (minusW
          (start w93)) (sP 40 (plusW w151)) w213.2.1)) (mulW 24 (testLE (minusW (step w151)) (aP (plusW (start
          w93)) (sP 8 (plusW w165))) (@strongRulescompareLe false false false 0 8 ((Nat.cast P.B.b : ℝ) ^ 50)
          ((Nat.cast P.B.b : ℝ) ^ 40) (w195.1 w225) (endLE w425 (sM 256 (minusW (step w413))) 202924 (sumW (sumW
          (sumW (sumW (mulW 1874 (strongTest (sM 65536 (minusW w419)) (aP w425 (sP 1048576 (plusW w439)))
          (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 50)).2).1 ((@strongRulespowEvenRules ((Nat.cast
          P.B.b : ℝ)) 50 (@Rules.powEven 25)).1)))) (mulW 244354131289606921935519516639 (strongTest (Pack.zeroM
          (Pack.Env.mk 977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 (Pack.up 977416525158427687828215596800 (Pack.up
          977416525158427687828215596800 1)))))))))))))))))) w287)) (plusW w439) w168))) (sumW (mulW 3247
          (strongTest (sM 100 (minusW w437)) (sP 70 (plusW w439)) w178)) (mulW 204799 (testLE (minusW (step
          w423)) (plusW w423) P.valid.U_gap)))) (sumW (sumW (mulW 122879999 (testRev (sM 50 (minusW (step
          w417))) (plusW w419) w195.2.1)) (mulW 204799 (testEq (minusW w423) (aP (plusW w417) (minusW w421))
          (@Rules.sub_rule (log (Nat.cast P.B.n : ℝ)) (log (Nat.cast P.B.U : ℝ)))))) (sumW (mulW 204799 (testEq
          (minusW (step w419)) w485 w486.2)) (mulW 204799 (testRev (nM (plusW w413)) (plusW w415) w494.1)))))
          (sumW (sumW (sumW (mulW 204799 (testEq (minusW w413) (sP 30000 (plusW (step w417))) w506.2.1)) (mulW
          799 (testLE (sM 256 (minusW w435)) (sP 406 (plusW w437)) ((@Rules.Scale.enclose false 3 256 405 406
          rfl rfl).2)))) (sumW (mulW 204799 (testEq (minusW (step w421)) (aP (plusW w421) (plusW (step w419)))
          (w528.2.2.2.2.2.2.2.2.2.2.1 (w528.1 (@strongchainWS @RealTerm.zero ((Nat.cast 0 : ℝ)) ((Nat.cast P.B.U
          : ℝ)) w542 ((@strongAsymnatLt 0 P.B.U (NeZero.pos P.B.U)).1)) w486.1)))) (mulW 204799 (testRev (aM
          (minusW w415) (minusW w417)) (plusW (step w415)) (w565.2.2.2.2.2.2.2.2.2.2.1 w583))))) (sumW (sumW
          (mulW 204799 (testLE (minusW (start w287)) (plusW (step w421)) (@strongliftLe false (‖z‖) ((Nat.cast
          P.B.U : ℝ) * rexp ((Nat.cast P.B.b : ℝ) ^ 40)) hz w636))) (mulW 204799 (strongTest (minusW (step
          w415)) (plusW (step w437)) (@strongliftLt false (((Nat.cast P.B.b : ℝ) ^ 30000)⁻¹ * (Nat.cast P.B.n :
          ℝ)) (3 * ‖z‖) w624 w583)))) (sumW (mulW 204799 (testEq (minusW (step w437)) (aP (plusW (start w287))
          (plusW w435)) ((@strongRulesScalelift false (3 * ‖z‖) (‖z‖) false 3 1 w632 rfl).1 w636))) (sumW (mulW
          13246463999 (strongTest (sM 18446744073709551616 (minusW w439)) (plusW (step w435))
          (@strongRealTermnotLe (rexp 1000) w655 (@strongrevLe (@RealTerm.le (rexp 1000) w655) w74
          (@RealTerm.add w660 (@RealTerm.scale 64 w82)) (@strongRulescompareLe false false false 0 64 (rexp
          1000) 1 w158.1) (strongEndLT (aP (plusW (step w709)) (sP 64 (plusW (start w674)))) (minusW w709) 9
          (sumW (sumW (mulW 9 (testLE (minusW (step w709)) (Pack.zeroP w707) (@RealTerm.eqLe w660 @RealTerm.zero
          (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW (start w674))) (sP 7 (plusW w726))
          w756))) (sumW (mulW 9 (testLE (sM 1000 (minusW w726)) (plusW w709) w765)) (mulW 9551 (strongTest
          (Pack.zeroM w707) (plusW w726) w168)))) rfl))))) (mulW 51743999 (strongTest (sM 256 (minusW (step
          w435))) w485 (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 40) w778 (@strongrevLe (@RealTerm.le
          ((Nat.cast P.B.b : ℝ) ^ 40) w778) w55 (@RealTerm.add w74 (@RealTerm.scale 8 w82))
          (@strongRulescompareLe false false false 0 8 ((Nat.cast P.B.b : ℝ) ^ 40) (rexp 1000) (w213.1 w225))
          (strongEndLT (aP (plusW w826) (sP 8 (plusW (step w826)))) (minusW (start w794)) 9 (sumW (sumW (mulW 9
          (testLE (minusW w826) (sP 1000 (plusW w834)) (@chainWW w74 1000 w200 (@RealTerm.eqLe w74 1000 w158.2)
          (@RealTerm.eqLe 1000 w200 w205)))) (mulW 7 (strongTest (sM 10 (minusW (step w826))) (sP 7 (plusW
          w834)) w756))) (sumW (mulW 9 (testLE (sM 40000 (minusW w834)) (plusW (start w794)) (endLE (sP 40000
          (plusW w878)) (minusW w876) 0 (sumW (mulW 39 (testLE (sM 1000 (minusW w878)) (plusW (step w876))
          (@chainWW w200 w74 w56 w765 w160))) (testRev (sM 40 (minusW (step w876))) (plusW w876) w213.2.1))
          rfl))) (mulW 389943 (strongTest (Pack.zeroM (Pack.Env.mk 1600400 (Pack.up 1600400 (Pack.up 1600400
          (Pack.up 1600400 (Pack.up 1600400 1)))) w794)) (plusW w834) w168)))) rfl)))))))))) rfl))))))) rfl))

end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part116CloseB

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
def variablesMat := (1 : Matrix P.B.Col P.B.Col _) ⊗ₖ AGL.symPoly P.s.ι P.s.d

open scoped MvPolynomialNorm

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma variablesMat_degree (i j) : (P.variablesMat i j).totalDegree ≤ P.s.d := by
  simp [variablesMat, Matrix.one_apply]
  split_ifs <;> simp [AGL.totalDegree_symPoly_le]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma variablesMat_norm (i j) : ‖P.variablesMat i j‖ ≤ exp ((P.B.b : ℝ)^3) := by
  simp [variablesMat, Matrix.one_apply]
  split
  · refine (AGL.norm_symPoly_le _ _).trans ?_
    exact (Classical.byContradiction (fun hyp0 =>
        let w59 := @Rules.L false (rexp 1000);
        let w61 := @Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1);
        let w80 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w81 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 3);
        let w93 := stack 1000 (stack w59 (stack (@Rules.L false ((Nat.cast (card P.s.ι) : ℝ))) (stack (@Rules.L
            false w61) (stack (@Rules.L false ((Nat.cast P.s.d : ℝ))) (stack (@Rules.L false ((Nat.cast P.s.d :
            ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1))) (stack (@Rules.L false 2) (stack w61 (stack
            w80 (stack w81 (stack 1 (@Pack.Slots.nil 52716758800)))))))))));
        let w175 := step (start w93);
        let w178 := step (step w175);
        let w180 := step (step w178);
        let w182 := step (step w180);
        let w184 := plusW (step w182);
        let w194 := stack ((Nat.cast (card P.s.ι) : ℝ) + 1) (stack ((Nat.cast (card P.s.ι) : ℝ)) (stack 1
            (@Pack.Slots.nil 12)));
        let w206 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w194;
        let w207 := Pack.zeroP w206;
        let w209 := step (start w194);
        let w214 := minusW (step w209);
        let w215 := plusW (start w194);
        let w217 := @Rules.L false 1;
        let w224 := minusW (start w194);
        let w225 := Pack.zeroM w206;
        let w227 := @strongRulesnat_rules (card P.s.ι);
        let w230 := plusW (step w209);
        let w231 := @strongRulesone_rule;
        let w235 := @Rules.add_rule ((Nat.cast (card P.s.ι) : ℝ)) 1;
        let w239 := strongEndLT w207 w224 0 (sumW (testLE w225 (plusW w209) w227.1) (sumW (strongTest w225 w230
            w231) (testRev (aM (minusW w209) w214) w215 w235))) rfl;
        let w245 := (@strongRulesmul_rules false ((Nat.cast P.s.d : ℝ)) w61).2;
        let w253 := @Rules.L false (((Nat.cast (card P.s.ι) : ℝ) + 1) ^ P.s.d);
        let w254 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 3));
        let w255 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 3 rfl;
        let w258 := w255.1 ((@strongRulesnat_rules P.B.b).1);
        let w259 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 3);
        let w261 := @RealTerm.eqGe w254 ((Nat.cast P.B.b : ℝ) ^ 3) w259.2;
        let w264 := @strongAsymrealNLe (((Nat.cast (card P.s.ι) : ℝ) + 1) ^ P.s.d) (rexp ((Nat.cast P.B.b : ℝ) ^
            3)) hyp0;
        let w266 := @strongliftLt false (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (((Nat.cast (card P.s.ι) : ℝ) + 1) ^
            P.s.d) w264 w259.1;
        let w270 := ((@strongRulespow_rules false ((Nat.cast (card P.s.ι) : ℝ) + 1) P.s.d).2).2;
        let w273 := @strongchainSW @RealTerm.zero w253 ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card
            P.s.ι) : ℝ) + 1)) (@strongchainWS @RealTerm.zero w254 w253 (@chainWW @RealTerm.zero ((Nat.cast P.B.b
            : ℝ) ^ 3) w254 w258 w261) w266) (@RealTerm.eqLe w253 ((Nat.cast P.s.d : ℝ) * Rules.L false
            ((Nat.cast (card P.s.ι) : ℝ) + 1)) w270.1);
        let w283 := strongEndLT w207 (minusW w209) 0 (sumW (strongTest w214 w215 (@strongRealTermnotLe
            ((Nat.cast (card P.s.ι) : ℝ) + 1) 1 (@strongrevLe (@RealTerm.le ((Nat.cast (card P.s.ι) : ℝ) + 1) 1)
            w61 w217 (@strongRulescompareLe false false false 0 0 ((Nat.cast (card P.s.ι) : ℝ) + 1) 1 w239)
            (@strongchainWS w217 @RealTerm.zero w61 (@RealTerm.eqLe w217 @RealTerm.zero (@Rules.log_one_rule
            false)) (@strongRealTermnotLe w61 @RealTerm.zero (@strongrevLe (@RealTerm.le w61 @RealTerm.zero)
            ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) @RealTerm.zero
            (w245.2.2.2.2.1 ((@strongRulesnat_rules P.s.d).1)) w273)))))) (testEq w224 (aP (plusW w209) w230)
            w235)) rfl;
        let w288 := step (step w182);
        let w290 := plusW (step w288);
        let w305 := @strongRulesexp_false 1000;
        let w309 := @RealTerm.scale 1000 1;
        let w314 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w332 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w305.1;
        let w359 := stack (((Nat.cast (card P.s.ι) : ℝ) + 1) ^ P.s.d) (stack 1 (@Pack.Slots.nil
            51264725450756));
        let w373 := step (start w359);
        let w408 := start (stack w254 (stack (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (stack 1 (@Pack.Slots.nil
            51264729907204))));
        let w410 := step (step w408);
        let w443 := start (stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack w81 (stack 1 (@Pack.Slots.nil 786694148))));
        let w445 := step (step w443);
        let w476 := start (stack w80 (stack w81 (stack 1 (@Pack.Slots.nil 12016))));
        let w478 := step (step w476);
        let w539 := @strongRealTermnotLe ((Nat.cast P.s.d : ℝ)) @RealTerm.zero (@strongrevEq (@RealTerm.le
            ((Nat.cast P.s.d : ℝ)) @RealTerm.zero) (((Nat.cast (card P.s.ι) : ℝ) + 1) ^ P.s.d) 1 w270.2.1
            (strongEndLT (plusW w373) (minusW (start w359)) 0 (sumW (strongTest (sM 12816181362688 (minusW
            w373)) (plusW (start w359)) (@strongchainSW (@RealTerm.scale 12816181362688 1) (rexp ((Nat.cast
            P.B.b : ℝ) ^ 3)) (((Nat.cast (card P.s.ι) : ℝ) + 1) ^ P.s.d) (strongEndLT (sP 12816181362688 (plusW
            w410)) (minusW (step w408)) 0 (sumW (mulW 65535 (strongTest (sM 195559424 (minusW w410)) (plusW
            w408) (@strongchainSW (@RealTerm.scale 195559424 1) ((Nat.cast P.B.b : ℝ) ^ 3) w254 (strongEndLT (sP
            195559424 (plusW w445)) (minusW w443) 0 (sumW (mulW 65535 (testLE (sM 3000 (minusW w445)) (plusW
            (step w443)) (endLE (sP 3000 (plusW w478)) (minusW (step w476)) 0 (sumW (mulW 2 (testLE (sM 1000
            (minusW w478)) (plusW w476) (@chainWW w309 w59 w80 (@chainWW w309 1000 w59 (@RealTerm.eqGe 1000 w309
            w314) (@RealTerm.eqGe w59 1000 w305.2)) w332))) (testRev (sM 3 (minusW w476)) (plusW (step w476))
            w255.2.2.1)) rfl))) (strongTest (sM 65536 (minusW (step w443))) (aP (plusW w443) (sP 1048576 (plusW
            w445))) (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 3)).2).1 w258))) rfl) w261)))
            (strongTest (sM 65536 (minusW w408)) (aP (plusW (step w408)) (sP 1048576 (plusW w410)))
            (((@strongRuleslog_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 3))).2).1 (@strongRealTermweaken
            @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) w259.1)))) rfl) (@strongRealTermweaken (rexp
            ((Nat.cast P.B.b : ℝ) ^ 3)) (((Nat.cast (card P.s.ι) : ℝ) + 1) ^ P.s.d) w264))) (mulW 12816181362686
            (strongTest (Pack.zeroM (Pack.Env.mk 51264725450756 (Pack.up 51264725450756 (Pack.up 51264725450756
            1)) w359)) (plusW w373) w231))) rfl));
        let w573 := @Pack.Slots.nil 16;
        let w589 := start (stack ((Nat.cast (card P.s.ι) : ℝ) + 1) (stack ((Nat.cast (card P.s.ι) : ℝ)) (stack 1
            w573)));
        let w596 := plusW (step w589);
        let w597 := step (step w589);
        let w631 := start (stack w253 (stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack w254 (stack ((Nat.cast P.s.d : ℝ)
            * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) w573))));
        let w634 := step (step w631);
        endW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step w175)) w184 (@strongliftLe false ((Nat.cast (card
            P.s.ι) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.s.ι) P.B.b (cardInputs P)) w283))) (sumW
            (mulW 13002242329 (strongTest (Pack.zeroM (Pack.Env.mk 52716758800 (Pack.up 52716758800 (Pack.up
            52716758800 (Pack.up 52716758800 (Pack.up 52716758800 (Pack.up 52716758800 (Pack.up 52716758800
            (Pack.up 52716758800 (Pack.up 52716758800 (Pack.up 52716758800 (Pack.up 52716758800 (Pack.up
            52716758800 1))))))))))) w93)) w290 w231)) (strongTest (sM 100 (minusW (step w180))) (sP 70 w290)
            @strongRuleslog_two_false.2))) (sumW (mulW 13107099 (testRev (minusW (start w93)) (plusW w175)
            w305.2)) (sumW (mulW 13107099 (testRev (sM 1000 (minusW (step w288))) (plusW (start w93)) w314))
            (mulW 6553599 (testRev (sM 3 (minusW (step w182))) (plusW w288) w255.2.2.1))))) (sumW (sumW (mulW
            13107099 (testLE (minusW w175) w184 w332)) (sumW (mulW 6553599 (testEq (minusW w180) (aP (plusW
            (step w178)) (plusW w178)) (w245.2.2.2.2.2.2.2.2.2.1 w273))) (mulW 6553599 (testLE (minusW (step
            w178)) w184 (@strongliftLe false ((Nat.cast P.s.d : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe P.s.d
            P.B.b P.s.d_le) w539))))) (sumW (mulW 99 (strongTest (sM 65536 (minusW w178)) (aP (plusW w182) (sP
            1048576 w290)) (((@strongRuleslog_rules false w61).2).1 (@strongRealTermnotLt w61 @RealTerm.zero
            (@strongrevLt (@StrongLT w61 @RealTerm.zero) ((Nat.cast P.s.d : ℝ) * Rules.L false ((Nat.cast (card
            P.s.ι) : ℝ) + 1)) @RealTerm.zero (w245.1 w539) (@strongRealTermweaken @RealTerm.zero ((Nat.cast
            P.s.d : ℝ) * Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) w273)))))) (sumW (mulW 99 (testLE
            (minusW w182) (aP (plusW (step w175)) (sP 1 (plusW (step w180)))) (@strongRulescompareLe false false
            false 0 1 ((Nat.cast (card P.s.ι) : ℝ) + 1) ((Nat.cast (card P.s.ι) : ℝ)) w239 (endLE (plusW w589)
            (sM 2 (minusW (step w589))) 0 (sumW (testEq (minusW w589) (aP w596 (plusW w597)) w235) (testLE
            (minusW w597) w596 (w227.2 w283))) rfl)))) (mulW 6553599 (testLE (minusW w288) (plusW w180)
            (@strongRulescompareLe false false false 0 0 ((Nat.cast P.B.b : ℝ) ^ 3) ((Nat.cast P.s.d : ℝ) *
            Rules.L false ((Nat.cast (card P.s.ι) : ℝ) + 1)) (w255.2.1 (@strongchainSW @RealTerm.zero (rexp
            1000) ((Nat.cast P.B.b : ℝ)) w305.1 P.large)) (endLE (plusW (step w631)) (minusW (step w634)) 0
            (sumW (testRev (minusW (step w631)) (plusW w634) w259.2) (sumW (testEq (minusW w631) (plusW (step
            w634)) w270.1) (strongTest (minusW w634) (plusW w631) w266))) rfl)))))))) rfl))
  · rw [norm_zero]; exact exp_nonneg _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma complexity : SmallRep P.repCost P.rep := by
  constructor
  · rw [← Nat.card_eq_fintype_card, ← logCard_le_iff_le_exp]
    exact (Classical.byContradiction (fun hyp0 =>
        let w36 := @Rules.L false (rexp 1000);
        let w49 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w54 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 105);
        let w55 := @Rules.L false ((Nat.cast P.repCost : ℝ));
        let w69 := stack 1000 (stack w36 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10610)) (stack w49
            (stack w54 (stack w55 (stack ((Nat.cast P.B.b : ℝ) ^ 105) (stack (@Rules.L false (logCard P.L.Leaf))
            (stack 1 (@Pack.Slots.nil 27565432640)))))))));
        let w130 := step (start w69);
        let w132 := step (step w130);
        let w134 := step (step w132);
        let w136 := step (step w134);
        let w142 := (@strongRulesnat_rules P.repCost).1;
        let w144 := @strongAsymrealNLe (logCard P.L.Leaf) ((Nat.cast P.repCost : ℝ)) hyp0;
        let w150 := plusW (step w136);
        let w151 := @strongRulesone_rule;
        let w165 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 105 rfl;
        let w185 := @strongRulesexp_false 1000;
        let w189 := @RealTerm.scale 1000 1;
        let w194 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w201 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w185.1;
        let w217 := ((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 105)).2).1 (w165.1
            ((@strongRulesnat_rules P.B.b).1));
        let w226 := stack ((Nat.cast P.repCost : ℝ)) (stack 1 (@Pack.Slots.nil 1803611382218756));
        let w239 := Pack.Env.mk 1803611382218756 (Pack.up 1803611382218756 (Pack.up 1803611382218756 1)) w226;
        let w244 := step (start w226);
        let w273 := start (stack w55 (stack ((Nat.cast P.repCost : ℝ)) (stack 1 (@Pack.Slots.nil
            1803611386675204))));
        let w275 := step (step w273);
        let w308 := start (stack w54 (stack ((Nat.cast P.B.b : ℝ) ^ 105) (stack 1 (@Pack.Slots.nil
            27525382148))));
        let w310 := step (step w308);
        let w342 := start (stack w49 (stack w54 (stack 1 (@Pack.Slots.nil 420424))));
        let w344 := step (step w342);
        endW (sumW (sumW (sumW (testLE (minusW w136) (plusW (step w130)) (@strongliftLe false (logCard P.L.Leaf)
            ((Nat.cast P.B.b : ℝ) ^ 10610) (leaf_log P) (@strongchainWS @RealTerm.zero ((Nat.cast P.repCost :
            ℝ)) (logCard P.L.Leaf) w142 w144))) (mulW 6869621423 (strongTest (Pack.zeroM (Pack.Env.mk
            27565432640 (Pack.up 27565432640 (Pack.up 27565432640 (Pack.up 27565432640 (Pack.up 27565432640
            (Pack.up 27565432640 (Pack.up 27565432640 (Pack.up 27565432640 (Pack.up 27565432640 (Pack.up
            27565432640 1))))))))) w69)) w150 w151))) (sumW (testLE (minusW (step w134)) (plusW w134) (rep_lower
            P)) (sumW (mulW 65535 (testRev (sM 105 (minusW w132)) (plusW (step w132)) w165.2.2.1)) (testEq
            (minusW (step w130)) (sP 10610 (plusW w132)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ))
            10610 rfl).2).2).1))))) (sumW (sumW (mulW 6870669 (testRev (minusW (start w69)) (plusW w130)
            w185.2)) (mulW 6870669 (testRev (sM 1000 (minusW (step w136))) (plusW (start w69)) w194))) (sumW
            (mulW 6870669 (testLE (minusW w130) (plusW w132) w201)) (sumW (strongTest (sM 65536 (minusW (step
            w132))) (aP (plusW (step w134)) (sP 1048576 w150)) w217) (strongTest (minusW w134) (plusW w136)
            (@strongliftLt false ((Nat.cast P.repCost : ℝ)) (logCard P.L.Leaf) w144 (strongEndLT (Pack.zeroP
            w239) (minusW (start w226)) 0 (sumW (strongTest (sM 450902845554688 (minusW w244)) (plusW (start
            w226)) (strongEndLT (sP 450902845554688 (plusW w275)) (minusW (step w273)) 0 (sumW (mulW 65535
            (strongTest (sM 6880231424 (minusW w275)) (plusW w273) (@strongchainSW (@RealTerm.scale 6880231424
            1) ((Nat.cast P.B.b : ℝ) ^ 105) w55 (strongEndLT (sP 6880231424 (plusW w310)) (minusW (step w308)) 0
            (sumW (mulW 65535 (testLE (sM 105000 (minusW w310)) (plusW w308) (endLE (sP 105000 (plusW w344))
            (minusW (step w342)) 0 (sumW (mulW 104 (testLE (sM 1000 (minusW w344)) (plusW w342) (@chainWW w189
            w36 w49 (@chainWW w189 1000 w36 (@RealTerm.eqGe 1000 w189 w194) (@RealTerm.eqGe w36 1000 w185.2))
            w201))) (testRev (sM 105 (minusW w342)) (plusW (step w342)) w165.2.2.1)) rfl))) (strongTest (sM
            65536 (minusW w308)) (aP (plusW (step w308)) (sP 1048576 (plusW w310))) w217)) rfl) (rep_lower P))))
            (strongTest (sM 65536 (minusW w273)) (aP (plusW (step w273)) (sP 1048576 (plusW w275)))
            (((@strongRuleslog_rules false ((Nat.cast P.repCost : ℝ))).2).1 w142))) rfl)) (mulW 450902845554687
            (strongTest (Pack.zeroM w239) (plusW w244) w151))) rfl))))))) rfl))
  intro i j
  refine ⟨P.L.book.H P.variablesMat i j, ?_, ?_, fun g => ?_⟩
  · refine (P.L.book.totalDegree_H_le P.variablesMat_degree i j).trans ?_
    change P.degree * _ ≤ _
    exact (Classical.byContradiction (fun hyp0 =>
        let w39 := @Rules.L false ((Nat.cast P.repCost : ℝ));
        let w48 := @Rules.L false ((Nat.cast P.degree : ℝ) + 1);
        let w60 := @Rules.L false 2;
        let w73 := @Rules.L false (rexp 1000);
        let w78 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 105);
        let w79 := @Rules.L false ((Nat.cast P.B.b : ℝ));
        let w89 := stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 104)) (stack (@Rules.L false w39) (stack
            (@Rules.L false w48) (stack w60 (stack 1000 (stack w73 (stack w78 (stack w79 (stack 1
            (@Pack.Slots.nil 444800)))))))));
        let w152 := step (start w89);
        let w154 := step (step w152);
        let w156 := step (step w154);
        let w159 := step (step w156);
        let w162 := @strongRulesexp_false 1000;
        let w164 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w162.1;
        let w170 := plusW (step w159);
        let w171 := @strongRulesone_rule;
        let w180 := @strongRuleslog_two_false;
        let w198 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 105 rfl;
        let w212 := @RealTerm.scale 1000 1;
        let w217 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
        let w225 := w198.2.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w162.1 P.large);
        let w236 := @Rules.L false 1;
        let w237 := @Pack.Slots.nil 12;
        let w240 := stack w48 (stack w60 (stack w236 w237));
        let w254 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w240;
        let w258 := Pack.zeroM w254;
        let w259 := step (start w240);
        let w262 := @Rules.log_one_rule false;
        let w271 := stack w60 (stack 1 (@Pack.Slots.nil 676));
        let w285 := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) w271;
        let w290 := step (start w271);
        let w333 := start (stack ((Nat.cast P.degree : ℝ)) (stack ((Nat.cast P.degree : ℝ) + 1) (stack 1
            (@Pack.Slots.nil 16))));
        let w335 := step (step w333);
        let w341 := @strongRulesnat_rules P.degree;
        let w342 := @RealTerm.le ((Nat.cast P.degree : ℝ)) @RealTerm.zero;
        let w354 := (((((@strongRulesmul_rules false ((Nat.cast P.degree : ℝ)) ((Nat.cast P.s.d :
            ℝ))).2).2).2).2).2;
        let w362 := (@strongRulesnat_rules P.repCost).1;
        let w365 := (@strongAsymnatNLe (P.degree * P.s.d) P.repCost hyp0).1;
        let w367 := @Rules.nat_mul P.degree P.s.d;
        let w369 := @strongchainSW @RealTerm.zero ((Nat.cast (P.degree * P.s.d) : ℝ)) ((Nat.cast P.degree : ℝ) *
            (Nat.cast P.s.d : ℝ)) (@strongchainWS @RealTerm.zero ((Nat.cast P.repCost : ℝ)) ((Nat.cast (P.degree
            * P.s.d) : ℝ)) w362 w365) (@RealTerm.eqLe ((Nat.cast (P.degree * P.s.d) : ℝ)) ((Nat.cast P.degree :
            ℝ) * (Nat.cast P.s.d : ℝ)) w367);
        let w371 := @strongRealTermnotLe ((Nat.cast P.degree : ℝ)) @RealTerm.zero (@strongrevLe w342 ((Nat.cast
            P.degree : ℝ) * (Nat.cast P.s.d : ℝ)) @RealTerm.zero (@skipGuard w342 (@RealTerm.le @RealTerm.zero
            ((Nat.cast P.s.d : ℝ))) (@RealTerm.le ((Nat.cast P.degree : ℝ) * (Nat.cast P.s.d : ℝ))
            @RealTerm.zero) w354.2.1 ((@strongRulesnat_rules P.s.d).1)) w369);
        let w378 := @Rules.add_rule ((Nat.cast P.degree : ℝ)) 1;
        let w422 := stack (@Rules.L false ((Nat.cast (P.degree * P.s.d) : ℝ))) (stack w39 (stack ((Nat.cast
            P.B.b : ℝ) ^ 105) (stack (@Rules.L false ((Nat.cast P.s.d : ℝ))) (stack (@Rules.L false ((Nat.cast
            P.degree : ℝ))) (stack (@Rules.L false ((Nat.cast P.degree : ℝ) * (Nat.cast P.s.d : ℝ))) (stack w48
            (stack w78 (stack 1 (stack w79 (@Pack.Slots.nil 253874348332095832056791040))))))))));
        let w493 := step (start w422);
        let w497 := step (step w493);
        let w499 := step (step w497);
        let w504 := step (step w499);
        let w506 := plusW (step w504);
        let w513 := step (step w504);
        let w529 := plusW (step w493);
        let w537 := ((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 105)).2).1 (w198.1
            ((@strongRulesnat_rules P.B.b).1));
        let w574 := stack ((Nat.cast P.repCost : ℝ)) (stack 1 (@Pack.Slots.nil 1803611382218756));
        let w587 := Pack.Env.mk 1803611382218756 (Pack.up 1803611382218756 (Pack.up 1803611382218756 1)) w574;
        let w592 := step (start w574);
        let w621 := start (stack w39 (stack ((Nat.cast P.repCost : ℝ)) (stack 1 (@Pack.Slots.nil
            1803611386675204))));
        let w623 := step (step w621);
        let w656 := start (stack ((Nat.cast P.B.b : ℝ) ^ 105) (stack w78 (stack 1 (@Pack.Slots.nil
            27525382148))));
        let w658 := step (step w656);
        let w689 := start (stack w78 (stack w79 (stack 1 (@Pack.Slots.nil 420424))));
        let w691 := step (step w689);
        let w709 := endLE (sP 105000 (plusW w691)) (minusW w689) 0 (sumW (mulW 104 (testLE (sM 1000 (minusW
            w691)) (plusW (step w689)) (@chainWW w212 w73 w79 (@chainWW w212 1000 w73 (@RealTerm.eqGe 1000 w212
            w217) (@RealTerm.eqGe w73 1000 w162.2)) w164))) (testRev (sM 105 (minusW (step w689))) (plusW w689)
            w198.2.2.1)) rfl;
        let w746 := @RealTerm.scale 18446744073709551616 1;
        let w763 := stack w60 (stack w236 (stack w78 (stack 1 (@Pack.Slots.nil 4202640))));
        let w796 := Pack.Env.mk 4202640 (Pack.up 4202640 (Pack.up 4202640 (Pack.up 4202640 (Pack.up 4202640
            1)))) w763;
        let w798 := step (start w763);
        let w814 := step (step w798);
        let w833 := start (stack w60 (stack 1 (@Pack.Slots.nil 680)));
        let w867 := stack ((Nat.cast P.degree : ℝ)) (stack ((Nat.cast P.degree : ℝ) + 1) (stack 1 w237));
        let w873 := step (start w867);
        endW (sumW (sumW (sumW (mulW 99 (testLE (minusW w156) (plusW w159) w164)) (mulW 99929 (strongTest
            (Pack.zeroM (Pack.Env.mk 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800
            (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 1))))))))) w89))
            w170 w171))) (sumW (strongTest (sM 100 (minusW w154)) (sP 70 w170) w180.2) (sumW (mulW 99 (testEq
            (minusW (start w89)) (sP 104 (plusW w159)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 104
            rfl).2).2).1))) (mulW 99 (testRev (sM 105 (minusW w159)) (plusW (step w156)) w198.2.2.1))))) (sumW
            (sumW (mulW 99 (testRev (minusW (step w154)) (plusW w156) w162.2)) (mulW 99 (testRev (sM 1000
            (minusW (step w159))) (plusW (step w154)) w217))) (sumW (mulW 99 (testLE (minusW (step w156)) (plusW
            w152) (@strongliftLe false ((Nat.cast P.B.b : ℝ) ^ 105) w39 (rep_lower P) w225))) (sumW (mulW 99
            (testLE (minusW (step w152)) (plusW (start w89)) (@strongliftLe false w48 ((Nat.cast P.B.b : ℝ) ^
            104) (degree_log P) (strongEndLT (Pack.zeroP w254) (minusW (start w240)) 0 (sumW (testLE w258 (plusW
            (step w259)) (@RealTerm.eqGe w236 @RealTerm.zero w262)) (sumW (strongTest w258 (plusW w259)
            (strongEndLT (Pack.zeroP w285) (minusW (start w271)) 99 (sumW (mulW 68 (testLE (Pack.zeroM w285)
            (plusW w290) (@strongRealTermweaken @RealTerm.zero 1 w171))) (strongTest (sM 69 (minusW w290)) (sP
            100 (plusW (start w271))) w180.1)) rfl)) (testLE (aM (minusW (step w259)) (sM 1 (minusW w259)))
            (plusW (start w240)) (@strongRulescompareLe false false false 1 0 1 ((Nat.cast P.degree : ℝ) + 1)
            w171 (endLE (sP 2 (plusW w335)) (minusW (step w333)) 0 (sumW (testLE (minusW w335) (plusW w333)
            (w341.2 w371)) (testRev (aM (minusW w333) (minusW w335)) (plusW (step w333)) w378)) rfl))))) rfl))))
            (mulW 99 (testLE (minusW w152) (aP (plusW (step w152)) (sP 1 (plusW w154))) (@strongRulescompareLe
            false false false 0 1 w39 w48 (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 105) w39 w225
            (rep_lower P)) (endLE (plusW w493) (sM 2 (minusW (step w499))) 3440639 (sumW (sumW (sumW (mulW
            63468587083023957961474047 (strongTest (Pack.zeroM (Pack.Env.mk 253874348332095832056791040 (Pack.up
            253874348332095832056791040 (Pack.up 253874348332095832056791040 (Pack.up
            253874348332095832056791040 (Pack.up 253874348332095832056791040 (Pack.up
            253874348332095832056791040 (Pack.up 253874348332095832056791040 (Pack.up
            253874348332095832056791040 (Pack.up 253874348332095832056791040 (Pack.up
            253874348332095832056791040 (Pack.up 253874348332095832056791040 1)))))))))) w422)) w506 w171))
            (mulW 3440639 (testLE (minusW (step w493)) (plusW w493) (rep_lower P)))) (sumW (mulW 65535 (testRev
            (sM 105 (minusW w513)) (plusW w504) w198.2.2.1)) (sumW (mulW 6881279 (testEq (minusW (start w422))
            (plusW w499) (@Rules.compareEq false ((Nat.cast (P.degree * P.s.d) : ℝ)) ((Nat.cast P.degree : ℝ) *
            (Nat.cast P.s.d : ℝ)) w367))) (strongTest (sM 65536 (minusW w504)) (aP w529 (sP 1048576 w506))
            w537)))) (sumW (sumW (mulW 6881279 (testEq (minusW w499) (aP (plusW (step w497)) (plusW w497))
            (w354.2.2.2.2.2.1 w369))) (mulW 6881279 (testLE (minusW w497) (plusW w513) (@strongliftLe false
            ((Nat.cast P.s.d : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe P.s.d P.B.b P.s.d_le)
            (@strongRealTermnotLe ((Nat.cast P.s.d : ℝ)) @RealTerm.zero (@strongrevLe (@RealTerm.le ((Nat.cast
            P.s.d : ℝ)) @RealTerm.zero) ((Nat.cast P.degree : ℝ) * (Nat.cast P.s.d : ℝ)) @RealTerm.zero (w354.1
            w341.1) w369)))))) (sumW (mulW 6881279 (strongTest (minusW w493) (plusW (start w422)) (@strongliftLt
            false ((Nat.cast P.repCost : ℝ)) ((Nat.cast (P.degree * P.s.d) : ℝ)) w365 (strongEndLT (Pack.zeroP
            w587) (minusW (start w574)) 0 (sumW (strongTest (sM 450902845554688 (minusW w592)) (plusW (start
            w574)) (strongEndLT (sP 450902845554688 (plusW w623)) (minusW (step w621)) 0 (sumW (mulW 65535
            (strongTest (sM 6880231424 (minusW w623)) (plusW w621) (@strongchainSW (@RealTerm.scale 6880231424
            1) ((Nat.cast P.B.b : ℝ) ^ 105) w39 (strongEndLT (sP 6880231424 (plusW w658)) (minusW w656) 0 (sumW
            (mulW 65535 (testLE (sM 105000 (minusW w658)) (plusW (step w656)) w709)) (strongTest (sM 65536
            (minusW (step w656))) (aP (plusW w656) (sP 1048576 (plusW w658))) w537)) rfl) (rep_lower P))))
            (strongTest (sM 65536 (minusW w621)) (aP (plusW (step w621)) (sP 1048576 (plusW w623)))
            (((@strongRuleslog_rules false ((Nat.cast P.repCost : ℝ))).2).1 w362))) rfl)) (mulW 450902845554687
            (strongTest (Pack.zeroM w587) (plusW w592) w171))) rfl)))) (sumW (mulW 3440638 (strongTest (sM
            18446744073709551616 (minusW (step w504))) w529 (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 105)
            w746 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 105) w746) w78 (@RealTerm.add w236
            (@RealTerm.scale 64 w60)) (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 105)
            1 w225) (strongEndLT (aP (plusW w798) (sP 64 (plusW (start w763)))) (minusW (step w798)) 9 (sumW
            (sumW (mulW 9 (testLE (minusW w798) (Pack.zeroP w796) (@RealTerm.eqLe w236 @RealTerm.zero w262)))
            (mulW 63 (strongTest (sM 10 (minusW (start w763))) (sP 7 (plusW w814)) (strongEndLT (sP 10 (plusW
            w833)) (sM 7 (minusW (step w833))) 9 (strongTest (sM 100 (minusW w833)) (sP 70 (plusW (step w833)))
            w180.2) rfl)))) (sumW (mulW 9 (testLE (sM 105000 (minusW w814)) (plusW (step w798)) w709)) (mulW
            1049551 (strongTest (Pack.zeroM w796) (plusW w814) w171)))) rfl))))) (mulW 6881279 (strongTest
            (minusW (step w497)) (plusW (step w499)) (@strongRulescompareLt false false false 0 0 ((Nat.cast
            P.degree : ℝ)) ((Nat.cast P.degree : ℝ) + 1) w371 (strongEndLT (plusW (start w867)) (minusW w873) 0
            (sumW (strongTest (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w867)) (plusW
            (step w873)) w171) (testRev (aM (minusW (start w867)) (minusW (step w873))) (plusW w873) w378))
            rfl)))))))) rfl)))))))) rfl))
  · rw [← MvPolynomial.norm_eq_sum]
    refine (P.L.book.norm_H_le (one_le_exp (by positivity)) P.variablesMat_norm i j).trans ?_
    rw [card_sum]
    change (((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * _) ^ P.degree ≤ _
    calc
      _ ≤ exp ((P.B.b : ℝ)^4) ^ P.degree := by
        apply pow_le_pow_left₀ (by positivity)
        exact (Classical.byContradiction (fun hyp0 => @strongsplitGuard ((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1) (@RealTerm.scale 2 1) (fun hyp1 =>
            let w82 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 3);
            let w84 := @Rules.L false (rexp 1000);
            let w86 := @Rules.L false ((Nat.cast P.B.b : ℝ));
            let w96 := @Rules.L false 2;
            let w104 := stack 1000 (stack w82 (stack w84 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 4))
                (stack w86 (stack w96 (stack 1 (@Pack.Slots.nil 403600)))))));
            let w157 := step (start w104);
            let w160 := step (step w157);
            let w162 := plusW (step w160);
            let w164 := @strongRulesexp_false 1000;
            let w166 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w164.1;
            let w171 := step (step w160);
            let w173 := plusW (step w171);
            let w174 := @strongRulesone_rule;
            let w184 := @strongRuleslog_two_false.2;
            let w193 := @RealTerm.scale 1000 1;
            let w198 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
            let w208 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 4 rfl).2;
            let w218 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 3 rfl).2;
            let w230 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w164.1 P.large;
            let w245 := @Rules.L false 1;
            let w256 := stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^
                3))) (stack (@Rules.L false ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1)) (stack
                (@Rules.L false (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp ((Nat.cast P.B.b :
                ℝ) ^ 3))) (stack w96 (stack w245 (stack ((Nat.cast P.B.b : ℝ) ^ 4) (stack (@Rules.L false (rexp
                ((Nat.cast P.B.b : ℝ) ^ 4))) (stack 1 (@Pack.Slots.nil 7378697629483820650000)))))))));
            let w312 := step (start w256);
            let w314 := step (step w312);
            let w316 := step (step w314);
            let w319 := Pack.Env.mk 7378697629483820650000 (Pack.up 7378697629483820650000 (Pack.up
                7378697629483820650000 (Pack.up 7378697629483820650000 (Pack.up 7378697629483820650000 (Pack.up
                7378697629483820650000 (Pack.up 7378697629483820650000 (Pack.up 7378697629483820650000 (Pack.up
                7378697629483820650000 (Pack.up 7378697629483820650000 1))))))))) w256;
            let w322 := step (step w316);
            let w326 := @strongAsymrealNLe (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp
                ((Nat.cast P.B.b : ℝ) ^ 3)) (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) hyp0;
            let w327 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 4);
            let w334 := plusW (step w322);
            let w340 := @Rules.log_one_rule false;
            let w355 := plusW (start w256);
            let w382 := @RealTerm.scale 18446744073709551616 1;
            let w400 := stack w82 (stack w96 (stack w245 (stack 1 (@Pack.Slots.nil 122640))));
            let w434 := Pack.Env.mk 122640 (Pack.up 122640 (Pack.up 122640 (Pack.up 122640 (Pack.up 122640 1))))
                w400;
            let w436 := step (start w400);
            let w452 := step (step w436);
            let w471 := start (stack w96 (stack 1 (@Pack.Slots.nil 680)));
            let w513 := start (stack w82 (stack w86 (stack 1 (@Pack.Slots.nil 12016))));
            let w515 := step (step w513);
            let w559 := stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast (card P.L.Axis
                + card P.L.Cell) : ℝ) + 1) (stack 1 (@Pack.Slots.nil 12)));
            let w572 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w559;
            let w575 := step (start w559);
            let w577 := Pack.zeroM w572;
            endW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step w157)) w162 w166)) (mulW 99929 (strongTest
                (Pack.zeroM (Pack.Env.mk 403600 (Pack.up 403600 (Pack.up 403600 (Pack.up 403600 (Pack.up 403600
                (Pack.up 403600 (Pack.up 403600 (Pack.up 403600 1))))))) w104)) w173 w174))) (sumW (strongTest
                (sM 100 (minusW w171)) (sP 70 w173) w184) (mulW 99 (testRev (minusW (start w104)) (plusW (step
                w157)) w164.2)))) (sumW (sumW (mulW 99 (testRev (sM 1000 (minusW (step w171))) (plusW (start
                w104)) w198)) (mulW 99 (testRev (sM 4 (minusW (step w160))) (plusW w160) w208.2.1))) (sumW (mulW
                99 (testEq (minusW w157) (sP 3 w162) w218.2.1)) (mulW 99 (testLE (minusW w160) (aP (plusW w157)
                (sP 1 (plusW w171))) (@strongRulescompareLe false false false 0 1 ((Nat.cast P.B.b : ℝ) ^ 4)
                ((Nat.cast P.B.b : ℝ) ^ 3) (w208.1 w230) (endLE (plusW (step w316)) (sM 2 (minusW (start w256)))
                99 (sumW (sumW (sumW (mulW 99 (strongTest (minusW w322) (plusW w314) (@strongliftLt false (rexp
                ((Nat.cast P.B.b : ℝ) ^ 4)) (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp
                ((Nat.cast P.B.b : ℝ) ^ 3)) w326 w327.1))) (mulW 1844674407370955161529 (strongTest (Pack.zeroM
                w319) w334 w174))) (sumW (mulW 99 (testEq (minusW w316) (Pack.zeroP w319) w340)) (strongTest (sM
                100 (minusW (step w314))) (sP 70 w334) w184))) (sumW (sumW (mulW 99 (testRev (minusW (step
                w316)) (plusW w322) w327.2)) (mulW 99 (testEq (minusW w312) w355 ((@strongRulesexp_false
                ((Nat.cast P.B.b : ℝ) ^ 3)).2)))) (sumW (mulW 99 (testEq (minusW w314) (aP (plusW (step w312))
                (plusW w312)) ((((((((((((@strongRulesmul_rules false ((Nat.cast (card P.L.Axis + card P.L.Cell)
                : ℝ) + 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 3))).2).2).2).2).2).2).2).2).2).2).1 (@strongchainWS
                @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (((Nat.cast (card P.L.Axis + card P.L.Cell) :
                ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (@strongRealTermweaken @RealTerm.zero (rexp
                ((Nat.cast P.B.b : ℝ) ^ 4)) w327.1) w326)))) (sumW (mulW 99 (strongTest (sM 18446744073709551616
                (minusW (step w322))) w355 (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 3) w382 (@strongrevLe
                (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 3) w382) w82 (@RealTerm.add w245 (@RealTerm.scale 64 w96))
                (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 3) 1 (w218.1 w230))
                (strongEndLT (aP (plusW (step w436)) (sP 64 (plusW w436))) (minusW (start w400)) 9 (sumW (sumW
                (mulW 9 (testLE (minusW (step w436)) (Pack.zeroP w434) (@RealTerm.eqLe w245 @RealTerm.zero
                w340))) (mulW 63 (strongTest (sM 10 (minusW w436)) (sP 7 (plusW w452)) (strongEndLT (sP 10
                (plusW w471)) (sM 7 (minusW (step w471))) 9 (strongTest (sM 100 (minusW w471)) (sP 70 (plusW
                (step w471))) w184) rfl)))) (sumW (mulW 9 (testLE (sM 3000 (minusW w452)) (plusW (start w400))
                (endLE (sP 3000 (plusW w515)) (minusW w513) 0 (sumW (mulW 2 (testLE (sM 1000 (minusW w515))
                (plusW (step w513)) (@chainWW w193 w84 w86 (@chainWW w193 1000 w84 (@RealTerm.eqGe 1000 w193
                w198) (@RealTerm.eqGe w84 1000 w164.2)) w166))) (testRev (sM 3 (minusW (step w513))) (plusW
                w513) w218.2.1)) rfl))) (mulW 29551 (strongTest (Pack.zeroM w434) (plusW w452) w174)))) rfl)))))
                (mulW 99 (testLE (minusW (step w312)) (aP (plusW w316) (sP 1 (plusW (step w314))))
                (@strongRulescompareLe false false false 0 1 ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) +
                1) 1 (strongEndLT (Pack.zeroP w572) (minusW w575) 0 (sumW (testLE w577 (plusW (start w559))
                ((@strongRulesnat_rules (card P.L.Axis + card P.L.Cell)).1)) (sumW (strongTest w577 (plusW (step
                w575)) w174) (testRev (aM (minusW (start w559)) (minusW (step w575))) (plusW w575)
                (@Rules.add_rule ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) 1)))) rfl) hyp1)))))))
                rfl))))))) rfl) (fun hyp1 => @strongsplitGuard ((Nat.cast (card P.L.Axis) : ℝ)) 1 (fun hyp2 =>
            let w82 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 3);
            let w84 := @Rules.L false (rexp 1000);
            let w85 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 4);
            let w86 := @Rules.L false ((Nat.cast P.B.b : ℝ));
            let w96 := @Rules.L false 2;
            let w104 := stack 1000 (stack w82 (stack w84 (stack w85 (stack w86 (stack w96 (stack 1
                (@Pack.Slots.nil 403600)))))));
            let w157 := step (start w104);
            let w160 := step (step w157);
            let w162 := plusW (step w160);
            let w164 := @strongRulesexp_false 1000;
            let w166 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w164.1;
            let w171 := step (step w160);
            let w173 := plusW (step w171);
            let w174 := @strongRulesone_rule;
            let w184 := @strongRuleslog_two_false.2;
            let w193 := @RealTerm.scale 1000 1;
            let w198 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
            let w208 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 4 rfl).2;
            let w218 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 3 rfl).2;
            let w230 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w164.1 P.large;
            let w245 := @Rules.L false 1;
            let w327 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 4);
            let w382 := @RealTerm.scale 18446744073709551616 1;
            let w400 := stack w82 (stack w96 (stack w245 (stack 1 (@Pack.Slots.nil 122640))));
            let w434 := Pack.Env.mk 122640 (Pack.up 122640 (Pack.up 122640 (Pack.up 122640 (Pack.up 122640 1))))
                w400;
            let w436 := step (start w400);
            let w452 := step (step w436);
            let w471 := start (stack w96 (stack 1 (@Pack.Slots.nil 680)));
            let w513 := start (stack w82 (stack w86 (stack 1 (@Pack.Slots.nil 12016))));
            let w515 := step (step w513);
            let w523 := @RealTerm.eqGe w84 1000 w164.2;
            let w559 := stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast (card P.L.Axis
                + card P.L.Cell) : ℝ) + 1) (stack 1 (@Pack.Slots.nil 12)));
            let w572 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w559;
            let w575 := step (start w559);
            let w577 := Pack.zeroM w572;
            let w590 := @Rules.add_rule ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) 1;
            let w634 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10502);
            let w641 := @Rules.L false ((Nat.cast (P.B.b ^ 10502) : ℝ));
            let w659 := stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack w85 (stack w634 (stack w86 (stack (@Rules.L
                false (rexp ((Nat.cast P.B.b : ℝ) ^ 3))) (stack (@Rules.L false ((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1)) (stack (@Rules.L false (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) +
                1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3))) (stack ((Nat.cast P.B.b : ℝ) ^ 4) (stack (@Rules.L false
                (rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (stack w641 (stack (@Rules.L false ((Nat.cast (card P.L.Cell)
                : ℝ))) (stack w96 (stack (@Rules.L false ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)))
                (stack 1 (@Pack.Slots.nil 222412393296716236068223400))))))))))))));
            let w757 := step (start w659);
            let w759 := step (step w757);
            let w761 := step (step w759);
            let w763 := step (step w761);
            let w775 := step (step w763);
            let w777 := step (step w775);
            let w779 := step (step w777);
            let w804 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502)
                (@Rules.nat_pow P.B.b 10502);
            let w819 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2).2).1;
            let w831 := plusW (start w659);
            let w837 := @strongAsymrealNLe (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp
                ((Nat.cast P.B.b : ℝ) ^ 3)) (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) hyp0;
            let w859 := @strongRulesnat_rules (card P.L.Cell);
            let w866 := stack w634 (stack w86 (@Pack.Slots.nil 42012));
            let w878 := Pack.Env.mk 42012 (Pack.up 42012 (Pack.up 42012 1)) w866;
            let w883 := step (start w866);
            let w890 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
            let w901 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w890;
            let w906 := step (start w890);
            let w937 := sP 1 (plusW w777);
            let w943 := @Pack.Slots.nil 16;
            let w959 := start (stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast (card
                P.L.Axis + card P.L.Cell) : ℝ) + 1) (stack 1 w943)));
            let w961 := plusW (step w959);
            let w967 := step (step w959);
            let w970 := testEq (minusW (step w959)) (aP (plusW w959) (plusW w967)) w590;
            let w978 := strongEndLT (plusW w967) (minusW w959) 0 (sumW (strongTest (sM 2 (minusW w967)) w961
                hyp1) w970) rfl;
            let w979 := @strongRealTermweaken 1 ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) w978;
            let w1000 := start (stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast (card
                P.L.Cell) : ℝ)) (stack ((Nat.cast (card P.L.Axis) : ℝ)) w943)));
            let w1008 := step (step w1000);
            let w1010 := plusW (step w1000);
            let w1012 := @Rules.nat_add (card P.L.Axis) (card P.L.Cell);
            let w1018 := stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast (card
                P.L.Cell) : ℝ)) (stack ((Nat.cast (card P.L.Axis) : ℝ)) (stack 1 w943)));
            let w1036 := step (start w1018);
            let w1040 := step (step w1036);
            endW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step w157)) w162 w166)) (mulW 99929 (strongTest
                (Pack.zeroM (Pack.Env.mk 403600 (Pack.up 403600 (Pack.up 403600 (Pack.up 403600 (Pack.up 403600
                (Pack.up 403600 (Pack.up 403600 (Pack.up 403600 1))))))) w104)) w173 w174))) (sumW (strongTest
                (sM 100 (minusW w171)) (sP 70 w173) w184) (mulW 99 (testRev (minusW (start w104)) (plusW (step
                w157)) w164.2)))) (sumW (sumW (mulW 99 (testRev (sM 1000 (minusW (step w171))) (plusW (start
                w104)) w198)) (mulW 99 (testRev (sM 4 (minusW (step w160))) (plusW w160) w208.2.1))) (sumW (mulW
                99 (testEq (minusW w157) (sP 3 w162) w218.2.1)) (mulW 99 (testLE (minusW w160) (aP (plusW w157)
                (sP 1 (plusW w171))) (@strongRulescompareLe false false false 0 1 ((Nat.cast P.B.b : ℝ) ^ 4)
                ((Nat.cast P.B.b : ℝ) ^ 3) (w208.1 w230) (endLE (plusW w763) (sM 2 (minusW (start w659)))
                3145524 (sumW (sumW (sumW (mulW 131274 (strongTest (sM 65536 (minusW w757)) (aP (plusW w763) (sP
                1048576 (plusW w779))) (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 4)).2).1
                ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 4 (@Rules.powEven 2)).1)))) (sumW (mulW
                55603098324178878302126079 (strongTest (Pack.zeroM (Pack.Env.mk 222412393296716236068223400
                (Pack.up 222412393296716236068223400 (Pack.up 222412393296716236068223400 (Pack.up
                222412393296716236068223400 (Pack.up 222412393296716236068223400 (Pack.up
                222412393296716236068223400 (Pack.up 222412393296716236068223400 (Pack.up
                222412393296716236068223400 (Pack.up 222412393296716236068223400 (Pack.up
                222412393296716236068223400 (Pack.up 222412393296716236068223400 (Pack.up
                222412393296716236068223400 (Pack.up 222412393296716236068223400 (Pack.up
                222412393296716236068223400 (Pack.up 222412393296716236068223400 1)))))))))))))) w659)) (plusW
                w779) w174)) (mulW 65535 (strongTest (sM 100 (minusW w777)) (sP 70 (plusW w779)) w184)))) (sumW
                (sumW (mulW 3276799 (testEq (minusW w775) (plusW (step w757)) w804)) (mulW 3276799 (testRev
                (minusW w763) (plusW (step w763)) w327.2))) (sumW (mulW 3276799 (testEq (minusW (step w757)) (sP
                10502 (plusW w759)) w819)) (mulW 8603238399 (testRev (sM 4 (minusW w759)) (plusW w757)
                w208.2.1))))) (sumW (sumW (mulW 3276799 (testEq (minusW (step w759)) w831
                ((@strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 3)).2))) (sumW (mulW 3276799 (strongTest (minusW
                (step w763)) (plusW (step w761)) (@strongliftLt false (rexp ((Nat.cast P.B.b : ℝ) ^ 4))
                (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3)) w837
                w327.1))) (mulW 3276799 (testEq (minusW (step w761)) (aP (plusW w761) (plusW (step w759)))
                ((((((((((((@strongRulesmul_rules false ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1)
                (rexp ((Nat.cast P.B.b : ℝ) ^ 3))).2).2).2).2).2).2).2).2).2).2).1 (@strongchainWS
                @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (((Nat.cast (card P.L.Axis + card P.L.Cell) :
                ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (@strongRealTermweaken @RealTerm.zero (rexp
                ((Nat.cast P.B.b : ℝ) ^ 4)) w327.1) w837)))))) (sumW (sumW (mulW 3014249 (strongTest (sM
                18446744073709551616 (minusW w779)) w831 (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 3) w382
                (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 3) w382) w82 (@RealTerm.add w245
                (@RealTerm.scale 64 w96)) (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^
                3) 1 (w218.1 w230)) (strongEndLT (aP (plusW (step w436)) (sP 64 (plusW w436))) (minusW (start
                w400)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step w436)) (Pack.zeroP w434) (@RealTerm.eqLe w245
                @RealTerm.zero (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW w436)) (sP 7
                (plusW w452)) (strongEndLT (sP 10 (plusW w471)) (sM 7 (minusW (step w471))) 9 (strongTest (sM
                100 (minusW w471)) (sP 70 (plusW (step w471))) w184) rfl)))) (sumW (mulW 9 (testLE (sM 3000
                (minusW w452)) (plusW (start w400)) (endLE (sP 3000 (plusW w515)) (minusW w513) 0 (sumW (mulW 2
                (testLE (sM 1000 (minusW w515)) (plusW (step w513)) (@chainWW w193 w84 w86 (@chainWW w193 1000
                w84 (@RealTerm.eqGe 1000 w193 w198) w523) w166))) (testRev (sM 3 (minusW (step w513))) (plusW
                w513) w218.2.1)) rfl))) (mulW 29551 (strongTest (Pack.zeroM w434) (plusW w452) w174)))) rfl)))))
                (mulW 3276799 (testLE (minusW (step w775)) (plusW w775) (@Rules.weak_le false ((Nat.cast (card
                P.L.Cell) : ℝ)) ((Nat.cast (P.B.b ^ 10502) : ℝ)) (@Asym.natLe (card P.L.Cell) (P.B.b ^ 10502)
                (cardCell P)) w859.1 (@strongRealTermweaken @RealTerm.zero w641 (@strongchainSW @RealTerm.zero
                w634 w641 (strongEndLT (Pack.zeroP w878) (minusW (start w866)) 0 (sumW (mulW 10501 (strongTest
                (Pack.zeroM w878) (plusW w883) (@strongchainSW @RealTerm.zero w84 w86 (@strongchainSW
                @RealTerm.zero 1000 w84 (strongEndLT (Pack.zeroP w901) (minusW (start w890)) 0 (sumW (mulW 999
                (strongTest (Pack.zeroM w901) (plusW w906) w174)) (testRev (sM 1000 (minusW w906)) (plusW (start
                w890)) w198)) rfl) w523) w166))) (testRev (sM 10502 (minusW w883)) (plusW (start w866)) w819))
                rfl) (@RealTerm.eqGe w641 w634 w804))))))) (sumW (mulW 3276799 (testLE (minusW w761) (aP (plusW
                (step w777)) w937) (@strongRulescompareLe false false false 0 1 ((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1) ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (strongEndLT (Pack.zeroP
                w572) (minusW w575) 0 (sumW (testLE w577 (plusW (start w559)) ((@strongRulesnat_rules (card
                P.L.Axis + card P.L.Cell)).1)) (sumW (strongTest w577 (plusW (step w575)) w174) (testRev (aM
                (minusW (start w559)) (minusW (step w575))) (plusW w575) w590))) rfl) (endLE w961 (sM 2 (minusW
                w959)) 0 (sumW w970 (testLE (minusW w967) (plusW w959) w979)) rfl)))) (mulW 3276799 (testLE
                (minusW (step w777)) (aP (plusW (step w775)) w937) (@strongRulescompareLe false false false 0 1
                ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) ((Nat.cast (card P.L.Cell) : ℝ))
                (@strongchainSW @RealTerm.zero 1 ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) w174 w979)
                (endLE (plusW w1000) (sM 2 (minusW (step w1000))) 0 (sumW (testEq (minusW w1000) (aP (plusW
                w1008) w1010) w1012) (testLE (minusW w1008) w1010 (@chainWW ((Nat.cast (card P.L.Axis) : ℝ)) 1
                ((Nat.cast (card P.L.Cell) : ℝ)) hyp2 (w859.2 (strongEndLT (Pack.zeroP (Pack.Env.mk 16 (Pack.up
                16 (Pack.up 16 (Pack.up 16 (Pack.up 16 1)))) w1018)) (minusW w1036) 0 (sumW (testLE (minusW
                (step w1036)) (plusW w1040) hyp2) (sumW (strongTest (minusW w1040) (plusW (start w1018)) w978)
                (testEq (minusW (start w1018)) (aP (plusW (step w1036)) (plusW w1036)) w1012))) rfl)))))
                rfl)))))))) rfl))))))) rfl) (fun hyp2 =>
            let w82 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 3);
            let w84 := @Rules.L false (rexp 1000);
            let w85 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 4);
            let w86 := @Rules.L false ((Nat.cast P.B.b : ℝ));
            let w96 := @Rules.L false 2;
            let w104 := stack 1000 (stack w82 (stack w84 (stack w85 (stack w86 (stack w96 (stack 1
                (@Pack.Slots.nil 403600)))))));
            let w157 := step (start w104);
            let w160 := step (step w157);
            let w162 := plusW (step w160);
            let w164 := @strongRulesexp_false 1000;
            let w166 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w164.1;
            let w171 := step (step w160);
            let w173 := plusW (step w171);
            let w174 := @strongRulesone_rule;
            let w184 := @strongRuleslog_two_false.2;
            let w193 := @RealTerm.scale 1000 1;
            let w198 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
            let w208 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 4 rfl).2;
            let w217 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 3 rfl;
            let w230 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w164.1 P.large;
            let w242 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 3));
            let w243 := @Rules.L false ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1);
            let w244 := @Rules.L false (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp ((Nat.cast
                P.B.b : ℝ) ^ 3));
            let w245 := @Rules.L false 1;
            let w246 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4));
            let w307 := @RealTerm.scale 2 ((Nat.cast P.B.b : ℝ) ^ 3);
            let w327 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 4);
            let w356 := @strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 3);
            let w382 := @RealTerm.scale 18446744073709551616 1;
            let w400 := stack w82 (stack w96 (stack w245 (stack 1 (@Pack.Slots.nil 122640))));
            let w434 := Pack.Env.mk 122640 (Pack.up 122640 (Pack.up 122640 (Pack.up 122640 (Pack.up 122640 1))))
                w400;
            let w436 := step (start w400);
            let w452 := step (step w436);
            let w471 := start (stack w96 (stack 1 (@Pack.Slots.nil 680)));
            let w513 := start (stack w82 (stack w86 (stack 1 (@Pack.Slots.nil 12016))));
            let w515 := step (step w513);
            let w523 := @RealTerm.eqGe w84 1000 w164.2;
            let w543 := @strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 3) w382 (@strongrevLe (@RealTerm.le
                ((Nat.cast P.B.b : ℝ) ^ 3) w382) w82 (@RealTerm.add w245 (@RealTerm.scale 64 w96))
                (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 3) 1 (w217.2.1 w230))
                (strongEndLT (aP (plusW (step w436)) (sP 64 (plusW w436))) (minusW (start w400)) 9 (sumW (sumW
                (mulW 9 (testLE (minusW (step w436)) (Pack.zeroP w434) (@RealTerm.eqLe w245 @RealTerm.zero
                (@Rules.log_one_rule false)))) (mulW 63 (strongTest (sM 10 (minusW w436)) (sP 7 (plusW w452))
                (strongEndLT (sP 10 (plusW w471)) (sM 7 (minusW (step w471))) 9 (strongTest (sM 100 (minusW
                w471)) (sP 70 (plusW (step w471))) w184) rfl)))) (sumW (mulW 9 (testLE (sM 3000 (minusW w452))
                (plusW (start w400)) (endLE (sP 3000 (plusW w515)) (minusW w513) 0 (sumW (mulW 2 (testLE (sM
                1000 (minusW w515)) (plusW (step w513)) (@chainWW w193 w84 w86 (@chainWW w193 1000 w84
                (@RealTerm.eqGe 1000 w193 w198) w523) w166))) (testRev (sM 3 (minusW (step w513))) (plusW w513)
                w217.2.2.1)) rfl))) (mulW 29551 (strongTest (Pack.zeroM w434) (plusW w452) w174)))) rfl));
            let w559 := stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast (card P.L.Axis
                + card P.L.Cell) : ℝ) + 1) (stack 1 (@Pack.Slots.nil 12)));
            let w572 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w559;
            let w575 := step (start w559);
            let w577 := Pack.zeroM w572;
            let w580 := (@strongRulesnat_rules (card P.L.Axis + card P.L.Cell)).1;
            let w590 := @Rules.add_rule ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) 1;
            let w594 := strongEndLT (Pack.zeroP w572) (minusW w575) 0 (sumW (testLE w577 (plusW (start w559))
                w580) (sumW (strongTest w577 (plusW (step w575)) w174) (testRev (aM (minusW (start w559))
                (minusW (step w575))) (plusW w575) w590))) rfl;
            let w634 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10502);
            let w641 := @Rules.L false ((Nat.cast (P.B.b ^ 10502) : ℝ));
            let w804 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502)
                (@Rules.nat_pow P.B.b 10502);
            let w819 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2).2).1;
            let w837 := @strongAsymrealNLe (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp
                ((Nat.cast P.B.b : ℝ) ^ 3)) (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) hyp0;
            let w838 := @strongliftLt false (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3)) w837 w327.1;
            let w846 := (((((((((((@strongRulesmul_rules false ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) +
                1) (rexp ((Nat.cast P.B.b : ℝ) ^ 3))).2).2).2).2).2).2).2).2).2).2).1 (@strongchainWS
                @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (((Nat.cast (card P.L.Axis + card P.L.Cell) :
                ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (@strongRealTermweaken @RealTerm.zero (rexp
                ((Nat.cast P.B.b : ℝ) ^ 4)) w327.1) w837);
            let w866 := stack w634 (stack w86 (@Pack.Slots.nil 42012));
            let w878 := Pack.Env.mk 42012 (Pack.up 42012 (Pack.up 42012 1)) w866;
            let w883 := step (start w866);
            let w890 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
            let w901 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w890;
            let w906 := step (start w890);
            let w917 := @strongchainSW @RealTerm.zero w84 w86 (@strongchainSW @RealTerm.zero 1000 w84
                (strongEndLT (Pack.zeroP w901) (minusW (start w890)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM
                w901) (plusW w906) w174)) (testRev (sM 1000 (minusW w906)) (plusW (start w890)) w198)) rfl)
                w523) w166;
            let w959 := start (stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast (card
                P.L.Axis + card P.L.Cell) : ℝ) + 1) (stack 1 (@Pack.Slots.nil 16))));
            let w967 := step (step w959);
            let w1089 := stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack w242 (stack w96 (stack ((Nat.cast P.B.b : ℝ) ^
                4) (stack w246 (stack 1 (@Pack.Slots.nil 3689348814741910324600))))));
            let w1132 := @RealTerm.scale 2 w96;
            let w1135 := step (start w1089);
            let w1137 := step (step w1135);
            let w1181 := stack (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis) : ℝ)) (stack (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (stack ((Nat.cast
                P.B.b : ℝ) ^ 3) (stack w242 (stack w243 (stack w244 (stack (rexp ((Nat.cast P.B.b : ℝ) ^ 3))
                (stack ((Nat.cast P.B.b : ℝ) ^ 4) (stack w246 (stack (((Nat.cast (card P.L.Axis + card P.L.Cell)
                : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (stack (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (stack w96
                (stack (@Rules.L false ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ))) (stack (@Rules.L false
                (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ))) (stack (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Cell) : ℝ)) (stack 1 (@Pack.Slots.nil
                967140655691703340027090800))))))))))))))));
            let w1288 := step (start w1181);
            let w1290 := step (step w1288);
            let w1292 := step (step w1290);
            let w1294 := step (step w1292);
            let w1296 := step (step w1294);
            let w1298 := plusW (step w1296);
            let w1303 := step (step w1296);
            let w1305 := step (step w1303);
            let w1307 := step (step w1305);
            let w1335 := @Monomial.Proof.single (rexp ((Nat.cast P.B.b : ℝ) ^ 3));
            let w1336 := @Monomial.Proof.single ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1);
            let w1337 := @Monomial.Proof.right (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1);
            let w1344 := @Monomial.Proof.rfl' (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ));
            let w1385 := @strongRulesmul_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) ((Nat.cast (card P.L.Axis
                + card P.L.Cell) : ℝ));
            let w1391 := @strongRealTermweaken @RealTerm.zero (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) w356.1;
            let w1438 := @strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 4) w307 (@strongrevLe (@RealTerm.le
                ((Nat.cast P.B.b : ℝ) ^ 4) w307) w85 (@RealTerm.add w82 (@RealTerm.scale 1 w96))
                (@strongRulescompareLe false false false 0 1 ((Nat.cast P.B.b : ℝ) ^ 4) ((Nat.cast P.B.b : ℝ) ^
                3) (w208.1 w230)) (strongEndLT (aP (plusW w157) (sP 1 (plusW w171))) (minusW w160) 99 (sumW
                (sumW (mulW 99 (testLE (minusW (step w157)) w162 w166)) (sumW (mulW 99929 (strongTest
                (Pack.zeroM (Pack.Env.mk 403600 (Pack.up 403600 (Pack.up 403600 (Pack.up 403600 (Pack.up 403600
                (Pack.up 403600 (Pack.up 403600 (Pack.up 403600 1))))))) w104)) w173 w174)) (strongTest (sM 100
                (minusW w171)) (sP 70 w173) w184))) (sumW (sumW (mulW 99 (testRev (minusW (start w104)) (plusW
                (step w157)) w164.2)) (mulW 99 (testRev (sM 1000 (minusW (step w171))) (plusW (start w104))
                w198))) (sumW (mulW 99 (testRev (sM 4 (minusW (step w160))) (plusW w160) w208.2.1)) (mulW 99
                (testEq (minusW w157) (sP 3 w162) w217.2.2.1))))) rfl));
            let w1465 := stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack ((Nat.cast (card P.L.Axis + card P.L.Cell) :
                ℝ)) (stack w242 (stack w243 (stack w244 (stack ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) +
                1) (stack ((Nat.cast P.B.b : ℝ) ^ 4) (stack 1 (stack w246 (@Pack.Slots.nil
                4835703278458516700659728)))))))));
            let w1521 := step (start w1465);
            let w1523 := step (step w1521);
            let w1525 := step (step w1523);
            let w1532 := step (step w1525);
            let w1548 := plusW (start w1465);
            let w1593 := @RealTerm.scale 4 (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Cell) : ℝ));
            let w1597 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Cell) : ℝ));
            let w1625 := stack w82 (stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack w634 (stack w641 (stack w86 (stack
                (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ))) (stack w242 (stack w1597 (stack w96 (stack
                ((Nat.cast P.B.b : ℝ) ^ 4) (stack 1 (stack w246 (@Pack.Slots.nil
                171652487629089628412313600))))))))))));
            let w1707 := step (start w1625);
            let w1709 := step (step w1707);
            let w1711 := step (step w1709);
            let w1713 := step (step w1711);
            let w1719 := step (step w1713);
            let w1721 := step (step w1719);
            let w1728 := plusW (step w1719);
            let w1774 := ((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^ 3)).2).1 (w217.1
                ((@strongRulesnat_rules P.B.b).1));
            let w1794 := stack (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (stack 1 (@Pack.Slots.nil
                4835703278458516694630404));
            let w1808 := step (start w1794);
            let w1840 := start (stack w242 (stack (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (stack 1 (@Pack.Slots.nil
                4835703278458516699086852))));
            let w1842 := step (step w1840);
            let w1889 := @RealTerm.scale 4 (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis) : ℝ));
            let w1893 := @Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis) : ℝ));
            let w1913 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 502);
            let w1916 := @Rules.L false ((Nat.cast (P.B.b ^ 502) : ℝ));
            let w1930 := stack w82 (stack ((Nat.cast P.B.b : ℝ) ^ 3) (stack w86 (stack w1913 (stack w1916 (stack
                w242 (stack (@Rules.L false ((Nat.cast (card P.L.Axis) : ℝ))) (stack w96 (stack w1893 (stack
                ((Nat.cast P.B.b : ℝ) ^ 4) (stack 1 (stack w246 (@Pack.Slots.nil
                180875859665944273148313600))))))))))));
            let w2012 := step (start w1930);
            let w2014 := step (step w2012);
            let w2016 := step (step w2014);
            let w2018 := step (step w2016);
            let w2024 := step (step w2018);
            let w2026 := step (step w2024);
            let w2030 := plusW (step w2024);
            let w2040 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 502)
                (@Rules.nat_pow P.B.b 502);
            let w2056 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 502 rfl).2).2).1;
            let w2094 := stack w86 (stack w1913 (@Pack.Slots.nil 2012));
            let w2106 := Pack.Env.mk 2012 (Pack.up 2012 (Pack.up 2012 1)) w2094;
            let w2109 := step (start w2094);
            let w2132 := @strongRulesmul_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) ((Nat.cast (card
                P.L.Axis) : ℝ));
            let w2172 := step (step w1137);
            let w2187 := plusW (start w1089);
            endW (sumW (sumW (mulW 49 (testLE (minusW (step w1137)) (aP (plusW w1135) (sP 2 (plusW (step
                w1135)))) (@strongRulescompareLe false false false 0 2 (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3)) w327.1 (endLE w1298 (sM 4 (minusW (step w1292))) 49 (sumW (sumW
                (sumW (mulW 241785163922925834831790079 (strongTest (Pack.zeroM (Pack.Env.mk
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 (Pack.up 967140655691703340027090800 (Pack.up
                967140655691703340027090800 1)))))))))))))))) w1181)) (plusW w1307) w174)) (sumW (mulW 65535
                (strongTest (sM 100 (minusW w1303)) (sP 70 (plusW w1307)) w184)) (mulW 199 (strongTest (minusW
                (step w1296)) (plusW w1296) w837)))) (sumW (sumW (mulW 6553599 (testRev (minusW w1294) (plusW
                (step w1294)) w327.2)) (mulW 199 (testEq (minusW w1296) (aP (plusW w1288) (plusW (step w1292)))
                (@Monomial.Proof.dist (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) ((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1) (@RealTerm.add ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) 1)
                (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3))
                (@RealTerm.add (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis + card P.L.Cell) :
                ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 3))) (@Monomial.Proof.join (rexp ((Nat.cast P.B.b : ℝ) ^ 3) *
                ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1)) (((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1) * rexp ((Nat.cast P.B.b : ℝ) ^ 3)) (((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1) * (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1)) (@Monomial.Proof.merge (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3)) ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3) * 1) (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * 1)
                (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1))
                w1335 w1336 (@Monomial.Proof.takeR ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3) * 1) 1 (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1) w1337))
                (@Monomial.Proof.merge ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) (rexp ((Nat.cast
                P.B.b : ℝ) ^ 3)) (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * 1) (rexp ((Nat.cast
                P.B.b : ℝ) ^ 3) * 1) (((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) + 1) * (rexp ((Nat.cast
                P.B.b : ℝ) ^ 3) * 1)) w1336 w1335 (@Monomial.Proof.takeL ((Nat.cast (card P.L.Axis + card
                P.L.Cell) : ℝ) + 1) 1 (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1) (rexp ((Nat.cast P.B.b : ℝ) ^ 3) *
                1) (@Monomial.Proof.left (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1))))) (@Monomial.Proof.add (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3)) ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) 1 (rexp ((Nat.cast
                P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^
                3)) w1344 (@Monomial.Proof.join (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1) (rexp ((Nat.cast P.B.b :
                ℝ) ^ 3)) (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1) (@Monomial.Proof.merge (rexp ((Nat.cast P.B.b :
                ℝ) ^ 3)) 1 (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1) 1 (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * 1) w1335
                (@Monomial.Proof.rfl' 1) w1337) w1335)) w590)))) (sumW (mulW 299 (testEq (minusW w1288) (aP
                (plusW (start w1181)) (plusW (step w1305))) (@Monomial.Proof.dist (rexp ((Nat.cast P.B.b : ℝ) ^
                3)) ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (@RealTerm.add ((Nat.cast (card P.L.Axis) :
                ℝ)) ((Nat.cast (card P.L.Cell) : ℝ))) (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card
                P.L.Axis + card P.L.Cell) : ℝ)) (@RealTerm.add (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast
                (card P.L.Axis) : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Cell) : ℝ))) w1344
                (@Monomial.Proof.add (rexp ((Nat.cast P.B.b : ℝ) ^ 3)) ((Nat.cast (card P.L.Axis) : ℝ))
                ((Nat.cast (card P.L.Cell) : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis) :
                ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Cell) : ℝ)) (@Monomial.Proof.rfl'
                (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis) : ℝ))) (@Monomial.Proof.rfl' (rexp
                ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Cell) : ℝ)))) (@Rules.nat_add (card P.L.Axis)
                (card P.L.Cell))))) (mulW 6553599 (strongTest (minusW (step w1294)) (plusW w1292) w838)))))
                (sumW (sumW (sumW (mulW 6553599 (testEq (minusW w1292) (aP (plusW (step w1290)) (plusW w1290))
                w846)) (mulW 99 (strongTest (sM 65536 (minusW w1305)) (aP (plusW w1288) (sP 1048576 (plusW
                w1307))) (((@strongRuleslog_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card
                P.L.Axis + card P.L.Cell) : ℝ))).2).1 (w1385.2.2.2.2.1 w1391 w580))))) (sumW (mulW 13107199
                (strongTest (sM 18446744073709551616 (minusW w1307)) (plusW (step w1288)) w543)) (mulW 6553599
                (testRev (aM (minusW w1290) (minusW (step w1303))) (plusW w1305) (w1385.2.2.2.2.2.2.2.2.2.2.1
                (w1385.1 w356.1 (@strongchainSW @RealTerm.zero 1 ((Nat.cast (card P.L.Axis + card P.L.Cell) :
                ℝ)) w174 (@strongRealTermweaken 1 ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) (strongEndLT
                (plusW w967) (minusW w959) 0 (sumW (strongTest (sM 2 (minusW w967)) (plusW (step w959)) hyp1)
                (testEq (minusW (step w959)) (aP (plusW w959) (plusW w967)) w590)) rfl))))))))) (sumW (sumW
                (mulW 6553599 (strongTest (sM 2 (minusW (step w1288))) (plusW w1294) w1438)) (mulW 6553599
                (strongTest (minusW (step w1290)) (aP (plusW (step w1303)) (sP 1 (plusW w1303)))
                (@strongRulescompareLt false false false 0 1 ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ) +
                1) ((Nat.cast (card P.L.Axis + card P.L.Cell) : ℝ)) w594 (strongEndLT (plusW w1525) (sM 2
                (minusW w1521)) 0 (sumW (sumW (sumW (mulW 1208925819614629173657597 (strongTest (Pack.zeroM
                (Pack.Env.mk 4835703278458516700659728 (Pack.up 4835703278458516700659728 (Pack.up
                4835703278458516700659728 (Pack.up 4835703278458516700659728 (Pack.up 4835703278458516700659728
                (Pack.up 4835703278458516700659728 (Pack.up 4835703278458516700659728 (Pack.up
                4835703278458516700659728 (Pack.up 4835703278458516700659728 (Pack.up 4835703278458516700659728
                1))))))))) w1465)) (plusW w1532) w174)) (mulW 65535 (testRev (minusW (step w1525)) (plusW (step
                w1532)) w327.2))) (sumW (mulW 1 (testEq (minusW w1525) (aP (plusW w1521) (plusW w1532)) w590))
                (mulW 65535 (testEq (minusW (step w1521)) w1548 w356.2)))) (sumW (sumW (mulW 65535 (strongTest
                (minusW (step w1532)) (plusW (step w1523)) w838)) (mulW 65535 (testEq (minusW (step w1523)) (aP
                (plusW w1523) (plusW (step w1521))) w846))) (sumW (strongTest (sM 65536 (minusW w1523)) (aP
                (plusW w1525) (sP 1048576 (plusW w1532))) (((@strongRuleslog_rules false ((Nat.cast (card
                P.L.Axis + card P.L.Cell) : ℝ) + 1)).2).1 (@strongRealTermweaken @RealTerm.zero ((Nat.cast (card
                P.L.Axis + card P.L.Cell) : ℝ) + 1) w594))) (sumW (mulW 65535 (strongTest (sM
                18446744073709551616 (minusW w1532)) w1548 w543)) (mulW 65535 (strongTest (sM 2 (minusW (start
                w1465))) (plusW (step w1525)) w1438)))))) rfl))))) (sumW (mulW 74 (strongTest (sM 4 (minusW
                (step w1305))) w1298 (@strongRealTermnotLe (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) w1593 (@strongrevLe
                (@RealTerm.le (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) w1593) w246 (@RealTerm.add w1597 w1132)
                (@strongRulescompareLe false false false 0 2 (rexp ((Nat.cast P.B.b : ℝ) ^ 4)) (rexp ((Nat.cast
                P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Cell) : ℝ)) w327.1) (strongEndLT (aP (plusW w1713) (sP 2
                (plusW (step w1713)))) (minusW w1721) 2457599 (sumW (sumW (sumW (mulW 2457599 (testLE (minusW
                w1711) (plusW w1709) (@Rules.weak_le false ((Nat.cast (card P.L.Cell) : ℝ)) ((Nat.cast (P.B.b ^
                10502) : ℝ)) (@Asym.natLe (card P.L.Cell) (P.B.b ^ 10502) (cardCell P)) ((@strongRulesnat_rules
                (card P.L.Cell)).1) (@strongRealTermweaken @RealTerm.zero w641 (@strongchainSW @RealTerm.zero
                w634 w641 (strongEndLT (Pack.zeroP w878) (minusW (start w866)) 0 (sumW (mulW 10501 (strongTest
                (Pack.zeroM w878) (plusW w883) w917)) (testRev (sM 10502 (minusW w883)) (plusW (start w866))
                w819)) rfl) (@RealTerm.eqGe w641 w634 w804)))))) (sumW (mulW 42913121907272235007836159
                (strongTest (Pack.zeroM (Pack.Env.mk 171652487629089628412313600 (Pack.up
                171652487629089628412313600 (Pack.up 171652487629089628412313600 (Pack.up
                171652487629089628412313600 (Pack.up 171652487629089628412313600 (Pack.up
                171652487629089628412313600 (Pack.up 171652487629089628412313600 (Pack.up
                171652487629089628412313600 (Pack.up 171652487629089628412313600 (Pack.up
                171652487629089628412313600 (Pack.up 171652487629089628412313600 (Pack.up
                171652487629089628412313600 (Pack.up 171652487629089628412313600 1)))))))))))) w1625)) w1728
                w174)) (mulW 49151 (strongTest (sM 100 (minusW (step w1713))) (sP 70 w1728) w184)))) (sumW (mulW
                2457599 (testEq (minusW w1709) (plusW (step w1707)) w804)) (sumW (mulW 2457599 (testRev (minusW
                w1719) (plusW w1721) w327.2)) (mulW 2457599 (testEq (minusW (step w1707)) (sP 10502 (plusW (step
                w1709))) w819))))) (sumW (sumW (mulW 2457599 (testEq (minusW (step w1711)) (plusW w1707)
                w356.2)) (sumW (mulW 8603238399 (testRev (sM 3 (minusW (step w1709))) (plusW (start w1625))
                w217.2.2.1)) (mulW 131274 (strongTest (sM 65536 (minusW (start w1625))) (aP (plusW w1707) (sP
                1048576 w1728)) w1774)))) (sumW (mulW 2326324 (strongTest (sM 18446744073709551616 (minusW (step
                w1719))) (plusW w1707) w543)) (sumW (mulW 2457599 (testLE (minusW w1713) (aP (plusW (step
                w1711)) (plusW w1711)) ((@Rules.weak_mul_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 3))
                ((Nat.cast (card P.L.Cell) : ℝ))).2 (endLE (plusW w1808) (minusW (start w1794)) 0 (sumW
                (strongTest (sM 1208925819614629173657600 (minusW w1808)) (plusW (start w1794)) (strongEndLT (sP
                1208925819614629173657600 (plusW w1842)) (minusW (step w1840)) 0 (sumW (mulW 65535 (strongTest
                (sM 18446744073709551616 (minusW w1842)) (plusW w1840) (@strongchainSW w382 ((Nat.cast P.B.b :
                ℝ) ^ 3) w242 w543 (@RealTerm.eqGe w242 ((Nat.cast P.B.b : ℝ) ^ 3) w356.2)))) (strongTest (sM
                65536 (minusW w1840)) (aP (plusW (step w1840)) (sP 1048576 (plusW w1842)))
                (((@strongRuleslog_rules false (rexp ((Nat.cast P.B.b : ℝ) ^ 3))).2).1 w1391))) rfl)) (mulW
                1208925819614629173657598 (strongTest (Pack.zeroM (Pack.Env.mk 4835703278458516694630404
                (Pack.up 4835703278458516694630404 (Pack.up 4835703278458516694630404 1)) w1794)) (plusW w1808)
                w174))) rfl)))) (mulW 2457599 (strongTest (sM 2 (minusW w1707)) (plusW w1719) w1438))))))
                rfl))))) (mulW 74 (strongTest (sM 4 (minusW (start w1181))) w1298 (@strongRealTermnotLe (rexp
                ((Nat.cast P.B.b : ℝ) ^ 4)) w1889 (@strongrevLe (@RealTerm.le (rexp ((Nat.cast P.B.b : ℝ) ^ 4))
                w1889) w246 (@RealTerm.add w1893 w1132) (@strongRulescompareLe false false false 0 2 (rexp
                ((Nat.cast P.B.b : ℝ) ^ 4)) (rexp ((Nat.cast P.B.b : ℝ) ^ 3) * (Nat.cast (card P.L.Axis) : ℝ))
                w327.1) (strongEndLT (aP (plusW (step w2018)) (sP 2 (plusW w2018))) (minusW w2026) 2457599 (sumW
                (sumW (sumW (mulW 49151 (strongTest (sM 100 (minusW w2018)) (sP 70 w2030) w184)) (sumW (mulW
                45218964916486060031836159 (strongTest (Pack.zeroM (Pack.Env.mk 180875859665944273148313600
                (Pack.up 180875859665944273148313600 (Pack.up 180875859665944273148313600 (Pack.up
                180875859665944273148313600 (Pack.up 180875859665944273148313600 (Pack.up
                180875859665944273148313600 (Pack.up 180875859665944273148313600 (Pack.up
                180875859665944273148313600 (Pack.up 180875859665944273148313600 (Pack.up
                180875859665944273148313600 (Pack.up 180875859665944273148313600 (Pack.up
                180875859665944273148313600 (Pack.up 180875859665944273148313600 1)))))))))))) w1930)) w2030
                w174)) (mulW 2457599 (testEq (minusW (step w2014)) (plusW w2014) w2040)))) (sumW (mulW 2457599
                (testRev (minusW w2024) (plusW w2026) w327.2)) (sumW (mulW 2457599 (testEq (minusW w2014) (sP
                502 (plusW (step w2012))) w2056)) (mulW 2457599 (testEq (minusW w2016) (plusW w2012) w356.2)))))
                (sumW (sumW (mulW 411238399 (testRev (sM 3 (minusW (step w2012))) (plusW (start w1930))
                w217.2.2.1)) (sumW (mulW 6274 (strongTest (sM 65536 (minusW (start w1930))) (aP (plusW w2012)
                (sP 1048576 w2030)) w1774)) (mulW 2451324 (strongTest (sM 18446744073709551616 (minusW (step
                w2024))) (plusW w2012) w543)))) (sumW (mulW 2457599 (testLE (minusW (step w2016)) (plusW (step
                w2014)) (@Rules.weak_le false ((Nat.cast (card P.L.Axis) : ℝ)) ((Nat.cast (P.B.b ^ 502) : ℝ))
                (@Asym.natLe (card P.L.Axis) (P.B.b ^ 502) (cardAxis P)) ((@strongRulesnat_rules (card
                P.L.Axis)).1) (@strongRealTermweaken @RealTerm.zero w1916 (@strongchainSW @RealTerm.zero w1913
                w1916 (strongEndLT (Pack.zeroP w2106) (minusW w2109) 0 (sumW (mulW 501 (strongTest (Pack.zeroM
                w2106) (plusW (start w2094)) w917)) (testRev (sM 502 (minusW (start w2094))) (plusW w2109)
                w2056)) rfl) (@RealTerm.eqGe w1916 w1913 w2040)))))) (sumW (mulW 2457599 (testEq (minusW (step
                w2018)) (aP (plusW w2016) (plusW (step w2016))) (w2132.2.2.2.2.2.2.2.2.2.2.1 (w2132.1 w356.1
                (@strongchainWS @RealTerm.zero 1 ((Nat.cast (card P.L.Axis) : ℝ)) (@strongRealTermweaken
                @RealTerm.zero 1 w174) hyp2))))) (mulW 2457599 (strongTest (sM 2 (minusW w2012)) (plusW w2024)
                w1438)))))) rfl))))))))) rfl)))) (sumW (mulW 922337203685477580729 (strongTest (Pack.zeroM
                (Pack.Env.mk 3689348814741910324600 (Pack.up 3689348814741910324600 (Pack.up
                3689348814741910324600 (Pack.up 3689348814741910324600 (Pack.up 3689348814741910324600 (Pack.up
                3689348814741910324600 (Pack.up 3689348814741910324600 1)))))) w1089)) (plusW w2172) w174))
                (strongTest (sM 100 (minusW (step w1135))) (sP 70 (plusW w2172)) w184))) (sumW (sumW (mulW 49
                (testRev (minusW w1137) (plusW (step w1137)) w327.2)) (mulW 49 (testEq (minusW w1135) w2187
                w356.2))) (sumW (mulW 49 (strongTest (sM 18446744073709551616 (minusW w2172)) w2187 w543)) (mulW
                49 (strongTest (sM 2 (minusW (start w1089))) (plusW w1137) w1438))))) rfl))))
      _ ≤ _ := by exact (Classical.byContradiction (fun hyp0 =>
          let w48 := @Rules.L false (rexp 1000);
          let w59 := @Rules.L false 2;
          let w60 := @Rules.L false ((Nat.cast P.repCost : ℝ));
          let w66 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 105);
          let w74 := @Rules.L false ((Nat.cast P.degree : ℝ) + 1);
          let w76 := @Rules.L false ((Nat.cast P.B.b : ℝ));
          let w91 := stack 1000 (stack w48 (stack w59 (stack (@Rules.L false w60) (stack w66 (stack (@Rules.L
              false w74) (stack w76 (stack 1 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 104))
              (@Pack.Slots.nil 444800)))))))));
          let w154 := step (start w91);
          let w157 := step (step w154);
          let w159 := step (step w157);
          let w161 := plusW (step w159);
          let w163 := @strongRulesexp_false 1000;
          let w165 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w163.1;
          let w170 := step (step w159);
          let w172 := @strongRulesone_rule;
          let w181 := @strongRuleslog_two_false;
          let w200 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 105 rfl;
          let w214 := @RealTerm.scale 1000 1;
          let w219 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
          let w226 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w163.1 P.large;
          let w238 := @Rules.L false 1;
          let w239 := @Pack.Slots.nil 12;
          let w242 := stack w74 (stack w59 (stack w238 w239));
          let w256 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w242;
          let w260 := Pack.zeroM w256;
          let w261 := step (start w242);
          let w264 := @Rules.log_one_rule false;
          let w273 := stack w59 (stack 1 (@Pack.Slots.nil 676));
          let w287 := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) w273;
          let w292 := step (start w273);
          let w305 := strongEndLT (Pack.zeroP w287) (minusW (start w273)) 99 (sumW (mulW 68 (testLE (Pack.zeroM
              w287) (plusW w292) (@strongRealTermweaken @RealTerm.zero 1 w172))) (strongTest (sM 69 (minusW
              w292)) (sP 100 (plusW (start w273))) w181.1)) rfl;
          let w318 := @Pack.Slots.nil 16;
          let w335 := start (stack ((Nat.cast P.degree : ℝ) + 1) (stack ((Nat.cast P.degree : ℝ)) (stack 1
              w318)));
          let w337 := step (step w335);
          let w346 := stack ((Nat.cast P.degree : ℝ)) (stack ((Nat.cast 0 : ℝ)) (stack 1 w239));
          let w351 := step (start w346);
          let w360 := @RealTerm.eqGe ((Nat.cast 0 : ℝ)) @RealTerm.zero (@Rules.Scale.zeroLinear ((Nat.cast 0 :
              ℝ)) 1 false 1 (@Rules.Scale.nat 0));
          let w368 := @strongAsymnatLt 0 P.degree (degree_pos P);
          let w378 := @Rules.add_rule ((Nat.cast P.degree : ℝ)) 1;
          let w399 := @Asym.natLe 2 P.repCost (rep_nat P);
          let w400 := stack 2 (stack 1 w239);
          let w411 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w400;
          let w416 := step (start w400);
          let w427 := strongEndLT (Pack.zeroP w411) (minusW (start w400)) 0 (sumW (mulW 1 (strongTest
              (Pack.zeroM w411) (plusW w416) w172)) (testRev (sM 2 (minusW w416)) (plusW (start w400))
              (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)))) rfl;
          let w460 := stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 4)) (stack (@Rules.L false ((Nat.cast
              P.degree : ℝ))) (stack w60 (stack (@Rules.L false ((Nat.cast P.degree : ℝ) * Rules.L false (rexp
              ((Nat.cast P.B.b : ℝ) ^ 4)))) (stack ((Nat.cast P.B.b : ℝ) ^ 105) (stack w74 (stack w66 (stack w76
              (stack 1 (stack (@Rules.L false ((Nat.cast P.degree : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4))
              (@Pack.Slots.nil 63468531742791736906383360))))))))));
          let w532 := step (start w460);
          let w534 := plusW (step w532);
          let w536 := step (step w532);
          let w538 := step (step w536);
          let w543 := step (step w538);
          let w545 := plusW (step w543);
          let w562 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 4 rfl).2;
          let w568 := step (step w543);
          let w586 := plusW (step w536);
          let w601 := @strongRulesmul_rules false ((Nat.cast P.degree : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 4);
          let w613 := @strongchainWS @RealTerm.zero ((Nat.cast 0 : ℝ)) ((Nat.cast P.degree : ℝ)) w360 w368.1;
          let w620 := @RealTerm.scale 18446744073709551616 1;
          let w637 := stack w59 (stack w66 (stack w238 (stack 1 (@Pack.Slots.nil 4202640))));
          let w671 := Pack.Env.mk 4202640 (Pack.up 4202640 (Pack.up 4202640 (Pack.up 4202640 (Pack.up 4202640
              1)))) w637;
          let w673 := step (start w637);
          let w689 := step (step w673);
          let w708 := start (stack w59 (stack 1 (@Pack.Slots.nil 680)));
          let w750 := start (stack w66 (stack w76 (stack 1 (@Pack.Slots.nil 420424))));
          let w752 := step (step w750);
          let w806 := start (stack ((Nat.cast P.repCost : ℝ)) (stack ((Nat.cast P.degree : ℝ) * Rules.L false
              (rexp ((Nat.cast P.B.b : ℝ) ^ 4))) (stack (@Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4) ^
              P.degree)) (stack (@Rules.L false (rexp (Nat.cast P.repCost : ℝ))) w318))));
          let w812 := step (step w806);
          let w815 := @strongRulesexp_false ((Nat.cast P.repCost : ℝ));
          let w841 := stack ((Nat.cast P.degree : ℝ) + 1) (stack ((Nat.cast P.degree : ℝ)) (stack 1 w239));
          let w844 := step (start w841);
          endW (sumW (sumW (sumW (mulW 99 (testLE (minusW w154) w161 w165)) (mulW 99929 (strongTest (Pack.zeroM
              (Pack.Env.mk 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up
              444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 (Pack.up 444800 1))))))))) w91)) (plusW
              w170) w172))) (sumW (strongTest (sM 100 (minusW (step w154))) (sP 70 (plusW w170)) w181.2) (sumW
              (mulW 99 (testEq (minusW (step w170)) (sP 104 w161) ((((@strongRulesnpowLit false ((Nat.cast P.B.b
              : ℝ)) 104 rfl).2).2).1))) (mulW 99 (testRev (sM 105 (minusW (step w159))) (plusW (step w157))
              w200.2.2.1))))) (sumW (sumW (mulW 99 (testRev (minusW (start w91)) (plusW w154) w163.2)) (mulW 99
              (testRev (sM 1000 (minusW w170)) (plusW (start w91)) w219))) (sumW (mulW 99 (testLE (minusW (step
              w157)) (plusW w157) (@strongliftLe false ((Nat.cast P.B.b : ℝ) ^ 105) w60 (rep_lower P) (w200.2.1
              w226)))) (sumW (mulW 99 (testLE (minusW w159) (plusW (step w170)) (@strongliftLe false w74
              ((Nat.cast P.B.b : ℝ) ^ 104) (degree_log P) (strongEndLT (Pack.zeroP w256) (minusW (start w242)) 0
              (sumW (testLE w260 (plusW (step w261)) (@RealTerm.eqGe w238 @RealTerm.zero w264)) (sumW
              (strongTest w260 (plusW w261) w305) (testLE (aM (minusW (step w261)) (sM 1 (minusW w261))) (plusW
              (start w242)) (@strongRulescompareLe false false false 1 0 1 ((Nat.cast P.degree : ℝ) + 1) w172
              (endLE (sP 2 (plusW w337)) (minusW w335) 0 (sumW (testLE (minusW w337) (plusW (step w335)) (endLE
              (plusW (step w351)) (minusW (start w346)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12
              (Pack.up 12 (Pack.up 12 1))) w346)) (plusW w351) w360) (testLE (aM (minusW w351) (minusW (step
              w351))) (plusW (start w346)) w368.2)) rfl)) (testRev (aM (minusW (step w335)) (minusW w337))
              (plusW w335) w378)) rfl))))) rfl)))) (mulW 99 (testLE (minusW w157) (aP (plusW w159) (sP 1 (plusW
              (step w154)))) (@strongRulescompareLe false false false 0 1 w60 w74 (@strongchainSW @RealTerm.zero
              w59 w60 w305 (@strongliftLe false 2 ((Nat.cast P.repCost : ℝ)) w399 w427)) (endLE w534 (sM 2
              (minusW w538)) 860159 (sumW (sumW (sumW (mulW 15867132935697934207418367 (strongTest (Pack.zeroM
              (Pack.Env.mk 63468531742791736906383360 (Pack.up 63468531742791736906383360 (Pack.up
              63468531742791736906383360 (Pack.up 63468531742791736906383360 (Pack.up 63468531742791736906383360
              (Pack.up 63468531742791736906383360 (Pack.up 63468531742791736906383360 (Pack.up
              63468531742791736906383360 (Pack.up 63468531742791736906383360 (Pack.up 63468531742791736906383360
              (Pack.up 63468531742791736906383360 1)))))))))) w460)) w545 w172)) (mulW 860159 (testLE (minusW
              (step w536)) w534 (rep_lower P)))) (sumW (mulW 65535 (testRev (sM 105 (minusW w543)) (plusW (step
              w538)) w200.2.2.1)) (sumW (mulW 1720319 (testEq (minusW (start w460)) (sP 4 (plusW w543))
              w562.2.1)) (mulW 1720319 (testEq (minusW w536) (plusW w568) (@Rules.compareEq false ((Nat.cast
              P.degree : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4))) ((Nat.cast P.degree : ℝ) *
              (Nat.cast P.B.b : ℝ) ^ 4) (@Monomial.Proof.dist ((Nat.cast P.degree : ℝ)) (@Rules.L false (rexp
              ((Nat.cast P.B.b : ℝ) ^ 4))) ((Nat.cast P.B.b : ℝ) ^ 4) ((Nat.cast P.degree : ℝ) * Rules.L false
              (rexp ((Nat.cast P.B.b : ℝ) ^ 4))) ((Nat.cast P.degree : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4)
              (@Monomial.Proof.rfl' ((Nat.cast P.degree : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4))))
              (@Monomial.Proof.rfl' ((Nat.cast P.degree : ℝ) * (Nat.cast P.B.b : ℝ) ^ 4))
              ((@strongRulesexp_false ((Nat.cast P.B.b : ℝ) ^ 4)).2)))))))) (sumW (sumW (strongTest (sM 65536
              (minusW (step w538))) (aP w586 (sP 1048576 w545)) (((@strongRuleslog_rules false ((Nat.cast P.B.b
              : ℝ) ^ 105)).2).1 (w200.1 ((@strongRulesnat_rules P.B.b).1)))) (mulW 1720319 (testEq (minusW w568)
              (aP (plusW w532) (plusW (start w460))) (w601.2.2.2.2.2.2.2.2.2.2.1 (w601.1 w613 (w562.1 w226))))))
              (sumW (mulW 860158 (strongTest (sM 18446744073709551616 (minusW (step w543))) w586
              (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^ 105) w620 (@strongrevLe (@RealTerm.le ((Nat.cast
              P.B.b : ℝ) ^ 105) w620) w66 (@RealTerm.add w238 (@RealTerm.scale 64 w59)) (@strongRulescompareLe
              false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 105) 1 (w200.2.1 w226)) (strongEndLT (aP (plusW
              (step w673)) (sP 64 (plusW (start w637)))) (minusW w673) 9 (sumW (sumW (mulW 9 (testLE (minusW
              (step w673)) (Pack.zeroP w671) (@RealTerm.eqLe w238 @RealTerm.zero w264))) (mulW 63 (strongTest
              (sM 10 (minusW (start w637))) (sP 7 (plusW w689)) (strongEndLT (sP 10 (plusW w708)) (sM 7 (minusW
              (step w708))) 9 (strongTest (sM 100 (minusW w708)) (sP 70 (plusW (step w708))) w181.2) rfl))))
              (sumW (mulW 9 (testLE (sM 105000 (minusW w689)) (plusW w673) (endLE (sP 105000 (plusW w752))
              (minusW w750) 0 (sumW (mulW 104 (testLE (sM 1000 (minusW w752)) (plusW (step w750)) (@chainWW w214
              w48 w76 (@chainWW w214 1000 w48 (@RealTerm.eqGe 1000 w214 w219) (@RealTerm.eqGe w48 1000 w163.2))
              w165))) (testRev (sM 105 (minusW (step w750))) (plusW w750) w200.2.2.1)) rfl))) (mulW 1049551
              (strongTest (Pack.zeroM w671) (plusW w689) w172)))) rfl))))) (sumW (mulW 1720319 (strongTest
              (minusW (step w532)) (plusW w536) (@strongRulescompareLt false false false 0 0 ((Nat.cast
              P.repCost : ℝ)) ((Nat.cast P.degree : ℝ) * Rules.L false (rexp ((Nat.cast P.B.b : ℝ) ^ 4)))
              (@strongchainSW @RealTerm.zero 2 ((Nat.cast P.repCost : ℝ)) w427 w399) (strongEndLT (plusW w806)
              (minusW (step w806)) 0 (sumW (testRev (minusW w806) (plusW (step w812)) w815.2) (sumW (testEq
              (minusW w812) (plusW (step w806)) ((((@strongRulespow_rules false (rexp ((Nat.cast P.B.b : ℝ) ^
              4)) P.degree).2).2).1)) (strongTest (minusW (step w812)) (plusW w812) (@strongliftLt false (rexp
              (Nat.cast P.repCost : ℝ)) (rexp ((Nat.cast P.B.b : ℝ) ^ 4) ^ P.degree) (@strongAsymrealNLe (rexp
              ((Nat.cast P.B.b : ℝ) ^ 4) ^ P.degree) (rexp (Nat.cast P.repCost : ℝ)) hyp0) w815.1)))) rfl))))
              (mulW 1720319 (strongTest (minusW w532) (plusW w538) (@strongRulescompareLt false false false 0 0
              ((Nat.cast P.degree : ℝ)) ((Nat.cast P.degree : ℝ) + 1) w613 (strongEndLT (plusW w844) (minusW
              (start w841)) 0 (sumW (strongTest (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12
              1))) w841)) (plusW (step w844)) w172) (testRev (aM (minusW w844) (minusW (step w844))) (plusW
              (start w841)) w378)) rfl)))))))) rfl)))))))) rfl))
  · change (P.L.book.H P.variablesMat).map (MvPolynomial.aeval g.coord).toRingHom i j = _
    rw [Book.map_H, variablesMat, map_kronecker]
    simp [rep, AGL.map_symPoly]

end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

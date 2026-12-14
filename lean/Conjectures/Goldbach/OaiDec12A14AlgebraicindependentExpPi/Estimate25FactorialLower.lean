import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part014Lindemann

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.ME.Estimates
-- Arithmetic certificate for factorialLower. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 71362384635297994056782920125723327692236392200
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 214748364799

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_factorialLower
    (z : ℕ)
    (m : ℕ)
    (fac : ℕ) (he : (rc (2 ^ m)) ^ 2 ^ m / (rc fac) ≤ Real.exp (rc (2 ^ m)))
    (hp : 0 < fac)
    (evt373 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ)))) 3 (rc m))
    (evt932 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 (rc z)) :
    Real.exp ((rc (m * 2 ^ m)) / 4) ≤ (rc fac) := by
  exact (
    let raa := (rc (2 ^ m));
    let rab := (rc m);
    let rac := (rc 2);
    let rad := (rc (m * 2 ^ m));
    let rae := (rc z);
    let waa := @Rules.L false (rab);
    let wab := @Rules.L false waa;
    let wac := @Rules.L false wab;
    let wad := @Asym.costOf 1048576 1;
    let wae := @Asym.costOf 1048576 2;
    let waf := @Asym.envelope wad wae;
    let wag := @Asym.costOf 1048576 waf;
    let wah := @Asym.costOf 1048576 (rae);
    let wai := @Asym.envelope wag wah;
    let waj := @Rules.L false (rae);
    let wak := @Rules.L false waj;
    let wal := @Rules.L false 2;
    let wam := @Rules.L false wal;
    let wan := @Rules.L false (rab * Rules.L false rac);
    let wao := @Rules.L false (raa);
    let wap := @Rules.L false wao;
    let waq := @Rules.L false 1;
    let war := @Rules.L false (raa * Rules.L false raa);
    let was := stack wac (stack wab (stack waa (stack wai (stack wak (stack waj (stack (rae) (stack wam (stack wan (stack wal (stack wap (stack waq (stack war (stack 1 (stack wao (@Pack.Slots.nil kQ0)))))))))))))));
    let wat := step (start was);
    let wau := step (step wat);
    let wav := step (step wau);
    let waw := step (step wav);
    let wax := step (step waw);
    let way := step (step wax);
    let waz := step (step way);
    let waA := sP 1 (plusW wax);
    let waB := @Rules.mul_rules false (raa) wao;
    let waC := @RealTerm.zero;
    let waD := (@Rules.pow_rules false (rac) m).2;
    let waE := stack 2 (stack 1 (@Pack.Slots.nil 12));
    let waF := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waE;
    let waG := step (start waE);
    let waH := @Rules.one_rule;
    let waI := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
    let waJ := waD.1 (endLT (Pack.zeroP waF) (minusW (start waE)) 0 (sumW (mulW 1 (testLT (Pack.zeroM waF) (plusW waG) waH)) (testRev (sM 2 (minusW waG)) (plusW (start waE)) waI)) rfl);
    let waK := @Rules.nat_pow 2 m;
    let waL := @chainSW waC (rac ^ m) (raa) waJ (@RealTerm.eqGe (raa) (rac ^ m) waK);
    let waM := @Rules.L false (rac ^ m);
    let waN := @Rules.mul_rules false (rab) (@Rules.L false (rac));
    let waO := @Pack.Slots.nil 4194308;
    let waP := stack wai (stack waf waO);
    let waQ := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waP;
    let waR := step (start waP);
    let waS := stack waf (stack 1 waO);
    let waT := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waS;
    let waU := step (start waS);
    let waV := @RealTerm.reflex waf;
    let waW := endLT (Pack.zeroP waT) (minusW (start waS)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waT) (plusW waU) waH)) (testLE (sM 1048576 (minusW waU)) (plusW (start waS)) ((@Asym.costSpecs waf 1048576 1 (@Asym.envelopeLeft waf wad wae waV)).1))) rfl;
    let waX := @RealTerm.reflex wai;
    let waY := @RealTerm.weaken waC wai (endLT (Pack.zeroP waQ) (minusW (start waP)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waQ) (plusW waR) waW)) (testLE (sM 1048576 (minusW waR)) (plusW (start waP)) ((@Asym.costSpecs wai 1048576 waf (@Asym.envelopeLeft
       wai wag wah waX)).1))) rfl);
    let waZ := @chainWS waC wai (rab) waY (@Asym.wideHead false wai 3 (rab) (id evt373));
    let wba := stack wal (stack 1 (@Pack.Slots.nil 676));
    let wbb := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wba;
    let wbc := step (start wba);
    let wbd := @Rules.log_two_false;
    let wbe := waN.1 waZ (endLT (Pack.zeroP wbb) (minusW (start wba)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wbb) (plusW wbc) (@RealTerm.weaken waC 1 waH))) (testLT (sM 69 (minusW wbc)) (sP 100 (plusW (start wba))) wbd.1)) rfl);
    let wbf := @Rules.compareEq false (raa) (rac ^ m) waK;
    let wbg := waB.1 waL (@chainSW waC waM wao (@chainSW waC (rab * Rules.L false rac) waM wbe (@RealTerm.eqGe waM (rab * Rules.L false rac) waD.2.1)) (@RealTerm.eqGe wao waM wbf));
    let wbh := start (stack (rad) (stack (@Rules.L false ((rc fac))) (stack (raa * Rules.L false raa) (stack (rad * 4⁻¹) (stack (@Rules.L false (Real.exp (rad / 4))) (stack (raa) (stack (@Rules.L false (Real.exp raa)) (stack (@Rules.L false (((rc fac))⁻¹))
       (stack (@Rules.L false (raa ^ 2 ^ m)) (stack (rab * raa) (stack (@Rules.L false (raa ^ 2 ^ m * ((rc fac))⁻¹)) (@Pack.Slots.nil 152))))))))))));
    let wbi := step (step wbh);
    let wbj := step (step wbi);
    let wbk := step (step wbj);
    let wbl := step (step wbk);
    let wbm := (@Rules.pow_rules false (raa) (2 ^ m)).2;
    let wbn := @Rules.inv_rules false ((rc fac));
    let wbo := @chainWS waC ((rc 0)) ((rc fac)) (@RealTerm.eqGe ((rc 0)) waC (@Rules.Scale.zeroLinear ((rc 0)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0 (fac) hp).1);
    let wbp := step (step wbl);
    let wbq := @Rules.mul_rules false (raa ^ 2 ^ m) (((rc fac))⁻¹);
    let wbr := wbq.1 (wbm.1 waL) (wbn.2.1 wbo);
    let wbs := @RealTerm.scale 2 (raa * Rules.L false raa);
    let wbt := @Rules.L false (rab * raa);
    let wbu := stack (@Rules.L false (rab * rac ^ m)) (stack wbt (stack wam (stack wan (stack waM (stack wal (stack wap (stack waq (stack war (stack wao (stack waa (@Pack.Slots.nil 44)))))))))));
    let wbv := step (start wbu);
    let wbw := step (step wbv);
    let wbx := step (step wbw);
    let wby := step (step wbx);
    let wbz := @Rules.log_one_rule false;
    let wbA := step (step wby);
    let wbB := @Rules.compareEq false wao (rab * Rules.L false rac) (@eqComp wao waM (rab * Rules.L false rac) (@eqFlip waM wao (@eqFlip wao waM wbf)) waD.2.1);
    let wbC := waN.2.2.2.2.2.2.2.2.2.2.1 wbe;
    let wbD := @Rules.mul_rules false (rab) (rac ^ m);
    let wbE := waB.2.2.2.2.2.2.2.2.2.2.1 wbg;
    let wbF := stack wal (stack 1 (@Pack.Slots.nil 1352));
    let wbG := step (start wbF);
    let wbH := @Rules.compareLt false false false 0 1 1 wal waH (endLT (plusW wbG) (sM 2 (minusW (start wbF))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wbG)) (sP 100 (plusW (start wbF))) wbd.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352
       (Pack.up 1352 1)) wbF)) (plusW wbG) waH))) rfl);
    let wbI := Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))) was);
    let wbJ := @Asym.wideTail false wai 2 (rab) (id evt373);
    let wbK := @Asym.wideTail false wai 1 waa wbJ;
    let wbL := sP 1048576 (plusW waz);
    let wbM := @RealTerm.weaken waC waf waW;
    let wbN := @Asym.wideTail false waf 2 (rae) (id evt932);
    let wbO := @RealTerm.scale kQ1 1;
    let wbP := @Rules.L false wak;
    let wbQ := @Asym.wideTail false waf 1 waj wbN;
    let wbR := stack wbP (stack wal (stack waq (stack 1 (@Pack.Slots.nil 83888720))));
    let wbS := step (start wbR);
    let wbT := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wbR;
    let wbU := step (step wbS);
    let wbV := start (stack wal (stack 1 (@Pack.Slots.nil 680)));
    let wbW := start (stack waf (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wbX := step (step wbW);
    Classical.byContradiction (fun hB1166 => endW (sumW (sumW (sumW (mulW 49 (testLE (minusW (step way)) (aP (plusW (step waz)) waA) (@Rules.compareLe false false false 0 1 (raa * Rules.L false raa) (raa) wbg (endLE (plusW wbi) (sM 2 (minusW (step wbj))) 1
       (sumW (sumW (sumW (mulW 3 (testEq (minusW wbk) (plusW (step wbj)) ((@Rules.exp_false (raa)).2))) (mulW 3 (testEq (minusW wbj) (plusW (step wbi)) ((@Rules.exp_false (rad / 4)).2)))) (sumW (mulW 3 (testRev (minusW wbi) (plusW wbl) wbm.2.1)) (sumW (mulW 3
       (testRev (nM (plusW (step wbh))) (plusW (step wbk)) wbn.1)) (testEq (sM 4 (minusW (step wbi))) (plusW wbh) (@Rules.Scale.linear (rad * 4⁻¹) (rad) false 1 3 (@Rules.Scale.right (rad) (4⁻¹) false 1 4 (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat
       4)))))))) (sumW (sumW (testEq (minusW wbh) (plusW (step wbl)) (@Rules.nat_mul m (2 ^ m))) (mulW 3 (testLT (minusW (step wbh)) (plusW wbj) (@liftLt false ((rc fac)) (Real.exp (rad / 4)) (@Asym.realNLe (Real.exp (rad / 4)) ((rc fac)) hB1166) wbo)))) (sumW
       (mulW 3 (testLE (minusW wbp) (plusW wbk) (@liftLe false (raa ^ 2 ^ m * ((rc fac))⁻¹) (Real.exp raa) he wbr))) (sumW (mulW 3 (testRev (aM (minusW wbl) (minusW (step wbk))) (plusW wbp) (wbq.2.2.2.2.2.2.2.2.2.2.1 wbr))) (testLT (minusW (step wbl)) (sP 2
       (plusW wbi)) (@RealTerm.notLe wbs (rab * raa) (@revLe (@RealTerm.le wbs (rab * raa)) (@RealTerm.add war (@RealTerm.scale 1 wal)) wbt (@Rules.compareLe false false false 1 0 (raa * Rules.L false raa) (rab * raa) wbg) (endLT (plusW wbv) (aM (minusW (step
       wby)) (sM 1 (minusW wbx))) 0 (sumW (sumW (sumW (testRev (Pack.zeroM (Pack.Env.mk 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 (Pack.up 44 1))))))))))) wbu)) (plusW wby) wbz)
       (testRev (minusW (step wbw)) (plusW wbA) wbf)) (sumW (testRev (minusW wbw) (plusW (step wbx)) wbB) (testEq (minusW wbv) (plusW (start wbu)) (@Rules.compareEq false (rab * raa) (rab * rac ^ m) (@Monomial.Proof.dist (rab) (raa) (rac ^ m) (rab * raa) (rab
       * rac ^ m) (@Monomial.Proof.rfl' (rab * raa)) (@Monomial.Proof.rfl' (rab * rac ^ m)) waK))))) (sumW (sumW (testRev (aM (minusW (step wbA)) (minusW (step wbv))) (plusW wbw) wbC) (testEq (minusW (start wbu)) (aP (plusW (step wbA)) (plusW (step wbw)))
       (wbD.2.2.2.2.2.2.2.2.2.2.1 (wbD.1 waZ waJ)))) (sumW (testRev (aM (minusW wbA) (minusW (step wbx))) (plusW (step wby)) wbE) (testLT (minusW wby) (aP (plusW (step wbv)) (sP 1 (plusW wbx))) wbH)))) rfl)))))))) rfl)))) (sumW (mulW
       17840596158824498497754088008727288850258329529 (testLT wbI (plusW waz) waH)) (mulW 49 (testRev wbI (plusW way) wbz)))) (sumW (sumW (testLT (sM 100 (minusW wax)) (sP 70 (plusW waz)) wbd.2) (mulW kQ2 (testLT (minusW wau) (plusW (start was))
       (@Asym.wideHead false wai 0 wac (@Asym.wideTail false wai 0 wab wbK))))) (sumW (mulW 49 (testRev (minusW (step waw)) (plusW (step wax)) wbB)) (mulW kQ2 (testLE (sM 1048576 (minusW (step wav))) (plusW wau) ((@Asym.costSpecs wai 1048576 (rae)
       (@Asym.envelopeRight wai wag wah waX)).1)))))) (sumW (sumW (sumW (mulW 225179981368524799 (testLT (sM 65536 (minusW wav)) (aP (plusW (step wav)) wbL) (((@Rules.log_rules false (rae)).2).1 ((@Rules.nat_rules z).1)))) (mulW 14757395258967641292799 (testLT
       (sM 65536 (minusW (step wau))) (aP (plusW wav) wbL) (((@Rules.log_rules false waj).2).1 (@RealTerm.weaken waC waj (@chainWS waC waf waj wbM (@Asym.wideHead false waf 2 waj wbN))))))) (sumW (mulW 49 (testLT (sM 65536 (minusW wat)) (aP (plusW (step wat))
       wbL) (((@Rules.log_rules false waa).2).1 (@RealTerm.weaken waC waa (@chainWS waC wai waa waY (@Asym.wideHead false wai 2 waa wbJ)))))) (mulW 3276799 (testLT (sM 65536 (minusW (start was))) (aP (plusW wat) wbL) (((@Rules.log_rules false wab).2).1
       (@RealTerm.weaken waC wab (@chainWS waC wai wab waY (@Asym.wideHead false wai 1 wab wbK)))))))) (sumW (sumW (mulW 49 (testRev (aM (minusW (step wat)) (minusW waw)) (plusW (step waw)) wbC)) (mulW 49 (testRev (aM (minusW (step waz)) (minusW (step wax)))
       (plusW (step way)) wbE))) (sumW (mulW 49 (testLT (minusW way) (aP (plusW waw) waA) wbH)) (mulW 967140655691703339764940799 (testLT (sM kQ1 (minusW waz)) (plusW (step wau)) (@RealTerm.notLe wak wbO (@revLe (@RealTerm.le wak wbO) wbP (@RealTerm.add waq
       (@RealTerm.scale 64 wal)) (@Rules.compareLe false false false 0 64 wak 1 (@chainWS waC waf wak wbM (@Asym.wideHead false waf 1 wak wbQ))) (endLT (aP (plusW (step wbS)) (sP 64 (plusW wbS))) (minusW (start wbR)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step
       wbS)) (Pack.zeroP wbT) (@RealTerm.eqLe waq waC wbz))) (mulW 63 (testLT (sM 10 (minusW wbS)) (sP 7 (plusW wbU)) (endLT (sP 10 (plusW wbV)) (sM 7 (minusW (step wbV))) 9 (testLT (sM 100 (minusW wbV)) (sP 70 (plusW (step wbV))) wbd.2) rfl)))) (sumW (mulW 9
       (testLT (sM 2097152 (minusW wbU)) (plusW (start wbR)) (@chainWS (@RealTerm.scale 2097152 1) waf wbP (endLE (sP 2097152 (plusW wbX)) (minusW wbW) 0 (sumW (mulW 1048575 (testLE (sM 2 (minusW wbX)) (plusW (step wbW)) (@RealTerm.eqGe 2 (@RealTerm.scale 2 1)
       waI))) (testLE (sM 1048576 (minusW (step wbW))) (plusW wbW) ((@Asym.costSpecs waf 1048576 2 (@Asym.envelopeRight waf wad wae waV)).1))) rfl) (@Asym.wideHead false waf 0 wbP (@Asym.wideTail false waf 0 wak wbQ))))) (mulW 20971071 (testLT (Pack.zeroM wbT)
       (plusW wbU) waH)))) rfl))))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

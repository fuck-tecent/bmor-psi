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
-- Arithmetic certificate for totalError. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 10396762048685810903036733600
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 2170618320
private abbrev kQ3 : ℕ := 1039644974923419001563497542275801200086385295552855775641600
private abbrev kQ4 : ℕ := 20792899498468380031199501761739423460459985024729703514112
private abbrev kQ5 : ℕ := 15863723372244552636210064185071429668540689730233968100
private abbrev kQ6 : ℕ := 7737125245533626718093311999
private abbrev kQ7 : ℕ := 1717986918399
private abbrev kQ8 : ℕ := 61897001964269013744746495999
private abbrev kQ9 : ℕ := 112589990684262399
private abbrev kQ10 : ℕ := 154742504910672534361341951
private abbrev kQ11 : ℕ := 34359738367
private abbrev kQ12 : ℕ := 1237940039285380274890735615
private abbrev kQ13 : ℕ := 118059162071741130342399
private abbrev kQ14 : ℕ := 944473296573929042739199

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_totalError
    (z : ℕ)
    (m : ℕ)
    (core : ℝ)
    (hc : 0 < core ∧ core ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) ^ 3)
    (evt426 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) 3 (rc z))
    (evt498 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)) (@Asym.costOf 1048576 (Rules.L false ((Nat.cast (8 * z ^ 53) : ℝ) + 1) * (Nat.cast (z ^ 40) : ℝ))))) 3 (rc m)) :
    0 < ((rc (2 ^ m)) + 1) ^ 2 ^ m * (((rc (8 * z ^ 53)) + 1) ^ (z ^ 40 * 2 ^ m) * core) ∧ ((rc (2 ^ m)) + 1) ^ 2 ^ m * (((rc (8 * z ^ 53)) + 1) ^ (z ^ 40 * 2 ^ m) * core) ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) ^ 2 := by
  exact (
    let count8 : ℕ := z ^ 40 * 2 ^ m;
    let raa := (rc (2 ^ m));
    let rab := (rc z);
    let rac := (rc (8 * z ^ 53));
    let rad := (rc m);
    let rae := (rc (z ^ 40));
    let raf := (rc (m * 2 ^ m));
    let rag := (rc count8);
    let rah := (rc (z ^ 53));
    let rai := (rc 2);
    let raj := (rc 8);
    let waa := stack ((rac + 1) ^ count8 * core) (@Pack.Slots.nil 4);
    let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
    let wac := @RealTerm.zero;
    let wad := @Rules.mul_rules false ((raa + 1) ^ 2 ^ m) ((rac + 1) ^ count8 * core);
    let wae := @Rules.pow_rules false (raa + 1) (2 ^ m);
    let waf := @Pack.Slots.nil 12;
    let wag := stack (raa) (stack (raa + 1) (stack 1 waf));
    let wah := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wag;
    let wai := step (start wag);
    let waj := Pack.zeroM wah;
    let wak := @Rules.nat_rules (2 ^ m);
    let wal := @Rules.one_rule;
    let wam := @Rules.add_rule (raa) 1;
    let wan := endLT (Pack.zeroP wah) (minusW wai) 0 (sumW (testLE waj (plusW (start wag)) wak.1) (sumW (testLT waj (plusW (step wai)) wal) (testRev (aM (minusW (start wag)) (minusW (step wai))) (plusW wai) wam))) rfl;
    let wao := @Rules.mul_rules false ((rac + 1) ^ count8) core;
    let wap := (@Rules.pow_rules false (rac + 1) count8).2;
    let waq := stack (rac + 1) (stack (rac) (stack 1 waf));
    let war := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waq;
    let was := Pack.zeroM war;
    let wat := step (start waq);
    let wau := @Rules.add_rule (rac) 1;
    let wav := @Rules.L false (rab ^ 43);
    let waw := @Rules.L false (rad);
    let wax := @Rules.L false (rab);
    let way := @Rules.L false wax;
    let waz := @Rules.L false 2;
    let waA := @Rules.L false waz;
    let waB := @Rules.L false (rad * Rules.L false rai);
    let waC := @Rules.L false (raa + 1);
    let waD := @Rules.L false waC;
    let waE := @Rules.L false (rad * rab ^ 43);
    let waF := @Rules.L false 1;
    let waG := stack wav (stack waw (stack way (stack waA (stack wax (stack waB (stack waD (stack waE (stack waz (stack waF (stack 1 (@Pack.Slots.nil kQ0)))))))))));
    let waH := step (start waG);
    let waI := step (step waH);
    let waJ := step (step waI);
    let waK := step (step waJ);
    let waL := step (step waK);
    let waM := plusW (step waL);
    let waN := @Rules.log_two_false;
    let waO := Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))) waG;
    let waP := @Rules.log_one_rule false;
    let waQ := @Rules.npowLit false (rab) 43 rfl;
    let waR := @Asym.costOf 1048576 1;
    let waS := @Asym.costOf 1048576 waA;
    let waT := @Rules.Scale.K false 8 1;
    let waU := @Asym.costOf 1048576 waT;
    let waV := @Asym.envelope waS waU;
    let waW := @Asym.envelope waR waV;
    let waX := @Pack.Slots.nil 4194308;
    let waY := stack waW (stack 1 waX);
    let waZ := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waY;
    let wba := step (start waY);
    let wbb := @RealTerm.reflex waW;
    let wbc := endLT (Pack.zeroP waZ) (minusW (start waY)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waZ) (plusW wba) wal)) (testLE (sM 1048576 (minusW wba)) (plusW (start waY)) ((@Asym.costSpecs waW 1048576 1 (@Asym.envelopeLeft waW waR waV wbb)).1))) rfl;
    let wbd := @RealTerm.weaken wac waW wbc;
    let wbe := @Asym.wideTail false waW 2 (rab) (id evt426);
    let wbf := @Asym.wideHead false waW 2 wax wbe;
    let wbg := ((@Rules.log_rules false wax).2).1 (@RealTerm.weaken wac wax (@chainWS wac waW wax wbd wbf));
    let wbh := @Rules.mul_rules false (rad) (@Rules.L false (rai));
    let wbi := @Asym.costOf 1048576 waW;
    let wbj := @Asym.costOf 1048576 (rac + 1);
    let wbk := @Asym.costOf 1048576 (Rules.L false (rac + 1) * rae);
    let wbl := @Asym.envelope wbj wbk;
    let wbm := @Asym.envelope wbi wbl;
    let wbn := stack wbm (stack waW waX);
    let wbo := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbn;
    let wbp := step (start wbn);
    let wbq := @RealTerm.reflex wbm;
    let wbr := @RealTerm.weaken wac wbm (endLT (Pack.zeroP wbo) (minusW (start wbn)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbo) (plusW wbp) wbc)) (testLE (sM 1048576 (minusW wbp)) (plusW (start wbn)) ((@Asym.costSpecs wbm 1048576 waW (@Asym.envelopeLeft
       wbm wbi wbl wbq)).1))) rfl);
    let wbs := @chainWS wac wbm (rad) wbr (@Asym.wideHead false wbm 3 (rad) (id evt498));
    let wbt := stack waz (stack 1 (@Pack.Slots.nil 676));
    let wbu := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wbt;
    let wbv := step (start wbt);
    let wbw := endLT (Pack.zeroP wbu) (minusW (start wbt)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wbu) (plusW wbv) (@RealTerm.weaken wac 1 wal))) (testLT (sM 69 (minusW wbv)) (sP 100 (plusW (start wbt))) waN.1)) rfl;
    let wbx := wbh.2.2.2.2.2.2.2.2.2.2.1 (wbh.1 wbs wbw);
    let wby := @Rules.mul_rules false (rad) (rab ^ 43);
    let wbz := wby.1 wbs (waQ.2.1 (@chainWS wac waW (rab) wbd (@Asym.wideHead false waW 3 (rab) (id evt426))));
    let wbA := wby.2.2.2.2.2.2.2.2.2.2.1 wbz;
    let wbB := stack waz (stack 1 (@Pack.Slots.nil 80));
    let wbC := step (start wbB);
    let wbD := start (stack waz (stack 1 (@Pack.Slots.nil 680)));
    let wbE := endLT (sP 10 (plusW wbD)) (sM 7 (minusW (step wbD))) 9 (testLT (sM 100 (minusW wbD)) (sP 70 (plusW (step wbD))) waN.2) rfl;
    let wbF := @RealTerm.scale kQ1 1;
    let wbG := @Rules.L false way;
    let wbH := @Asym.wideTail false waW 1 wax wbe;
    let wbI := stack wbG (stack waz (stack waF (stack 1 (@Pack.Slots.nil kQ2))));
    let wbJ := step (start wbI);
    let wbK := Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 1)))) wbI;
    let wbL := step (step wbJ);
    let wbM := start (stack wbG (stack waW (stack 1 (@Pack.Slots.nil 217055432))));
    let wbN := step (step wbM);
    let wbO := start (stack waW (stack waT (stack 1 (@Pack.Slots.nil 1287651728))));
    let wbP := step (step wbO);
    let wbQ := @Rules.Scale.K false 2 1;
    let wbR := start (stack wbQ (stack waT (stack 1 (@Pack.Slots.nil 2428))));
    let wbS := step (step wbR);
    let wbT := start (stack waz (stack wbQ (stack 1 (@Pack.Slots.nil 1076))));
    let wbU := step (step wbT);
    let wbV := @Asym.envelopeRight waW waR waV wbb;
    let wbW := @RealTerm.notLe way wbF (@revLe (@RealTerm.le way wbF) wbG (@RealTerm.add waF (@RealTerm.scale 64 waz)) (@Rules.compareLe false false false 0 64 way 1 (@chainWS wac waW way wbd (@Asym.wideHead false waW 1 way wbH))) (endLT (aP (plusW (step wbJ))
       (sP 64 (plusW wbJ))) (minusW (start wbI)) 249 (sumW (sumW (mulW 249 (testLE (minusW (step wbJ)) (Pack.zeroP wbK) (@RealTerm.eqLe waF wac waP))) (mulW 1599 (testLT (sM 10 (minusW wbJ)) (sP 7 (plusW wbL)) wbE))) (sumW (mulW 9 (testLT (sM 54263808 (minusW
       wbL)) (sP 25 (plusW (start wbI))) (endLT (sP 54263808 (plusW wbN)) (sM 25 (minusW wbM)) 0 (sumW (testLT (sM 54263808 (minusW wbN)) (sP 25 (plusW (step wbM))) (endLT (sP 54263808 (plusW wbP)) (sM 25 (minusW wbO)) 3 (sumW (mulW 1048575 (testLT (sM 207
       (minusW wbP)) (sP 100 (plusW (step wbO))) (endLT (sP 207 (plusW wbS)) (sM 100 (minusW (step wbR))) 0 (sumW (mulW 2 (testLT (sM 69 (minusW wbS)) (sP 100 (plusW wbR)) (endLT (sP 69 (plusW wbU)) (sM 100 (minusW (step wbT))) 0 (sumW (testLT (sM 69 (minusW
       wbU)) (sP 100 (plusW wbT)) waN.1) (mulW 99 (testRev (minusW wbT) (plusW (step wbT)) (@Rules.Scale.K2 false)))) rfl))) (mulW 99 (testRev (sM 3 (minusW wbR)) (plusW (step wbR)) (@Rules.Scale.Kpower false 8 3 2 rfl)))) rfl))) (mulW 99 (testLE (sM 1048576
       (minusW (step wbO))) (plusW wbO) ((@Asym.costSpecs waW 1048576 waT (@Asym.envelopeRight waW waS waU wbV)).1)))) rfl)) (mulW 24 (testLT (minusW (step wbM)) (plusW wbM) (@Asym.wideHead false waW 0 wbG (@Asym.wideTail false waW 0 way wbH))))) rfl))) (mulW
       542626879 (testLT (Pack.zeroM wbK) (plusW wbL) wal)))) rfl));
    let wbX := sP 1 (plusW (step waK));
    let wbY := @Rules.L false waw;
    let wbZ := @Rules.L false wbY;
    let wca := @Rules.L false (rab ^ 53);
    let wcb := stack (raj * rah) (stack (Rules.L false (rac + 1) * rae) (stack waE (stack (rad * rab ^ 43) (stack (rac) (stack wbZ (stack wbY (stack wav (stack waw (stack wbm (stack way (stack wax (stack (rac + 1) (stack waD (stack wca (stack waC (stack (rab ^
       53) (stack waz (stack (rah) (stack 1 (@Pack.Slots.nil kQ3))))))))))))))))))));
    let wcc := step (start wcb);
    let wcd := step (step wcc);
    let wce := step (step wcd);
    let wcf := step (step wce);
    let wcg := step (step wcf);
    let wch := step (step wcg);
    let wci := step (step wch);
    let wcj := step (step wci);
    let wck := @Asym.envelopeRight wbm wbi wbl wbq;
    let wcl := (@Asym.costSpecs wbm 1048576 (Rules.L false (rac + 1) * rae) (@Asym.envelopeRight wbm wbj wbk wck)).1;
    let wcm := step (step wcj);
    let wcn := step (step wcm);
    let wco := @Asym.wideTail false wbm 2 (rad) (id evt498);
    let wcp := @Asym.wideTail false wbm 1 waw wco;
    let wcq := @Asym.wideHead false wbm 0 wbZ (@Asym.wideTail false wbm 0 wbY wcp);
    let wcr := @Rules.nat_mul 8 (z ^ 53);
    let wcs := @Rules.Scale.linear (raj * rah) (rah) false 8 0 (@Rules.Scale.left (raj) (rah) false 8 1 (@Rules.Scale.nat 8));
    let wct := @Rules.nat_pow z 53;
    let wcu := (((@Rules.npowLit false (rab) 53 rfl).2).2).1;
    let wcv := (@Asym.costSpecs wbm 1048576 (rac + 1) (@Asym.envelopeLeft wbm wbj wbk wck)).1;
    let wcw := sP 1048576 (plusW wcn);
    let wcx := ((@Rules.log_rules false (rab ^ 53)).2).1 (@chainWW wac (rah) (rab ^ 53) ((@Rules.nat_rules (z ^ 53)).1) (@RealTerm.eqLe (rah) (rab ^ 53) wct));
    let wcy := ((@Rules.log_rules false waw).2).1 (@RealTerm.weaken wac waw (@chainWS wac wbm waw wbr (@Asym.wideHead false wbm 2 waw wco)));
    let wcz := ((@Rules.log_rules false wbY).2).1 (@RealTerm.weaken wac wbY (@chainWS wac wbm wbY wbr (@Asym.wideHead false wbm 1 wbY wcp)));
    let wcA := stack waC (stack waz (stack waF waf));
    let wcB := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcA;
    let wcC := Pack.zeroM wcB;
    let wcD := step (start wcA);
    let wcE := start (stack (raa) (stack (raa + 1) (stack 1 (@Pack.Slots.nil 16))));
    let wcF := step (step wcE);
    let wcG := minusW (step wcE);
    let wcH := (@Rules.pow_rules false (rai) m).2;
    let wcI := stack 2 (stack 1 waf);
    let wcJ := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wcI;
    let wcK := step (start wcI);
    let wcL := @Rules.nat_pow 2 m;
    let wcM := @chainSW wac (rai ^ m) (raa) (wcH.1 (endLT (Pack.zeroP wcJ) (minusW (start wcI)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wcJ) (plusW wcK) wal)) (testRev (sM 2 (minusW wcK)) (plusW (start wcI)) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat
       2)))) rfl)) (@RealTerm.eqGe (raa) (rai ^ m) wcL);
    let wcN := testLE (minusW wcF) (plusW wcE) (wak.2 wcM);
    let wcO := plusW (step wcE);
    let wcP := endLT (Pack.zeroP wcB) (minusW (start wcA)) 0 (sumW (testLE wcC (plusW (step wcD)) (@RealTerm.eqGe waF wac waP)) (sumW (testLT wcC (plusW wcD) wbw) (testLE (aM (minusW (step wcD)) (sM 1 (minusW wcD))) (plusW (start wcA)) (@Rules.compareLe false
       false false 1 0 1 (raa + 1) wal (endLE (sP 2 (plusW wcF)) wcG 0 (sumW wcN (testRev (aM (minusW wcE) (minusW wcF)) wcO wam)) rfl))))) rfl;
    let wcQ := @RealTerm.add waC (Rules.L false (rac + 1) * rae);
    let wcR := @RealTerm.add (raa * Rules.L false (raa + 1)) (Rules.L false (rac + 1) * (rae * raa));
    let wcS := @Monomial.Proof.single (raa);
    let wcT := @Rules.L false (rac + 1);
    let wcU := @Monomial.Proof.single wcT;
    let wcV := @Monomial.Proof.single (rae);
    let wcW := @Monomial.Proof.takeL wcT 1 (rae * 1) (rae * 1) (@Monomial.Proof.left (rae * 1));
    let wcX := @Monomial.Proof.single (rad);
    let wcY := @Monomial.Proof.single (rab ^ 43);
    let wcZ := @Monomial.Proof.left (rab ^ 43 * 1);
    let wda := start (stack (raa * Rules.L false (raa + 1)) (stack (-(rab ^ 43 * raf)) (stack (@Rules.L false ((rac + 1) ^ count8 * core)) (stack (@Rules.L false ((raa + 1) ^ 2 ^ m)) (stack (@Rules.L false ((raa + 1) ^ 2 ^ m * ((rac + 1) ^ count8 * core)))
       (stack (@Rules.L false (Real.exp (-(rab ^ 43 * raf)) ^ 2)) (stack (@Rules.L false (Real.exp (-(rab ^ 43 * raf)))) (stack (@Rules.L false (Real.exp (-(rab ^ 43 * raf)) ^ 3)) (stack (rag * Rules.L false (rac + 1)) (stack (Rules.L false (rac + 1) * (rae *
       raa)) (stack (rab ^ 43 * (rad * raa)) (stack (rab ^ 43 * raf) (stack (@Rules.L false core) (stack (@Rules.L false ((rac + 1) ^ count8)) (@Pack.Slots.nil 64)))))))))))))));
    let wdb := step (step wda);
    let wdc := step (step wdb);
    let wdd := step (step wdc);
    let wde := step (step wdd);
    let wdf := step (step wde);
    let wdg := step (step wdf);
    let wdh := (@Rules.npowLit false (Real.exp (-(rab ^ 43 * raf))) 2 rfl).2;
    let wdi := @Rules.exp_false (-(rab ^ 43 * raf));
    let wdj := @Monomial.Proof.single (rag);
    let wdk := wad.2.2.2.2.2;
    let wdl := stack (raj * rah) (stack (Rules.L false (rac + 1) * rae) (stack waE (stack (rad * rab ^ 43) (stack (rac) (stack wbZ (stack wbY (stack wav (stack waw (stack wbm (stack way (stack wax (stack (rac + 1) (stack wca (stack waC (stack (rab ^ 53) (stack
       (rah) (stack 1 (@Pack.Slots.nil kQ4))))))))))))))))));
    let wdm := step (start wdl);
    let wdn := step (step wdm);
    let wdo := step (step wdn);
    let wdp := step (step wdo);
    let wdq := step (step wdp);
    let wdr := step (step wdq);
    let wds := step (step wdr);
    let wdt := step (step wds);
    let wdu := step (step wdt);
    let wdv := sP 1048576 (plusW wdu);
    let wdw := (@Rules.nat_rules m).1;
    let wdx := stack (raj * rah) (stack waA (stack waB (stack (rac) (stack (rad * Rules.L false rai) (stack (@Rules.L false (rai ^ m)) (stack wbZ (stack wbY (stack waw (stack wbm (stack way (stack (rac + 1) (stack wax (stack waW (stack (@Rules.L false (raa))
       (stack wca (stack waC (stack waz (stack (rab ^ 53) (stack (rah) (stack 1 (@Pack.Slots.nil kQ5)))))))))))))))))))));
    let wdy := step (start wdx);
    let wdz := step (step wdy);
    let wdA := step (step wdz);
    let wdB := step (step wdA);
    let wdC := step (step wdB);
    let wdD := step (step wdC);
    let wdE := step (step wdD);
    let wdF := step (step wdE);
    let wdG := plusW (step wdD);
    let wdH := step (step wdF);
    let wdI := step (step wdH);
    let wdJ := plusW (step wdI);
    let wdK := plusW (step wdz);
    let wdL := minusW (step wdI);
    let wdM := sP 1048576 wdJ;
    And.intro (Classical.byContradiction (fun hB185 => endW (sumW (testLE (minusW (start waa)) (Pack.zeroP wab) (@RealTerm.notLt wac ((rac + 1) ^ count8 * core) (@revLt (@RealTerm.lt wac ((rac + 1) ^ count8 * core)) wac ((raa + 1) ^ 2 ^ m * ((rac + 1) ^ count8
       * core)) (wad.1 (wae.2.1 wan)) (@Asym.realNLt 0 ((raa + 1) ^ 2 ^ m * ((rac + 1) ^ count8 * core)) hB185)))) (testLT (Pack.zeroM wab) (plusW (start waa)) (wao.1 (wap.1 (endLT (Pack.zeroP war) (minusW (start waq)) 0 (sumW (testLE was (plusW wat)
       ((@Rules.nat_rules (8 * z ^ 53)).1)) (sumW (testLT was (plusW (step wat)) wal) (testRev (aM (minusW wat) (minusW (step wat))) (plusW (start waq)) wau))) rfl)) hc.1))) rfl)) (Classical.byContradiction (fun hB2436 =>
    let wdN := @Asym.realNLe ((raa + 1) ^ 2 ^ m * ((rac + 1) ^ count8 * core)) (Real.exp (-(rab ^ 43 * raf)) ^ 2) hB2436;
    let wdO := @chainWS wac (Real.exp (-(rab ^ 43 * raf)) ^ 2) ((raa + 1) ^ 2 ^ m * ((rac + 1) ^ count8 * core)) ((@Rules.powEvenRules (Real.exp (-(rab ^ 43 * raf))) 2 (@Rules.powEven 1)).1) wdN;
    let wdP := @RealTerm.notLe wcQ (rad * rab ^ 43) (@revLe (@RealTerm.le wcQ (rad * rab ^ 43)) wcR (rab ^ 43 * (rad * raa)) (@Project.posLe (raa) wcQ (rad * rab ^ 43) wcR (rab ^ 43 * (rad * raa)) (@Monomial.Proof.add (raa) waC (Rules.L false (rac + 1) * rae)
       (raa * Rules.L false (raa + 1)) (Rules.L false (rac + 1) * (rae * raa)) (@Monomial.Proof.rfl' (raa * Rules.L false (raa + 1))) (@Monomial.Proof.join (raa * (Rules.L false (rac + 1) * rae)) (Rules.L false (rac + 1) * (rae * raa)) (raa * (Rules.L false
       (rac + 1) * (rae * 1))) (@Monomial.Proof.merge (raa) (Rules.L false (rac + 1) * rae) (raa * 1) (Rules.L false (rac + 1) * (rae * 1)) (raa * (Rules.L false (rac + 1) * (rae * 1))) wcS (@Monomial.Proof.merge wcT (rae) (Rules.L false (rac + 1) * 1) (rae *
       1) (Rules.L false (rac + 1) * (rae * 1)) wcU wcV wcW) (@Monomial.Proof.takeL (raa) 1 (Rules.L false (rac + 1) * (rae * 1)) (Rules.L false (rac + 1) * (rae * 1)) (@Monomial.Proof.left (Rules.L false (rac + 1) * (rae * 1))))) (@Monomial.Proof.merge wcT
       (rae * raa) (Rules.L false (rac + 1) * 1) (raa * (rae * 1)) (raa * (Rules.L false (rac + 1) * (rae * 1))) wcU (@Monomial.Proof.merge (rae) (raa) (rae * 1) (raa * 1) (raa * (rae * 1)) wcV wcS (@Monomial.Proof.takeR (raa) (rae * 1) 1 (rae * 1)
       (@Monomial.Proof.right (rae * 1)))) (@Monomial.Proof.takeR (raa) (Rules.L false (rac + 1) * 1) (rae * 1) (Rules.L false (rac + 1) * (rae * 1)) wcW)))) (@Monomial.Proof.join (raa * (rad * rab ^ 43)) (rab ^ 43 * (rad * raa)) (rad * (raa * (rab ^ 43 * 1)))
       (@Monomial.Proof.merge (raa) (rad * rab ^ 43) (raa * 1) (rad * (rab ^ 43 * 1)) (rad * (raa * (rab ^ 43 * 1))) wcS (@Monomial.Proof.merge (rad) (rab ^ 43) (rad * 1) (rab ^ 43 * 1) (rad * (rab ^ 43 * 1)) wcX wcY (@Monomial.Proof.takeL (rad) 1 (rab ^ 43 *
       1) (rab ^ 43 * 1) wcZ)) (@Monomial.Proof.takeR (rad) (raa * 1) (rab ^ 43 * 1) (raa * (rab ^ 43 * 1)) (@Monomial.Proof.takeL (raa) 1 (rab ^ 43 * 1) (rab ^ 43 * 1) wcZ))) (@Monomial.Proof.merge (rab ^ 43) (rad * raa) (rab ^ 43 * 1) (rad * (raa * 1)) (rad
       * (raa * (rab ^ 43 * 1))) wcY (@Monomial.Proof.merge (rad) (raa) (rad * 1) (raa * 1) (rad * (raa * 1)) wcX wcS (@Monomial.Proof.takeL (rad) 1 (raa * 1) (raa * 1) (@Monomial.Proof.left (raa * 1)))) (@Monomial.Proof.takeR (rad) (rab ^ 43 * 1) (raa * 1)
       (raa * (rab ^ 43 * 1)) (@Monomial.Proof.takeR (raa) (rab ^ 43 * 1) 1 (rab ^ 43 * 1) (@Monomial.Proof.right (rab ^ 43 * 1)))))) wcM) (endLT (plusW wdf) (aM (minusW wda) (minusW (step wde))) 0 (sumW (sumW (sumW (testLE (minusW wdg) (plusW (step wdd))
       (@liftLe false core (Real.exp (-(rab ^ 43 * raf)) ^ 3) hc.2 hc.1)) (sumW (testEq (minusW (step wdd)) (sP 3 (plusW wdd)) ((((@Rules.npowLit false (Real.exp (-(rab ^ 43 * raf))) 3 rfl).2).2).1)) (testRev (sM 2 (minusW wdd)) (plusW (step wdc)) wdh.2.1)))
       (sumW (testEq (minusW wdd) (plusW (step wda)) wdi.2) (sumW (testEq (minusW (step wdb)) (plusW wda) wae.2.2.1) (testEq (minusW (step wda)) (minusW (step wdf)) (@Rules.neg_rule (rab ^ 43 * raf)))))) (sumW (sumW (testEq (minusW (step wdg)) (plusW wde)
       wap.2.1) (sumW (testRev (minusW wdf) (plusW (step wdf)) (@Monomial.Proof.dist (rab ^ 43) (raf) (rad * raa) (rab ^ 43 * raf) (rab ^ 43 * (rad * raa)) (@Monomial.Proof.rfl' (rab ^ 43 * raf)) (@Monomial.Proof.rfl' (rab ^ 43 * (rad * raa))) (@Rules.nat_mul
       m (2 ^ m)))) (testEq (minusW wde) (plusW (step wde)) (@Monomial.Proof.dist wcT (rag) (rae * raa) (rag * Rules.L false (rac + 1)) (Rules.L false (rac + 1) * (rae * raa)) (@Monomial.Proof.join (Rules.L false (rac + 1) * rag) (rag * Rules.L false (rac +
       1)) (rag * (Rules.L false (rac + 1) * 1)) (@Monomial.Proof.merge wcT (rag) (Rules.L false (rac + 1) * 1) (rag * 1) (rag * (Rules.L false (rac + 1) * 1)) wcU wdj (@Monomial.Proof.takeR (rag) (Rules.L false (rac + 1) * 1) 1 (Rules.L false (rac + 1) * 1)
       (@Monomial.Proof.right (Rules.L false (rac + 1) * 1)))) (@Monomial.Proof.merge (rag) wcT (rag * 1) (Rules.L false (rac + 1) * 1) (rag * (Rules.L false (rac + 1) * 1)) wdj wcU (@Monomial.Proof.takeL (rag) 1 (Rules.L false (rac + 1) * 1) (Rules.L false
       (rac + 1) * 1) (@Monomial.Proof.left (Rules.L false (rac + 1) * 1))))) (@Monomial.Proof.rfl' (Rules.L false (rac + 1) * (rae * raa))) (@Rules.nat_mul (z ^ 40) (2 ^ m)))))) (sumW (testLT (minusW (step wdc)) (plusW wdc) (@liftLt false (Real.exp (-(rab ^
       43 * raf)) ^ 2) ((raa + 1) ^ 2 ^ m * ((rac + 1) ^ count8 * core)) wdN (wdh.1 wdi.1))) (sumW (testEq (minusW wdc) (aP (plusW (step wdb)) (plusW wdb)) (wdk.2.2.2.2.2.1 wdO)) (testEq (minusW wdb) (aP (plusW (step wdg)) (plusW wdg))
       (wao.2.2.2.2.2.2.2.2.2.2.1 (@RealTerm.notLe ((rac + 1) ^ count8 * core) wac (@revLe (@RealTerm.le ((rac + 1) ^ count8 * core) wac) ((raa + 1) ^ 2 ^ m * ((rac + 1) ^ count8 * core)) wac (wdk.1 (wae.1 (@RealTerm.weaken wac (raa + 1) wan))) wdO))))))))
       rfl));
    endW (sumW (sumW (sumW (testLT (sM 100 (minusW (step waK))) (sP 70 waM) waN.2) (mulW 2599190512171452723363839929 (testLT (Pack.zeroM waO) waM wal))) (sumW (mulW 49 (testEq (minusW waL) (Pack.zeroP waO) waP)) (sumW (mulW 49 (testRev (sM 43 (minusW (step
       waI))) (plusW (start waG)) waQ.2.2.1)) (mulW 2149 (testLT (sM 65536 (minusW (step waH))) (aP (plusW (step waI)) (sP 1048576 waM)) wbg))))) (sumW (sumW (mulW 49 (testEq (minusW waJ) (aP (plusW waH) (plusW waI)) wbx)) (sumW (mulW 49 (testRev (aM (minusW
       waH) (minusW (start waG))) (plusW waK) wbA)) (mulW 49 (testLT (minusW waI) (plusW waL) (@Rules.compareLt false false false 0 0 waz 1 wbw (endLT (plusW (start wbB)) (minusW wbC) 9 (sumW (testLT (sM 10 (minusW (start wbB))) (sP 7 (plusW wbC)) wbE) (mulW 2
       (testLT (Pack.zeroM (Pack.Env.mk 80 (Pack.up 80 (Pack.up 80 1)) wbB)) (plusW wbC) wal))) rfl)))))) (sumW (mulW 140902399 (testLT (sM kQ1 (minusW (step waL))) (plusW (step waH)) wbW)) (sumW (mulW 49 (testLT (minusW waK) (aP (plusW (step waJ)) wbX)
       (@Rules.compareLt false false false 0 1 (rad * rab ^ 43) waC wbz (endLT (plusW wcd) (sM 2 (minusW wcj)) 26214399 (sumW (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW wcc)) (plusW wcg) wcl)) (mulW
       259911243730854750151347216774627003089189992316564453457919 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3
       (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 1)))))))))))))))))))) wcb)) (plusW wcn) wal))) (sumW (mulW 17179869183 (testLT (sM 100 (minusW wcm)) (sP 70 (plusW wcn)) waN.2)) (sumW (mulW
       7378697629483820646399 (testLT (minusW wcg) (plusW wce) wcq)) (mulW kQ6 (testRev (aM (minusW (step wcd)) (minusW wcn)) (plusW (step wch)) wau))))) (sumW (sumW (mulW kQ7 (testRev (sM 43 (minusW wch)) (plusW wcf) waQ.2.2.1)) (mulW kQ6 (testRev (minusW
       (start wcb)) (plusW (step wcd)) wcr))) (sumW (mulW kQ6 (testRev (sM 8 (minusW (step wcm))) (plusW (start wcb)) wcs)) (sumW (mulW kQ8 (testRev (minusW (step wcj)) (plusW (step wcm)) wct)) (mulW 4056481920730334084775706361855999 (testRev (sM 53 (minusW
       wch)) (plusW (step wci)) wcu)))))) (sumW (sumW (sumW (mulW 7378697629483820646374 (testLE (sM 1048576 (minusW (step wch))) (plusW wcg) wcv)) (mulW kQ8 (testLT (sM 65536 (minusW (step wci))) (aP (plusW (step wcj)) wcw) wcx))) (sumW (mulW
       214993541798707706493186310615859199 (testLT (sM 65536 (minusW (step wcg))) (aP (plusW wch) wcw) wbg)) (sumW (mulW kQ7 (testLT (sM 65536 (minusW (step wce))) (aP (plusW (step wcf)) wcw) wcy)) (mulW kQ9 (testLT (sM 65536 (minusW wce)) (aP (plusW (step
       wce)) wcw) wcz))))) (sumW (sumW (mulW kQ7 (testRev (aM (minusW (step wcf)) (minusW wcf)) (plusW (step wcc)) wbA)) (mulW 14089816755320108252737458052520948531199 (testLT (sM kQ1 (minusW wcn)) (plusW (step wcg)) wbW))) (sumW (mulW 26214399 (testLT (sM
       65536 (minusW wci)) (aP (plusW wcj) wcw) (((@Rules.log_rules false waC).2).1 (@RealTerm.weaken wac waC wcP)))) (sumW (mulW 26214399 (testLT (minusW wcd) (aP (plusW wcj) (plusW wcc)) wdP)) (mulW kQ7 (testLE (minusW (step wcc)) (aP (plusW wci) (sP 1
       (plusW wcm))) (@Rules.compareLe false false false 0 1 (rad * rab ^ 43) waC wbz (endLE (plusW wdn) (sM 2 (minusW (step wds))) 524287 (sumW (sumW (sumW (sumW (testLE (sM 1048576 (minusW wdm)) (plusW wdq) wcl) (mulW
       5198224874617095003009332064548389926483100617140713029631 (testLT (Pack.zeroM (Pack.Env.mk kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4
       (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 1)))))))))))))))))) wdl)) (plusW wdu) wal))) (sumW (mulW 147573952589676412927 (testLT (minusW wdq) (plusW wdo) wcq)) (mulW kQ10 (testRev (aM (minusW (step wdn)) (minusW wdu))
       (plusW (step wdr)) wau)))) (sumW (sumW (mulW kQ11 (testRev (sM 43 (minusW wdr)) (plusW wdp) waQ.2.2.1)) (mulW kQ10 (testRev (minusW (start wdl)) (plusW (step wdn)) wcr))) (sumW (mulW kQ10 (testRev (sM 8 (minusW (step wdt))) (plusW (start wdl)) wcs))
       (sumW (mulW kQ12 (testRev (minusW wdt) (plusW (step wdt)) wct)) (mulW 81129638414606681695239249330175 (testRev (sM 53 (minusW wdr)) (plusW wds) wcu)))))) (sumW (sumW (sumW (mulW 147573952589676412926 (testLE (sM 1048576 (minusW (step wdr))) (plusW wdq)
       wcv)) (mulW kQ12 (testLT (sM 65536 (minusW wds)) (aP (plusW wdt) wdv) wcx))) (sumW (mulW 4299870835974154129849157683249151 (testLT (sM 65536 (minusW (step wdq))) (aP (plusW wdr) wdv) wbg)) (mulW kQ11 (testLT (sM 65536 (minusW (step wdo))) (aP (plusW
       (step wdp)) wdv) wcy)))) (sumW (sumW (mulW 2251799813685247 (testLT (sM 65536 (minusW wdo)) (aP (plusW (step wdo)) wdv) wcz)) (mulW kQ11 (testRev (aM (minusW (step wdp)) (minusW wdp)) (plusW (step wdm)) wbA))) (sumW (mulW 524287 (testLT (sM 65536
       (minusW (step wdm))) (aP (plusW wdn) wdv) (((@Rules.log_rules false (rad * rab ^ 43)).2).1 (wby.2.2.2.2.1 wdw (waQ.1 ((@Rules.nat_rules z).1)))))) (sumW (mulW 281796335106402165053794397929416425471 (testLT (sM kQ1 (minusW wdu)) (plusW (step wdq)) wbW))
       (mulW 1048575 (testLT (minusW wdn) (aP (plusW (step wds)) (plusW wdm)) wdP))))))) rfl))))))))) rfl)))) (mulW 49 (testLE (minusW (step waJ)) (aP (plusW waJ) wbX) (@Rules.compareLe false false false 0 1 waC (rad * Rules.L false rai) wcP (endLE (plusW
       (step wdF)) (sM 2 (minusW (step wdz))) 399 (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW wdE) wdG wbf)) (mulW 3965930843061138155397621502897445781802903483842559719 (testLT (Pack.zeroM (Pack.Env.mk kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up
       kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 1))))))))))))))))))))) wdx))
       wdJ wal))) (sumW (mulW 3 (testLT (sM 100 (minusW wdH)) (sP 70 wdJ) waN.2)) (sumW (mulW kQ9 (testLT (minusW wdC) (plusW (step wdA)) wcq)) (mulW 399 (testEq (minusW (step wdE)) (plusW wdA) (@Rules.compareEq false (raa) (rai ^ m) wcL)))))) (sumW (sumW
       (mulW 399 (testEq (minusW wdA) wdK wcH.2.1)) (mulW kQ13 (testRev (aM (minusW wdz) wdL) (plusW wdD) wau))) (sumW (mulW kQ13 (testRev (minusW (start wdx)) (plusW wdz) wcr)) (sumW (mulW kQ13 (testRev (sM 8 (minusW wdI)) (plusW (start wdx)) wcs)) (mulW kQ14
       (testRev (minusW (step wdH)) (plusW wdI) wct)))))) (sumW (sumW (sumW (mulW 61897001964269013744956211199 (testRev (sM 53 (minusW (step wdD))) (plusW wdF) wcu)) (mulW 24 (testLE (sM 1048576 (nM (plusW wdy))) (plusW wdE) ((@Asym.costSpecs waW 1048576 waA
       (@Asym.envelopeLeft waW waS waU wbV)).2)))) (sumW (mulW kQ9 (testLE (sM 1048576 (minusW wdD)) (plusW wdC) wcv)) (sumW (mulW kQ14 (testLT (sM 65536 (minusW wdF)) (aP (plusW (step wdH)) wdM) wcx)) (mulW 3280541104106257728482679193574 (testLT (sM 65536
       (minusW (step wdC))) (aP wdG wdM) wbg))))) (sumW (sumW (mulW 26214399 (testLT (sM 65536 (minusW wdB)) (aP (plusW (step wdB)) wdM) wcy)) (sumW (mulW kQ7 (testLT (sM 65536 (minusW (step wdA))) (aP (plusW wdB) wdM) wcz)) (mulW 26214399 (testRev (aM (minusW
       (step wdB)) (minusW wdy)) (plusW (step wdy)) wbx)))) (sumW (mulW 399 (testLT (sM 65536 (minusW (step wdy))) (aP wdK wdM) (((@Rules.log_rules false (rad * Rules.L false rai)).2).1 (wbh.2.2.2.2.1 wdw (@RealTerm.weaken wac waz wbw))))) (sumW (mulW
       214993541798707706493840863630131199 (testLT (sM kQ1 wdL) (plusW (step wdC)) wbW)) (mulW 399 (testLE (minusW (step wdF)) (aP (plusW (step wdE)) (sP 1 (plusW wdH))) (@Rules.compareLe false false false 0 1 (raa + 1) (raa) wan (endLE wcO (sM 2 (minusW
       wcE)) 0 (sumW (testEq wcG (aP (plusW wcE) (plusW wcF)) wam) wcN) rfl))))))))) rfl)))))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

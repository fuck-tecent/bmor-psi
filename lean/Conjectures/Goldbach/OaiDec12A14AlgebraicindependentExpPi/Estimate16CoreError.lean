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
-- Arithmetic certificate for coreError. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 4309552204638424027433904861876360159592765092961168936072485478000
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 2170618320
private abbrev kQ3 : ℕ := 120892581961462917477176600
private abbrev kQ4 : ℕ := 3359274090604807914148373305755700
private abbrev kQ5 : ℕ := 4258450795097256944104649072993650618507651562227854962445516900
private abbrev kQ6 : ℕ := 16814990719160671985864022353937747148799
private abbrev kQ7 : ℕ := 466709746381762435481599
private abbrev kQ8 : ℕ := 32072049558945983859756512156057499
private abbrev kQ9 : ℕ := 1658060799
private abbrev kQ10 : ℕ := 16814990719160671985864022245275074559999
private abbrev kQ11 : ℕ := 839818522651201977763139201269619
private abbrev kQ12 : ℕ := 45526653337599
private abbrev kQ13 : ℕ := 16615603477431494057177887701493350399
private abbrev kQ14 : ℕ := 461175638717156556799
private abbrev kQ15 : ℕ := 31691748576033580889087462604749
private abbrev kQ16 : ℕ := 16615603477431494057177887594119167999

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_coreError
    (z : ℕ)
    (m : ℕ)
    (err : ℝ)
    (he : 0 < err ∧ err ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) ^ 4)
    (evt629 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) (@Asym.costOf 1048576 (2 ^ (8 * z ^ 53)))) 3 (rc m))
    (evt847 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))) 3 (rc z)) :
    0 < 2 ^ (8 * z ^ 53) * (Real.exp (-((rc z) ^ 44 * (rc (m * 2 ^ m)))) + err) ∧ 2 ^ (8 * z ^ 53) * (Real.exp (-((rc z) ^ 44 * (rc (m * 2 ^ m)))) + err) ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) ^ 3 := by
  exact (
    let count6 : ℕ := 8 * z ^ 53;
    let raa := (rc z);
    let rab := (rc (m * 2 ^ m));
    let rac := (rc m);
    let rad := (rc (z ^ 53));
    let rae := (rc count6);
    let raf := (rc (2 ^ m));
    let rag := (rc 2);
    let rah := (rc 8);
    let waa := @Pack.Slots.nil 12;
    let wab := stack (2 ^ count6 * err) (stack (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) (stack (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err)) waa));
    let wac := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wab;
    let wad := Pack.zeroM wac;
    let wae := step (start wab);
    let waf := @Rules.mul_rules false (2 ^ count6) (Real.exp (-(raa ^ 44 * rab)));
    let wag := @Rules.pow_rules false 2 count6;
    let wah := stack 2 (stack 1 waa);
    let wai := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wah;
    let waj := step (start wah);
    let wak := @Rules.one_rule;
    let wal := endLT (Pack.zeroP wai) (minusW (start wah)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wai) (plusW waj) wak)) (testRev (sM 2 (minusW waj)) (plusW (start wah)) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)))) rfl;
    let wam := wag.2.1 wal;
    let wan := @Rules.exp_false (-(raa ^ 44 * rab));
    let wao := waf.1 wam wan.1;
    let wap := @Rules.mul_rules false (2 ^ count6) err;
    let waq := wap.1 wam he.1;
    let war := @Rules.add_rule (Real.exp (-(raa ^ 44 * rab))) err;
    let was := @Monomial.Proof.dist (2 ^ count6) (Real.exp (-(raa ^ 44 * rab)) + err) (@RealTerm.add (Real.exp (-(raa ^ 44 * rab))) err) (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err)) (@RealTerm.add (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) (2 ^ count6
       * err)) (@Monomial.Proof.rfl' (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err))) (@Monomial.Proof.add (2 ^ count6) (Real.exp (-(raa ^ 44 * rab))) err (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) (2 ^ count6 * err) (@Monomial.Proof.rfl' (2 ^ count6 *
       Real.exp (-(raa ^ 44 * rab)))) (@Monomial.Proof.rfl' (2 ^ count6 * err))) war;
    let wat := @Rules.L false (rac * Rules.L false rag);
    let wau := @Rules.L false (rag ^ m);
    let wav := @Rules.L false (raa ^ 53);
    let waw := @Rules.L false (rac * raf);
    let wax := @Rules.L false (raa ^ 43);
    let way := @Rules.L false (Real.exp (-(raa ^ 44 * rab)));
    let waz := @Rules.L false 2;
    let waA := @Rules.L false waz;
    let waB := @Rules.L false (2 ^ count6);
    let waC := @Rules.Scale.K false 8 1;
    let waD := @Rules.L false waC;
    let waE := @Rules.L false (Rules.L false 2 * raa ^ 53);
    let waF := @Rules.L false (Real.exp (-(raa ^ 43 * rab)) ^ 3);
    let waG := @Rules.L false (Real.exp (-(raa ^ 43 * rab)));
    let waH := @Rules.L false (rac);
    let waI := @Rules.L false waH;
    let waJ := @Rules.L false waI;
    let waK := @Rules.L false (Rules.L false 2 * rad);
    let waL := @Rules.L false (rac * rag ^ m);
    let waM := @Asym.costOf 1048576 1;
    let waN := @Asym.costOf 1048576 waC;
    let waO := @Asym.envelope waM waN;
    let waP := @Asym.costOf 1048576 waO;
    let waQ := @Asym.costOf 1048576 (2 ^ count6);
    let waR := @Asym.envelope waP waQ;
    let waS := @Rules.L false (raa);
    let waT := @Rules.L false waS;
    let waU := @Rules.L false (raa ^ 43 * (rac * raf));
    let waV := @Rules.L false (2 ^ count6 * Real.exp (-(raa ^ 44 * rab)));
    let waW := @Rules.L false 1;
    let waX := stack (raa ^ 43 * (rac * raf)) (stack (Rules.L false 2 * (rah * rad)) (stack wat (stack (rac * Rules.L false rag) (stack wau (stack wav (stack waw (stack (raa ^ 44 * rab) (stack wax (stack (-(raa ^ 44 * rab)) (stack way (stack waA (stack (raa ^
       43 * rab) (stack (rae * Rules.L false 2) (stack (-(raa ^ 43 * rab)) (stack waB (stack waD (stack waE (stack (2 ^ count6) (stack waF (stack waG (stack waJ (stack waI (stack waH (stack waK (stack waL (stack waR (stack waT (stack waU (stack waS (stack waV
       (stack waz (stack (Rules.L false 2 * rad) (stack waW (stack 1 (@Pack.Slots.nil kQ0)))))))))))))))))))))))))))))))))));
    let waY := step (start waX);
    let waZ := step (step waY);
    let wba := step (step waZ);
    let wbb := step (step wba);
    let wbc := step (step wbb);
    let wbd := step (step wbc);
    let wbe := step (step wbd);
    let wbf := step (step wbe);
    let wbg := step (step wbf);
    let wbh := step (step wbg);
    let wbi := step (step wbh);
    let wbj := step (step wbi);
    let wbk := step (step wbj);
    let wbl := step (step wbk);
    let wbm := step (step wbl);
    let wbn := step (step wbm);
    let wbo := step (step wbn);
    let wbp := plusW (step wbo);
    let wbq := @Rules.log_two_false;
    let wbr := Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up
       kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       1))))))))))))))))))))))))))))))))))) waX);
    let wbs := @Rules.log_one_rule false;
    let wbt := @Asym.wideTail false waR 2 (rac) (id evt629);
    let wbu := @Asym.wideTail false waR 1 waH wbt;
    let wbv := @Asym.wideHead false waR 0 waJ (@Asym.wideTail false waR 0 waI wbu);
    let wbw := (@Rules.npowLit false (Real.exp (-(raa ^ 43 * rab))) 3 rfl).2;
    let wbx := @Rules.exp_false (-(raa ^ 43 * rab));
    let wby := plusW (step wbd);
    let wbz := @Rules.neg_rule (raa ^ 43 * rab);
    let wbA := @Rules.npowLit false (raa) 43 rfl;
    let wbB := (@Rules.npowLit false (raa) 53 rfl).2;
    let wbC := (@Rules.pow_rules false (rag) m).2;
    let wbD := @Monomial.Proof.single waz;
    let wbE := @Monomial.Proof.single (rae);
    let wbF := @Monomial.Proof.rfl' (Rules.L false 2 * (rah * rad));
    let wbG := @Monomial.Proof.dist waz (rae) (rah * rad) (rae * Rules.L false 2) (Rules.L false 2 * (rah * rad)) (@Monomial.Proof.join (Rules.L false 2 * rae) (rae * Rules.L false 2) (Rules.L false 2 * (rae * 1)) (@Monomial.Proof.merge waz (rae) (Rules.L
       false 2 * 1) (rae * 1) (Rules.L false 2 * (rae * 1)) wbD wbE (@Monomial.Proof.takeL waz 1 (rae * 1) (rae * 1) (@Monomial.Proof.left (rae * 1)))) (@Monomial.Proof.merge (rae) waz (rae * 1) (Rules.L false 2 * 1) (Rules.L false 2 * (rae * 1)) wbE wbD
       (@Monomial.Proof.takeR waz (rae * 1) 1 (rae * 1) (@Monomial.Proof.right (rae * 1))))) wbF (@Rules.nat_mul 8 (z ^ 53));
    let wbH := @Rules.nat_mul m (2 ^ m);
    let wbI := @Monomial.Proof.dist (raa ^ 43) (rab) (rac * raf) (raa ^ 43 * rab) (raa ^ 43 * (rac * raf)) (@Monomial.Proof.rfl' (raa ^ 43 * rab)) (@Monomial.Proof.rfl' (raa ^ 43 * (rac * raf))) wbH;
    let wbJ := @Rules.nat_pow 2 m;
    let wbK := @Rules.compareEq false (rac * raf) (rac * rag ^ m) (@Monomial.Proof.dist (rac) (raf) (rag ^ m) (rac * raf) (rac * rag ^ m) (@Monomial.Proof.rfl' (rac * raf)) (@Monomial.Proof.rfl' (rac * rag ^ m)) wbJ);
    let wbL := @Monomial.Proof.rfl' (Rules.L false 2 * rad);
    let wbM := @Monomial.Proof.dist waz (rah * rad) (@RealTerm.scale 8 (rad)) (Rules.L false 2 * (rah * rad)) (@RealTerm.scale 8 (Rules.L false 2 * rad)) wbF (@Monomial.Proof.scale waz 8 (rad) (Rules.L false 2 * rad) wbL) (@Rules.Scale.linear (rah * rad) (rad)
       false 8 0 (@Rules.Scale.left (rah) (rad) false 8 1 (@Rules.Scale.nat 8)));
    let wbN := @Rules.compareEq false (Rules.L false 2 * rad) (Rules.L false 2 * raa ^ 53) (@Monomial.Proof.dist waz (rad) (raa ^ 53) (Rules.L false 2 * rad) (Rules.L false 2 * raa ^ 53) wbL (@Monomial.Proof.rfl' (Rules.L false 2 * raa ^ 53)) (@Rules.nat_pow z
       53));
    let wbO := @RealTerm.reflex waR;
    let wbP := (@Asym.costSpecs waR 1048576 (2 ^ count6) (@Asym.envelopeRight waR waP waQ wbO)).1;
    let wbQ := sP 1048576 wbp;
    let wbR := @RealTerm.zero;
    let wbS := @Pack.Slots.nil 4194308;
    let wbT := stack waO (stack 1 wbS);
    let wbU := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbT;
    let wbV := step (start wbT);
    let wbW := @RealTerm.reflex waO;
    let wbX := endLT (Pack.zeroP wbU) (minusW (start wbT)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbU) (plusW wbV) wak)) (testLE (sM 1048576 (minusW wbV)) (plusW (start wbT)) ((@Asym.costSpecs waO 1048576 1 (@Asym.envelopeLeft waO waM waN wbW)).1))) rfl;
    let wbY := @RealTerm.weaken wbR waO wbX;
    let wbZ := @Asym.wideTail false waO 2 (raa) (id evt847);
    let wca := ((@Rules.log_rules false waS).2).1 (@RealTerm.weaken wbR waS (@chainWS wbR waO waS wbY (@Asym.wideHead false waO 2 waS wbZ)));
    let wcb := stack waR (stack waO wbS);
    let wcc := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wcb;
    let wcd := step (start wcb);
    let wce := @RealTerm.weaken wbR waR (endLT (Pack.zeroP wcc) (minusW (start wcb)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wcc) (plusW wcd) wbX)) (testLE (sM 1048576 (minusW wcd)) (plusW (start wcb)) ((@Asym.costSpecs waR 1048576 waO (@Asym.envelopeLeft
       waR waP waQ wbO)).1))) rfl);
    let wcf := ((@Rules.log_rules false waH).2).1 (@RealTerm.weaken wbR waH (@chainWS wbR waR waH wce (@Asym.wideHead false waR 2 waH wbt)));
    let wcg := ((@Rules.log_rules false waI).2).1 (@RealTerm.weaken wbR waI (@chainWS wbR waR waI wce (@Asym.wideHead false waR 1 waI wbu)));
    let wch := ((@Rules.log_rules false (2 ^ count6)).2).1 (wag.1 (@RealTerm.weaken wbR 2 wal));
    let wci := @Rules.mul_rules false (rac) (@Rules.L false (rag));
    let wcj := @chainWS wbR waR (rac) wce (@Asym.wideHead false waR 3 (rac) (id evt629));
    let wck := stack waz (stack 1 (@Pack.Slots.nil 676));
    let wcl := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wck;
    let wcm := step (start wck);
    let wcn := endLT (Pack.zeroP wcl) (minusW (start wck)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wcl) (plusW wcm) (@RealTerm.weaken wbR 1 wak))) (testLT (sM 69 (minusW wcm)) (sP 100 (plusW (start wck))) wbq.1)) rfl;
    let wco := wci.2.2.2.2.2.2.2.2.2.2.1 (wci.1 wcj wcn);
    let wcp := @RealTerm.weaken wbR waz wcn;
    let wcq := ((@Rules.log_rules false (rac * Rules.L false rag)).2).1 (wci.2.2.2.2.1 ((@Rules.nat_rules m).1) wcp);
    let wcr := waf.2.2.2.2.2.2.2.2.2.2.1 wao;
    let wcs := @Rules.mul_rules false (rac) (rag ^ m);
    let wct := wcs.2.2.2.2.2.2.2.2.2.2.1 (wcs.1 wcj (wbC.1 wal));
    let wcu := @Rules.mul_rules false waz (raa ^ 53);
    let wcv := @chainWS wbR waO (raa) wbY (@Asym.wideHead false waO 3 (raa) (id evt847));
    let wcw := wcu.2.2.2.2.2.2.2.2.2.2.1 (wcu.1 wcn (wbB.1 wcv));
    let wcx := @Rules.mul_rules false (raa ^ 43) (rac * raf);
    let wcy := wcx.2.2.2.2;
    let wcz := ((@Rules.log_rules false (raa ^ 43 * (rac * raf))).2).1 (wcy.1 (wbA.1 ((@Rules.nat_rules z).1)) (@chainWW wbR (rab) (rac * raf) ((@Rules.nat_rules (m * 2 ^ m)).1) (@RealTerm.eqLe (rab) (rac * raf) wbH)));
    let wcA := ((@Rules.log_rules false (Rules.L false 2 * rad)).2).1 ((((((@Rules.mul_rules false waz (rad)).2).2).2).2).1 wcp ((@Rules.nat_rules (z ^ 53)).1));
    let wcB := (@Rules.mul_rules false (rac) (raf)).1 wcj (@chainSW wbR (rag ^ m) (raf) (wbC.1 wal) (@RealTerm.eqGe (raf) (rag ^ m) wbJ));
    let wcC := wcy.2.2.2.2.2.2.1 (wcx.1 (wbA.2.1 wcv) wcB);
    let wcD := @RealTerm.scale kQ1 1;
    let wcE := @Rules.L false waT;
    let wcF := @Asym.wideTail false waO 1 waS wbZ;
    let wcG := stack wcE (stack waz (stack waW (stack 1 (@Pack.Slots.nil kQ2))));
    let wcH := step (start wcG);
    let wcI := Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 1)))) wcG;
    let wcJ := step (step wcH);
    let wcK := start (stack waz (stack 1 (@Pack.Slots.nil 680)));
    let wcL := endLT (sP 10 (plusW wcK)) (sM 7 (minusW (step wcK))) 9 (testLT (sM 100 (minusW wcK)) (sP 70 (plusW (step wcK))) wbq.2) rfl;
    let wcM := start (stack wcE (stack waO (stack 1 (@Pack.Slots.nil 217055432))));
    let wcN := step (step wcM);
    let wcO := start (stack waO (stack waC (stack 1 (@Pack.Slots.nil 1287651728))));
    let wcP := step (step wcO);
    let wcQ := @Rules.Scale.K false 2 1;
    let wcR := start (stack wcQ (stack waC (stack 1 (@Pack.Slots.nil 2428))));
    let wcS := step (step wcR);
    let wcT := start (stack wcQ (stack waz (stack 1 (@Pack.Slots.nil 1076))));
    let wcU := step (step wcT);
    let wcV := @Rules.Scale.K2 false;
    let wcW := @Rules.Scale.Kpower false 8 3 2 rfl;
    let wcX := endLT (sP 207 (plusW wcS)) (sM 100 (minusW (step wcR))) 0 (sumW (mulW 2 (testLT (sM 69 (minusW wcS)) (sP 100 (plusW wcR)) (endLT (sP 69 (plusW wcU)) (sM 100 (minusW wcT)) 0 (sumW (testLT (sM 69 (minusW wcU)) (sP 100 (plusW (step wcT))) wbq.1)
       (mulW 99 (testRev (minusW (step wcT)) (plusW wcT) wcV))) rfl))) (mulW 99 (testRev (sM 3 (minusW wcR)) (plusW (step wcR)) wcW))) rfl;
    let wcY := @RealTerm.notLe waT wcD (@revLe (@RealTerm.le waT wcD) wcE (@RealTerm.add waW (@RealTerm.scale 64 waz)) (@Rules.compareLe false false false 0 64 waT 1 (@chainWS wbR waO waT wbY (@Asym.wideHead false waO 1 waT wcF))) (endLT (aP (plusW (step wcH))
       (sP 64 (plusW wcH))) (minusW (start wcG)) 249 (sumW (sumW (mulW 249 (testLE (minusW (step wcH)) (Pack.zeroP wcI) (@RealTerm.eqLe waW wbR wbs))) (mulW 1599 (testLT (sM 10 (minusW wcH)) (sP 7 (plusW wcJ)) wcL))) (sumW (mulW 9 (testLT (sM 54263808 (minusW
       wcJ)) (sP 25 (plusW (start wcG))) (endLT (sP 54263808 (plusW wcN)) (sM 25 (minusW wcM)) 0 (sumW (testLT (sM 54263808 (minusW wcN)) (sP 25 (plusW (step wcM))) (endLT (sP 54263808 (plusW wcP)) (sM 25 (minusW wcO)) 3 (sumW (mulW 1048575 (testLT (sM 207
       (minusW wcP)) (sP 100 (plusW (step wcO))) wcX)) (mulW 99 (testLE (sM 1048576 (minusW (step wcO))) (plusW wcO) ((@Asym.costSpecs waO 1048576 waC (@Asym.envelopeRight waO waM waN wbW)).1)))) rfl)) (mulW 24 (testLT (minusW (step wcM)) (plusW wcM)
       (@Asym.wideHead false waO 0 wcE (@Asym.wideTail false waO 0 waT wcF))))) rfl))) (mulW 542626879 (testLT (Pack.zeroM wcI) (plusW wcJ) wak)))) rfl));
    let wcZ := stack waC (stack 1 (@Pack.Slots.nil 1228));
    let wda := step (start wcZ);
    let wdb := @Rules.compareLt false false false 1 0 1 waC wak (endLT (sP 2 (plusW wda)) (minusW (start wcZ)) 99 (sumW (testLT (sM 207 (minusW wda)) (sP 100 (plusW (start wcZ))) wcX) (mulW 6 (testLT (Pack.zeroM (Pack.Env.mk 1228 (Pack.up 1228 (Pack.up 1228
       1)) wcZ)) (plusW wda) wak))) rfl);
    let wdc := stack wcQ (stack waC (@Pack.Slots.nil 16));
    let wdd := Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 1)) wdc;
    let wde := step (start wdc);
    let wdf := stack waC (stack waz (stack 1 (@Pack.Slots.nil 31040)));
    let wdg := step (start wdf);
    let wdh := plusW (step wdg);
    let wdi := start (stack wcQ (stack waC (stack 1 (@Pack.Slots.nil 244))));
    let wdj := step (step wdi);
    let wdk := start (stack wcQ (stack waz (stack 1 (@Pack.Slots.nil 108))));
    let wdl := step (step wdk);
    let wdm := @Rules.compareLt false false false 0 2 waC waz (endLT (Pack.zeroP wdd) (minusW wde) 0 (sumW (mulW 2 (testLT (Pack.zeroM wdd) (plusW (start wdc)) (@chainSW wbR waz wcQ wcn (@RealTerm.eqGe wcQ waz wcV)))) (testRev (sM 3 (minusW (start wdc)))
       (plusW wde) wcW)) rfl) (endLT (plusW (start wdf)) (sM 4 (minusW wdg)) 999 (sumW (mulW 99 (testLT (sM 10 (minusW (start wdf))) (sP 21 wdh) (endLT (sP 10 (plusW (step wdi))) (sM 21 (minusW wdj)) 0 (sumW (mulW 2 (testLT (sM 10 (minusW wdi)) (sP 7 (plusW
       wdj)) (endLT (sP 10 (plusW wdk)) (sM 7 (minusW wdl)) 0 (sumW (testLT (sM 10 (minusW (step wdk))) (sP 7 (plusW wdl)) wcL) (mulW 9 (testEq (minusW wdk) (plusW (step wdk)) wcV))) rfl))) (mulW 9 (testEq (minusW (step wdi)) (sP 3 (plusW wdi)) wcW))) rfl)))
       (sumW (mulW 39 (testLT (sM 69 (minusW (step wdg))) (sP 100 (plusW wdg)) wbq.1)) (mulW 659 (testLT (Pack.zeroM (Pack.Env.mk 31040 (Pack.up 31040 (Pack.up 31040 (Pack.up 31040 1))) wdf)) wdh wak)))) rfl);
    let wdn := @RealTerm.scale 256 (raa ^ 43);
    let wdo := @Monomial.Proof.single (rab);
    let wdp := @Monomial.Proof.single (raa ^ 43);
    let wdq := @Monomial.Proof.single (raa ^ 44);
    let wdr := @Rules.L false (raa ^ 44);
    let wds := @RealTerm.scale 8 waz;
    let wdt := (@Rules.npowLit false (raa) 44 rfl).2;
    let wdu := stack waT (stack waS (stack wax (stack waz (stack wdr (stack 1 (@Pack.Slots.nil kQ3))))));
    let wdv := step (start wdu);
    let wdw := step (step wdv);
    let wdx := step (step wdw);
    let wdy := wbw.1 wbx.1;
    let wdz := stack (Real.exp (-(raa ^ 44 * rab))) (stack (2 ^ count6 * err) (stack (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) (stack (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err)) (stack (Real.exp (-(raa ^ 44 * rab)) + err) (stack (Real.exp (-(raa ^ 43
       * rab)) ^ 3) (stack err (@Pack.Slots.nil 67372048)))))));
    let wdA := step (start wdz);
    let wdB := step (step wdA);
    let wdC := step (step wdB);
    let wdD := plusW (step wdC);
    let wdE := plusW (step wdA);
    let wdF := @RealTerm.scale 256 err;
    let wdG := @Rules.L false (2 ^ count6 * err);
    let wdH := @Rules.L false err;
    let wdI := stack waA (stack waz (stack (Rules.L false 2 * rad) (stack waW (stack 1 (@Pack.Slots.nil kQ4)))));
    let wdJ := stack (Rules.L false 2 * (rah * rad)) (stack (rae * Rules.L false 2) (stack waB (stack waD (stack wav (stack waE (stack waK (stack waT (stack waS (stack wdH (stack wdG wdI))))))))));
    let wdK := step (start wdJ);
    let wdL := step (step wdK);
    let wdM := step (step wdL);
    let wdN := step (step wdM);
    let wdO := step (step wdN);
    let wdP := step (step wdO);
    let wdQ := plusW (step wdP);
    let wdR := Pack.zeroM (Pack.Env.mk kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4
       1)))))))))))))))) wdJ);
    let wdS := step (step wdP);
    let wdT := step (step wdS);
    let wdU := minusW (step wdP);
    let wdV := sP 1048576 (plusW wdT);
    let wdW := wap.2.2.2.2.2.2.2.2.2.2.1 waq;
    let wdX := @RealTerm.scale 256 (2 ^ count6 * err);
    let wdY := @Rules.L false (Real.exp (-(raa ^ 44 * rab)) + err);
    let wdZ := stack (Real.exp (-(raa ^ 44 * rab))) (stack (Real.exp (-(raa ^ 44 * rab)) + err) (stack err waa));
    let wea := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdZ;
    let web := step (start wdZ);
    let wec := Pack.zeroM wea;
    let wed := endLT (Pack.zeroP wea) (minusW web) 0 (sumW (testLT wec (plusW (start wdZ)) wan.1) (sumW (testLE wec (plusW (step web)) (@RealTerm.weaken wbR err he.1)) (testRev (aM (minusW (start wdZ)) (minusW (step web))) (plusW web) war))) rfl;
    let wee := stack (raa ^ 43 * (rac * raf)) (stack (Rules.L false 2 * (rah * rad)) (stack wat (stack (rac * Rules.L false rag) (stack wau (stack wav (stack waw (stack wax (stack waA (stack (raa ^ 43 * rab) (stack (rae * Rules.L false 2) (stack (-(raa ^ 43 *
       rab)) (stack wdY (stack waB (stack waD (stack (@Rules.L false (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err))) (stack waE (stack (2 ^ count6) (stack waF (stack waG (stack (@Rules.L false (Real.exp (-(raa ^ 43 * rab)) ^ 4)) (stack waJ (stack waI
       (stack waH (stack waK (stack waL (stack waR (stack waT (stack waU (stack waS (stack wdH (stack wdG (stack waz (stack (Rules.L false 2 * rad) (stack waW (stack 1 (@Pack.Slots.nil kQ5))))))))))))))))))))))))))))))))))));
    let wef := step (start wee);
    let weg := step (step wef);
    let weh := step (step weg);
    let wei := step (step weh);
    let wej := step (step wei);
    let wek := step (step wej);
    let wel := step (step wek);
    let wem := step (step wel);
    let wen := step (step wem);
    let weo := step (step wen);
    let wep := step (step weo);
    let weq := step (step wep);
    let wer := step (step weq);
    let wes := step (step wer);
    let wet := step (step wes);
    let weu := step (step wet);
    let wev := plusW (step weu);
    let wew := Pack.zeroM (Pack.Env.mk kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up
       kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5
       1)))))))))))))))))))))))))))))))))))) wee);
    let wex := step (step weu);
    let wey := step (step wex);
    let wez := minusW (step weu);
    let weA := sP 1048576 (plusW wey);
    let weB := minusW (step wei);
    let weC := @Rules.mul_rules false (2 ^ count6) (Real.exp (-(raa ^ 44 * rab)) + err);
    let weD := @RealTerm.scale 256 (Real.exp (-(raa ^ 44 * rab)));
    let weE := stack (Rules.L false 2 * (rah * rad)) (stack (rae * Rules.L false 2) (stack waB (stack waD (stack wav (stack waE (stack waK (stack waT (stack waS (stack way (stack waV wdI))))))))));
    let weF := step (start weE);
    let weG := step (step weF);
    let weH := step (step weG);
    let weI := step (step weH);
    let weJ := step (step weI);
    let weK := step (step weJ);
    let weL := plusW (step weK);
    let weM := Pack.zeroM (Pack.Env.mk kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4
       1)))))))))))))))) weE);
    let weN := step (step weK);
    let weO := step (step weN);
    let weP := minusW (step weK);
    let weQ := sP 1048576 (plusW weO);
    And.intro (Classical.byContradiction (fun hB180 => endW (sumW (sumW (testLT wad (plusW wae) wao) (testLT wad (plusW (start wab)) waq)) (sumW (testLE (minusW (step wae)) (Pack.zeroP wac) (@Asym.realNLt 0 (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err))
       hB180)) (testRev (aM (minusW wae) (minusW (start wab))) (plusW (step wae)) was))) rfl)) (Classical.byContradiction (fun hB2995 =>
    let weR := @Asym.realNLe (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err)) (Real.exp (-(raa ^ 43 * rab)) ^ 3) hB2995;
    endW (sumW (sumW (sumW (sumW (sumW (mulW 168149907191606719858640223539377471488 (testLT (sM 100 (minusW wbn)) (sP 70 wbp) wbq.2)) (mulW 1077388051159606005865584413117851882148205699881387403453991485369 (testLT wbr wbp wak))) (sumW (mulW kQ6 (testRev wbr
       (plusW wbo) wbs)) (mulW kQ7 (testLT (minusW (step wbk)) (plusW wbi) wbv)))) (sumW (sumW (mulW 99 (testRev (sM 3 (minusW (step wbh))) (plusW wbh) wbw.2.1)) (mulW 299 (testRev (minusW (step wbe)) (plusW (step wbh)) wbx.2))) (sumW (mulW kQ8 (testRev
       (minusW wbe) (plusW wbf) wag.2.2.1)) (sumW (mulW 299 (testRev (nM wby) (plusW (step wbe)) wbz)) (mulW 99 (testEq (minusW (step wbc)) (plusW wbc) wan.2)))))) (sumW (sumW (sumW (mulW 99 (testEq (minusW wbc) (minusW wbb) (@Rules.neg_rule (raa ^ 44 *
       rab)))) (mulW kQ9 (testRev (sM 43 (minusW wbm)) (plusW (step wbb)) wbA.2.2.1))) (sumW (mulW kQ10 (testRev (sM 53 (minusW wbm)) (plusW wba) wbB.2.1)) (mulW kQ9 (testRev (minusW waZ) (plusW (step waZ)) wbC.2.1)))) (sumW (sumW (mulW kQ8 (testRev (minusW
       waY) (plusW wbe) wbG)) (mulW 25299 (testRev (minusW (start waX)) wby wbI))) (sumW (mulW kQ9 (testRev (minusW wbk) (plusW (step wba)) wbK)) (sumW (mulW kQ8 (testRev (sM 8 (minusW (step wbn))) (plusW waY) wbM)) (mulW kQ10 (testRev (minusW wbg) (plusW
       (step wbj)) wbN))))))) (sumW (sumW (sumW (sumW (mulW kQ7 (testLE (sM 1048576 (minusW (step wbg))) (plusW (step wbk)) wbP)) (mulW 891194508115515615250793178999650248294399 (testLT (sM 65536 (minusW wbl)) (aP (plusW wbm) wbQ) wca))) (sumW (mulW
       108664330649599 (testLT (sM 65536 (minusW (step wbi))) (aP (plusW wbj) wbQ) wcf)) (mulW 7121425573452185599 (testLT (sM 65536 (minusW wbi)) (aP (plusW (step wbi)) wbQ) wcg)))) (sumW (sumW (mulW 489380639022002927547554201599 (testLT (sM 65536 (minusW
       wbf)) (aP (plusW (step wbg)) wbQ) wch)) (mulW 108662672588799 (testRev (aM (minusW wbj) (minusW wbd)) (plusW (step waY)) wco))) (sumW (mulW kQ9 (testLT (sM 65536 (minusW (step waY))) (aP (plusW waZ) wbQ) wcq)) (sumW (mulW 99 (testEq (minusW (step wbm))
       (aP (plusW wbf) (plusW (step wbc))) wcr)) (mulW kQ9 (testRev (aM (minusW wbj) (minusW (step waZ))) (plusW wbk) wct)))))) (sumW (sumW (sumW (mulW kQ10 (testRev (aM (minusW wbd) (minusW wba)) (plusW wbg) wcw)) (mulW 25299 (testLT (sM 65536 (minusW (step
       wbl))) (aP (plusW (start waX)) wbQ) wcz))) (sumW (mulW 256576396471567870878052097248459999 (testLT (sM 65536 (minusW (step wbj))) (aP (plusW (step wbn)) wbQ) wcA)) (mulW kQ9 (testRev (aM (minusW (step wbb)) (minusW (step wba))) (plusW (step wbl))
       wcC)))) (sumW (sumW (mulW 58405323283858431361075981778921078672221798399 (testLT (sM kQ1 (minusW (step wbo))) (plusW wbl) wcY)) (mulW kQ6 (testLT (aM (minusW wbo) (sM 1 (minusW wbn))) (plusW (step wbf)) wdb))) (sumW (mulW kQ6 (testLT (minusW (step
       wbf)) (aP (plusW wbd) (sP 2 (plusW wbn))) wdm)) (sumW (mulW 99 (testLT (sM 256 (minusW (step wbd))) (plusW wbb) (@Project.posLt (rab) wdn (raa ^ 44) (@RealTerm.scale 256 (raa ^ 43 * rab)) (raa ^ 44 * rab) (@Monomial.Proof.scale (rab) 256 (raa ^ 43) (raa
       ^ 43 * rab) (@Monomial.Proof.join (rab * raa ^ 43) (raa ^ 43 * rab) (raa ^ 43 * (rab * 1)) (@Monomial.Proof.merge (rab) (raa ^ 43) (rab * 1) (raa ^ 43 * 1) (raa ^ 43 * (rab * 1)) wdo wdp (@Monomial.Proof.takeR (raa ^ 43) (rab * 1) 1 (rab * 1)
       (@Monomial.Proof.right (rab * 1)))) (@Monomial.Proof.merge (raa ^ 43) (rab) (raa ^ 43 * 1) (rab * 1) (raa ^ 43 * (rab * 1)) wdp wdo (@Monomial.Proof.takeL (raa ^ 43) 1 (rab * 1) (rab * 1) (@Monomial.Proof.left (rab * 1)))))) (@Monomial.Proof.join (rab *
       raa ^ 44) (raa ^ 44 * rab) (rab * (raa ^ 44 * 1)) (@Monomial.Proof.merge (rab) (raa ^ 44) (rab * 1) (raa ^ 44 * 1) (rab * (raa ^ 44 * 1)) wdo wdq (@Monomial.Proof.takeL (rab) 1 (raa ^ 44 * 1) (raa ^ 44 * 1) (@Monomial.Proof.left (raa ^ 44 * 1))))
       (@Monomial.Proof.merge (raa ^ 44) (rab) (raa ^ 44 * 1) (rab * 1) (rab * (raa ^ 44 * 1)) wdq wdo (@Monomial.Proof.takeR (rab) (raa ^ 44 * 1) 1 (raa ^ 44 * 1) (@Monomial.Proof.right (raa ^ 44 * 1))))) (@chainSW wbR (rac * raf) (rab) wcB (@RealTerm.eqGe
       (rab) (rac * raf) wbH)) (@RealTerm.notLe (raa ^ 44) wdn (@revLe (@RealTerm.le (raa ^ 44) wdn) wdr (@RealTerm.add wax wds) (@Rules.compareLe false false false 0 8 (raa ^ 44) (raa ^ 43) (wdt.1 wcv)) (endLT (aP (plusW (step wdv)) (sP 8 (plusW wdw)))
       (minusW (step wdw)) 24 (sumW (sumW (mulW 30223145490365729341439859 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 1)))))) wdu)) (plusW wdx) wak)) (sumW (mulW 1 (testLT (sM 100 (minusW
       wdw)) (sP 70 (plusW wdx)) wbq.2)) (mulW 24 (testEq (minusW (step wdv)) (sP 43 (plusW wdv)) wbA.2.2.1)))) (sumW (mulW 24 (testRev (sM 44 (minusW wdv)) (plusW (step wdw)) wdt.2.1)) (sumW (mulW 24 (testLT (sM 65536 (minusW (start wdu))) (aP (plusW wdv) (sP
       1048576 (plusW wdx))) wca)) (mulW 1638399 (testLT (sM kQ1 (minusW wdx)) (plusW (start wdu)) wcY))))) rfl)))))) (mulW 99 (testLE (minusW wbh) (aP (plusW (step wbm)) (sP 1 (plusW wbn))) (@Rules.compareLe false false false 0 1 (Real.exp (-(raa ^ 43 * rab))
       ^ 3) (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) wdy (endLE (plusW wdC) (sM 2 (minusW (step wdA))) 0 (sumW (sumW (testLT (minusW wdC) (plusW wdB) weR) (sumW (mulW 16776703 (testLT (Pack.zeroM (Pack.Env.mk 67372048 (Pack.up 67372048 (Pack.up 67372048
       (Pack.up 67372048 (Pack.up 67372048 (Pack.up 67372048 (Pack.up 67372048 (Pack.up 67372048 1))))))) wdz)) wdD he.1)) (mulW 255 (testEq (minusW (step wdB)) (aP (plusW (start wdz)) wdD) war)))) (sumW (sumW (testEq (minusW wdB) (aP wdE (plusW wdA)) was)
       (mulW 65534 (testLT (sM 256 (minusW (step wdC))) (plusW wdA) (@RealTerm.notLe (2 ^ count6 * err) wdF (@revLe (@RealTerm.le (2 ^ count6 * err) wdF) wdG (@RealTerm.add wdH wds) (@Rules.compareLe false false false 0 8 (2 ^ count6 * err) err waq) (endLT (aP
       (plusW wdO) (sP 8 wdQ)) (minusW (step wdO)) 24 (sumW (sumW (sumW (mulW kQ11 (testLT wdR (plusW wdT) wak)) (sumW (mulW 13107199 (testRev wdR (plusW (step wdS)) wbs)) (mulW 131073 (testLT (sM 100 wdU) (sP 70 (plusW wdT)) wbq.2)))) (sumW (sumW (mulW 24
       (testRev (minusW wdK) (plusW (step wdK)) wag.2.2.1)) (mulW 13107199 (testRev (sM 53 (minusW (step wdN))) (plusW (step wdL)) wbB.2.1))) (sumW (mulW 24 (testRev (minusW (start wdJ)) (plusW wdK) wbG)) (mulW 24 (testRev (sM 8 (minusW wdS)) (plusW (start
       wdJ)) wbM))))) (sumW (sumW (sumW (mulW 13107199 (testRev (minusW wdM) (plusW (step wdM)) wbN)) (mulW 694681599 (testLT (sM 65536 (minusW wdN)) (aP (plusW (step wdN)) wdV) wca))) (sumW (mulW 24 (testRev (aM (minusW (step wdK)) (minusW wdO)) (plusW (step
       wdO)) wdW)) (mulW 13107199 (testRev (aM (minusW wdP) (minusW (step wdL))) (plusW wdM) wcw)))) (sumW (sumW (mulW 199 (testLT (sM 65536 (minusW (step wdM))) (aP (plusW wdS) wdV) wcA)) (mulW kQ12 (testLT (sM kQ1 (minusW wdT)) (plusW wdN) wcY))) (sumW (mulW
       13107199 (testLT (aM (minusW (step wdS)) (sM 1 wdU)) (plusW wdL) wdb)) (mulW 13107199 (testLT (minusW wdL) (aP (plusW wdP) (sP 2 wdQ)) wdm)))))) rfl)))))) (sumW (mulW 255 (testLT (sM 256 (minusW wdA)) (plusW (step wdB)) (@RealTerm.notLe (Real.exp (-(raa
       ^ 44 * rab)) + err) wdX (@revLe (@RealTerm.le (Real.exp (-(raa ^ 44 * rab)) + err) wdX) wdY (@RealTerm.add wdG wds) (@Rules.compareLe false false false 0 8 (Real.exp (-(raa ^ 44 * rab)) + err) (2 ^ count6 * err) wed) (endLT (aP (plusW weu) (sP 8 wev))
       (minusW (step wek)) 24 (sumW (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW (step wen)) (plusW wem) (@liftLt false (Real.exp (-(raa ^ 43 * rab)) ^ 3) (2 ^ count6 * (Real.exp (-(raa ^ 44 * rab)) + err)) weR wdy))) (mulW
       1064612698774314235045043886478414475032065486053661919236587379 (testLT wew (plusW wey) wak))) (sumW (mulW kQ13 (testRev wew (plusW (step wex)) wbs)) (mulW 166156034774314940571778877014933505 (testLT (sM 100 wez) (sP 70 (plusW wey)) wbq.2)))) (sumW
       (sumW (mulW kQ14 (testLT (minusW (step wer)) (plusW wep) wbv)) (mulW 24 (testEq (minusW (step weo)) (sP 4 (plusW weo)) ((((@Rules.npowLit false (Real.exp (-(raa ^ 43 * rab))) 4 rfl).2).2).1)))) (sumW (mulW 24 (testRev (sM 3 (minusW weo)) (plusW (step
       wen)) wbw.2.1)) (sumW (mulW 24 (testEq (minusW weo) (plusW wek) wbx.2)) (mulW kQ15 (testRev (minusW (step wej)) (plusW wel) wag.2.2.1)))))) (sumW (sumW (sumW (mulW 24 (testEq (minusW wek) (minusW wej) wbz)) (mulW 1638399 (testRev (sM 43 (minusW wet))
       (plusW wei) wbA.2.2.1))) (sumW (mulW kQ16 (testRev (sM 53 (minusW wet)) (plusW weh) wbB.2.1)) (mulW 1638399 (testRev (minusW weg) (plusW (step weg)) wbC.2.1)))) (sumW (sumW (mulW kQ15 (testRev (minusW wef) (plusW (step wej)) wbG)) (mulW 24 (testRev
       (minusW (start wee)) (plusW wej) wbI))) (sumW (mulW 1638399 (testRev (minusW wer) (plusW (step weh)) wbK)) (sumW (mulW kQ15 (testRev (sM 8 (minusW wex)) (plusW wef) wbM)) (mulW kQ16 (testRev (minusW (step wem)) (plusW (step weq)) wbN))))))) (sumW (sumW
       (sumW (sumW (mulW kQ14 (testLE (sM 1048576 (minusW wen)) (plusW (step wer)) wbP)) (mulW 24 (testLE (minusW (step wet)) (plusW (step weo)) (@liftLe false err (Real.exp (-(raa ^ 43 * rab)) ^ 4) he.2 he.1)))) (sumW (mulW
       880626984303869185030428042488386355199 (testLT (sM 65536 (minusW wes)) (aP (plusW wet) weA) wca)) (mulW 107375820799 (testLT (sM 65536 (minusW (step wep))) (aP (plusW weq) weA) wcf)))) (sumW (sumW (mulW 7036981791948799 (testLT (sM 65536 (minusW wep))
       (aP (plusW (step wep)) weA) wcg)) (mulW 483577706543481153703116799 (testLT (sM 65536 (minusW wel)) (aP (plusW wen) weA) wch))) (sumW (mulW 107374182399 (testRev (aM (minusW weq) weB) (plusW (step wef)) wco)) (sumW (mulW 1638399 (testLT (sM 65536
       (minusW (step wef))) (aP (plusW weg) weA) wcq)) (mulW 24 (testEq (minusW weu) (aP (plusW wel) (plusW (step wet))) wdW)))))) (sumW (sumW (sumW (mulW 1638399 (testRev (aM (minusW weq) (minusW (step weg))) (plusW wer) wct)) (mulW kQ16 (testRev (aM weB
       (minusW weh)) (plusW (step wem)) wcw))) (sumW (mulW 24 (testLT (sM 65536 (minusW (step wes))) (aP (plusW (start wee)) weA) wcz)) (mulW 253533988608268647112699700837999 (testLT (sM 65536 (minusW (step weq))) (aP (plusW wex) weA) wcA)))) (sumW (sumW
       (mulW 24 (testEq (minusW wem) (aP (plusW wel) (plusW (step wek))) (weC.2.2.2.2.2.2.2.2.2.2.1 (weC.1 wam wed)))) (mulW 1638399 (testRev (aM (minusW wei) (minusW (step weh))) (plusW (step wes)) wcC))) (sumW (mulW
       57712770043338370910154132192518888174387199 (testLT (sM kQ1 (minusW wey)) (plusW wes) wcY)) (sumW (mulW kQ13 (testLT (aM (minusW (step wex)) (sM 1 wez)) (plusW (step wel)) wdb)) (mulW kQ13 (testLT (minusW (step wel)) (aP (plusW (step wei)) (sP 2 wev))
       wdm)))))))) rfl))))) (testLT (sM 256 (minusW (start wdz))) wdE (@RealTerm.notLe (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) weD (@revLe (@RealTerm.le (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) weD) waV (@RealTerm.add way wds) (@Rules.compareLe false
       false false 0 8 (2 ^ count6 * Real.exp (-(raa ^ 44 * rab))) (Real.exp (-(raa ^ 44 * rab))) wao) (endLT (aP (plusW weJ) (sP 8 weL)) (minusW (step weJ)) 24 (sumW (sumW (sumW (mulW kQ11 (testLT weM (plusW weO) wak)) (sumW (mulW 13107199 (testRev weM (plusW
       (step weN)) wbs)) (mulW 131073 (testLT (sM 100 weP) (sP 70 (plusW weO)) wbq.2)))) (sumW (sumW (mulW 24 (testRev (minusW weF) (plusW (step weF)) wag.2.2.1)) (mulW 13107199 (testRev (sM 53 (minusW (step weI))) (plusW (step weG)) wbB.2.1))) (sumW (mulW 24
       (testRev (minusW (start weE)) (plusW weF) wbG)) (mulW 24 (testRev (sM 8 (minusW weN)) (plusW (start weE)) wbM))))) (sumW (sumW (sumW (mulW 13107199 (testRev (minusW weH) (plusW (step weH)) wbN)) (mulW 694681599 (testLT (sM 65536 (minusW weI)) (aP (plusW
       (step weI)) weQ) wca))) (sumW (mulW 24 (testRev (aM (minusW (step weF)) (minusW weJ)) (plusW (step weJ)) wcr)) (mulW 13107199 (testRev (aM (minusW weK) (minusW (step weG))) (plusW weH) wcw)))) (sumW (sumW (mulW 199 (testLT (sM 65536 (minusW (step weH)))
       (aP (plusW weN) weQ) wcA)) (mulW kQ12 (testLT (sM kQ1 (minusW weO)) (plusW weI) wcY))) (sumW (mulW 13107199 (testLT (aM (minusW (step weN)) (sM 1 weP)) (plusW weG) wdb)) (mulW 13107199 (testLT (minusW weG) (aP (plusW weK) (sP 2 weL)) wdm))))))
       rfl))))))) rfl)))))))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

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
-- Arithmetic certificate for outerSize. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 126764939130240978693626678476900
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 6251153939456554322558978039927922381177049864144734931246546387376537600
private abbrev kQ3 : ℕ := 1717986918399
private abbrev kQ4 : ℕ := 5854679515581644799
private abbrev kQ5 : ℕ := 18048852140911952789354806417761984200048639999
private abbrev kQ6 : ℕ := 1728022761652875381946500308073106636799
private abbrev kQ7 : ℕ := 13824182093223003055572002464584853094399
private abbrev kQ8 : ℕ := 6341871183630239097749767274633230526762188799

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_outerSize
    (V : ℕ → ℝ)
    (z : ℕ)
    (hz : 1 ≤ V z)
    (m : ℕ)
    (evt454 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹)))) (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)))) 3 (rc z))
    (evt664 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (V z)) (@Asym.envelope (@Asym.costOf 1048576 (V z ^ (8 * z ^ 53))) (@Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (Nat.cast (8 * z ^ 53) : ℝ))))) 3 (rc m)) :
    0 < (10 ^ 6 / (1 - 1 / 2) ^ 7) ^ (12 * (m * 2 ^ m) + 8 * z ^ 53) * V z ^ (8 * z ^ 53) ∧ (10 ^ 6 / (1 - 1 / 2) ^ 7) ^ (12 * (m * 2 ^ m) + 8 * z ^ 53) * V z ^ (8 * z ^ 53) ≤ Real.exp ((rc z) * (rc (m * 2 ^ m))) := by
  exact (
    let count4 : ℕ := 12 * (m * 2 ^ m) + 8 * z ^ 53;
    let count6 : ℕ := 8 * z ^ 53;
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc m);
    let rac := (rc (2 ^ m));
    let rad := (rc count9);
    let rae := (rc 2);
    let raf := (rc (z ^ 53));
    let rag := (rc count4);
    let rah := (rc count6);
    let rai := (rc 8);
    let raj := (rc 12);
    let rak := (rc (12 * count9));
    let waa := stack (((1 - 1 / 2) ^ 7)⁻¹) (stack (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) (@Pack.Slots.nil 4000004));
    let wab := Pack.Env.mk 4000004 (Pack.up 4000004 (Pack.up 4000004 1)) waa;
    let wac := @Pack.Slots.nil 12;
    let wad := stack (1 - 1 / 2) (stack 1 wac);
    let wae := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wad;
    let waf := Pack.zeroP wae;
    let wag := minusW (start wad);
    let wah := step (start wad);
    let wai := sP 2 (plusW (start wad));
    let waj := stack 1 (@Pack.Slots.nil 24);
    let wak := start (stack (1 - 1 / 2) (stack (1 * 2⁻¹) waj));
    let wal := step (step wak);
    let wam := @RealTerm.scale 2 (1 * 2⁻¹);
    let wan := @Rules.Scale.nat 2;
    let wao := @Rules.Scale.linear (1 * 2⁻¹) 1 false 1 1 (@Rules.Scale.mul 1 (2⁻¹) false 1 1 false 1 2 @Rules.Scale.one (@Rules.Scale.inv 2 false 2 1 wan));
    let wap := @RealTerm.eqLe wam 1 wao;
    let waq := @Rules.sub_rule 1 (1 / 2);
    let war := @Rules.one_rule;
    let was := testLT (Pack.zeroM wae) (plusW wah) war;
    let wat := step (start waa);
    let wau := @RealTerm.zero;
    let wav := @RealTerm.lt wau ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4);
    let waw := @chainSW wau 1 (V z) war hz;
    let wax := @Rules.Scale.left (10 ^ 6) (((1 - 1 / 2) ^ 7)⁻¹) false 1000000 1 (@Rules.Scale.pow 10 6 10 1 (@Rules.Scale.nat 10));
    let way := @Rules.L false (rab * rae ^ m);
    let waz := @Rules.L false (rae ^ m);
    let waA := @Rules.L false (rad);
    let waB := @Rules.L false (rab);
    let waC := @Rules.L false (rab * rac);
    let waD := @Rules.L false (raa);
    let waE := @Rules.L false waD;
    let waF := @Rules.L false (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad);
    let waG := @Asym.costOf 1048576 1;
    let waH := @Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹);
    let waI := @Rules.L false waH;
    let waJ := @Asym.costOf 1048576 waI;
    let waK := @Rules.Scale.K false 1000000 1;
    let waL := @Asym.costOf 1048576 waK;
    let waM := @Asym.envelope waJ waL;
    let waN := @Asym.envelope waG waM;
    let waO := @Rules.L false 2;
    let waP := stack way (stack waz (stack waA (stack (@Rules.L false (raa * rad)) (stack waB (stack waC (stack (@Rules.L false (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rab * rac))) (stack waE (stack waD (stack waF (stack waN (stack waI (stack waO
       (stack (@Rules.L false (raa * rab)) (stack (@Rules.L false (raa * rab * rae ^ m)) (stack 1 (@Pack.Slots.nil kQ0))))))))))))))));
    let waQ := step (start waP);
    let waR := step (step waQ);
    let waS := step (step waR);
    let waT := step (step waS);
    let waU := step (step waT);
    let waV := plusW (step waT);
    let waW := @Asym.wideTail false waN 2 (raa) (id evt454);
    let waX := @Asym.wideHead false waN 2 waD waW;
    let waY := step (step waU);
    let waZ := step (step waY);
    let wba := step (step waZ);
    let wbb := @Rules.log_two_false;
    let wbc := @Rules.nat_mul m (2 ^ m);
    let wbd := @Rules.compareEq false (rad) (rab * rac) wbc;
    let wbe := @Rules.nat_pow 2 m;
    let wbf := @Rules.compareEq false (rab * rac) (rab * rae ^ m) (@Monomial.Proof.dist (rab) (rac) (rae ^ m) (rab * rac) (rab * rae ^ m) (@Monomial.Proof.rfl' (rab * rac)) (@Monomial.Proof.rfl' (rab * rae ^ m)) wbe);
    let wbg := @Monomial.Proof.single (raa);
    let wbh := @Monomial.Proof.single (rab);
    let wbi := @Monomial.Proof.single (rac);
    let wbj := @Monomial.Proof.takeL (rab) 1 (rac * 1) (rac * 1) (@Monomial.Proof.left (rac * 1));
    let wbk := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad);
    let wbl := @Monomial.Proof.dist waH (rad) (rab * rac) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rab * rac)) wbk (@Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rab * rac)))
       wbc;
    let wbm := @RealTerm.reflex waN;
    let wbn := @Asym.envelopeRight waN waG waM wbm;
    let wbo := @Pack.Slots.nil 4194308;
    let wbp := stack waN (stack 1 wbo);
    let wbq := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbp;
    let wbr := step (start wbp);
    let wbs := @RealTerm.weaken wau waN (endLT (Pack.zeroP wbq) (minusW (start wbp)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbq) (plusW wbr) war)) (testLE (sM 1048576 (minusW wbr)) (plusW (start wbp)) ((@Asym.costSpecs waN 1048576 1 (@Asym.envelopeLeft waN
       waG waM wbm)).1))) rfl);
    let wbt := ((@Rules.log_rules false waD).2).1 (@RealTerm.weaken wau waD (@chainWS wau waN waD wbs waX));
    let wbu := @Rules.mul_rules false (rab) (rae ^ m);
    let wbv := @Asym.costOf 1048576 (V z);
    let wbw := @Asym.costOf 1048576 (V z ^ count6);
    let wbx := @Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rah);
    let wby := @Asym.envelope wbw wbx;
    let wbz := @Asym.envelope wbv wby;
    let wbA := stack wbz (stack (V z) wbo);
    let wbB := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbA;
    let wbC := step (start wbA);
    let wbD := @RealTerm.reflex wbz;
    let wbE := @RealTerm.weaken wau wbz (endLT (Pack.zeroP wbB) (minusW (start wbA)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbB) (plusW wbC) waw)) (testLE (sM 1048576 (minusW wbC)) (plusW (start wbA)) ((@Asym.costSpecs wbz 1048576 (V z) (@Asym.envelopeLeft
       wbz wbv wby wbD)).1))) rfl);
    let wbF := @chainWS wau wbz (rab) wbE (@Asym.wideHead false wbz 3 (rab) (id evt664));
    let wbG := (@Rules.pow_rules false (rae) m).2;
    let wbH := stack 2 (stack 1 wac);
    let wbI := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbH;
    let wbJ := step (start wbH);
    let wbK := wbG.1 (endLT (Pack.zeroP wbI) (minusW (start wbH)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wbI) (plusW wbJ) war)) (testRev (sM 2 (minusW wbJ)) (plusW (start wbH)) (@Rules.Scale.linear 2 1 false 2 0 wan))) rfl);
    let wbL := wbu.2.2.2.2.2.2.2.2.2.2.1 (wbu.1 wbF wbK);
    let wbM := @Rules.mul_rules false (raa) (rab);
    let wbN := @chainWS wau waN (raa) wbs (@Asym.wideHead false waN 3 (raa) (id evt454));
    let wbO := wbM.1 wbN wbF;
    let wbP := @Rules.mul_rules false (raa * rab) (rae ^ m);
    let wbQ := @RealTerm.scale kQ1 1;
    let wbR := @Rules.L false waE;
    let wbS := @Rules.L false 1;
    let wbT := @Asym.wideTail false waN 1 waD waW;
    let wbU := stack wbR (stack waO (stack wbS (stack 1 (@Pack.Slots.nil 576555600))));
    let wbV := step (start wbU);
    let wbW := Pack.Env.mk 576555600 (Pack.up 576555600 (Pack.up 576555600 (Pack.up 576555600 (Pack.up 576555600 1)))) wbU;
    let wbX := @Rules.log_one_rule false;
    let wbY := @RealTerm.eqLe wbS wau wbX;
    let wbZ := step (step wbV);
    let wca := start (stack waO (stack 1 (@Pack.Slots.nil 680)));
    let wcb := start (stack waN (stack waK (stack 1 (@Pack.Slots.nil 15833498624))));
    let wcc := step (step wcb);
    let wcd := @Rules.Scale.K false 15625 1;
    let wce := @Rules.Scale.K false 2 1;
    let wcf := start (stack wcd (stack wce (stack waK (stack 1 (@Pack.Slots.nil 55670000)))));
    let wcg := step (step wcf);
    let wch := minusW (step wcg);
    let wci := start (stack wce (stack waO (stack 1 (@Pack.Slots.nil 1076))));
    let wcj := step (step wci);
    let wck := @Rules.Scale.K2 false;
    let wcl := @Rules.Scale.K false 5 1;
    let wcm := start (stack wcl (stack wcd (stack 1 (@Pack.Slots.nil 850232))));
    let wcn := step (step wcm);
    let wco := start (stack wcl (stack waO (stack 1 (@Pack.Slots.nil 503944))));
    let wcp := step (step wco);
    let wcq := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
    let wcr := @Rules.Scale.Kpower false 15625 6 5 rfl;
    let wcs := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
    let wct := endLT (sP 3519 (plusW (step wcg))) (sM 256 (minusW wcg)) 2499 (sumW (mulW 38399 (testLT (sM 69 wch) (sP 100 (plusW (step wcf))) (endLT (sP 69 (plusW wcj)) (sM 100 (minusW wci)) 0 (sumW (testLT (sM 69 (minusW wcj)) (sP 100 (plusW (step wci)))
       wbb.1) (mulW 99 (testRev (minusW (step wci)) (plusW wci) wck))) rfl))) (sumW (mulW 99 (testLT (sM 61479 wch) (sP 6400 (plusW wcf)) (endLT (sP 61479 (plusW wcn)) (sM 6400 (minusW (step wcm))) 1 (sumW (mulW 5 (testLT (sM 20493 (minusW wcn)) (sP 12800
       (plusW wcm)) (endLT (sP 20493 (plusW wcp)) (sM 12800 (minusW wco)) 1 (sumW (mulW 593 (testLT (sM 69 (minusW wcp)) (sP 100 (plusW (step wco))) wbb.1)) (mulW 99 (testLE (sM 594 (minusW (step wco))) (sP 256 (plusW wco)) wcq))) rfl))) (mulW 12799 (testRev
       (sM 6 (minusW wcm)) (plusW (step wcm)) wcr))) rfl))) (mulW 639999 (testRev (aM (sM 6 (minusW (step wcf))) (minusW wcf)) (plusW wcg) wcs)))) rfl;
    let wcu := @RealTerm.notLe waE wbQ (@revLe (@RealTerm.le waE wbQ) wbR (@RealTerm.add wbS (@RealTerm.scale 64 waO)) (@Rules.compareLe false false false 0 64 waE 1 (@chainWS wau waN waE wbs (@Asym.wideHead false waN 1 waE wbT))) (endLT (aP (plusW (step wbV))
       (sP 64 (plusW wbV))) (minusW (start wbU)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step wbV)) (Pack.zeroP wbW) wbY)) (mulW 63 (testLT (sM 10 (minusW wbV)) (sP 7 (plusW wbZ)) (endLT (sP 10 (plusW wca)) (sM 7 (minusW (step wca))) 9 (testLT (sM 100 (minusW
       wca)) (sP 70 (plusW (step wca))) wbb.2) rfl)))) (sumW (mulW 9 (testLT (sM 14413824 (minusW wbZ)) (plusW (start wbU)) (@chainSW (@RealTerm.scale 14413824 1) waN wbR (endLT (sP 14413824 (plusW wcc)) (minusW wcb) 255 (sumW (mulW 1048575 (testLT (sM 3519
       (minusW wcc)) (sP 256 (plusW (step wcb))) wct)) (mulW 255 (testLE (sM 1048576 (minusW (step wcb))) (plusW wcb) ((@Asym.costSpecs waN 1048576 waK (@Asym.envelopeRight waN waJ waL wbn)).1)))) rfl) (@RealTerm.weaken waN wbR (@Asym.wideHead false waN 0 wbR
       (@Asym.wideTail false waN 0 waE wbT)))))) (mulW 144137791 (testLT (Pack.zeroM wbW) (plusW wbZ) war)))) rfl));
    let wcv := @Rules.mul_rules false waH (rad);
    let wcw := @Rules.L false (((1 - 1 / 2) ^ 7)⁻¹);
    let wcx := stack wcw (stack waK (stack waH wac));
    let wcy := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcx;
    let wcz := step (start wcx);
    let wcA := Pack.zeroM wcy;
    let wcB := @Rules.L false ((1 - 1 / 2) ^ 7);
    let wcC := stack wcw (stack wcB (@Pack.Slots.nil 8));
    let wcD := Pack.zeroP (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wcC);
    let wcE := step (start wcC);
    let wcF := @Rules.L false (1 - 1 / 2);
    let wcG := @Pack.Slots.nil 32;
    let wcH := stack wcF (stack wcB wcG);
    let wcI := step (start wcH);
    let wcJ := Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 1)) wcH;
    let wcK := stack wcF (stack waO (stack wbS wac));
    let wcL := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcK;
    let wcM := Pack.zeroM wcL;
    let wcN := step (start wcK);
    let wcO := stack waO (stack 1 (@Pack.Slots.nil 676));
    let wcP := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wcO;
    let wcQ := step (start wcO);
    let wcR := endLT (Pack.zeroP wcP) (minusW (start wcO)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wcP) (plusW wcQ) (@RealTerm.weaken wau 1 war))) (testLT (sM 69 (minusW wcQ)) (sP 100 (plusW (start wcO))) wbb.1)) rfl;
    let wcS := start (stack (1 * 2⁻¹) (stack (1 - 1 / 2) waj));
    let wcT := step (step wcS);
    let wcU := minusW (step wcS);
    let wcV := plusW (step wcS);
    let wcW := endLT waf wag 1 (sumW (testLE (minusW wah) wai (endLE (plusW wcT) (sM 2 wcU) 0 (sumW (testLE (sM 2 (minusW wcS)) (plusW wcT) wap) (mulW 1 (testRev (aM (minusW wcT) (nM (plusW wcS))) wcV waq))) rfl)) was) rfl;
    let wcX := @Rules.compareLe false false false 1 0 (1 - 1 / 2) 1 wcW (endLE (sP 2 wcV) (minusW wcT) 0 (sumW (testLE (minusW wcT) (sP 2 (plusW wcS)) (@RealTerm.eqGe wam 1 wao)) (mulW 1 (testEq wcU (aP (plusW wcT) (minusW wcS)) waq))) rfl);
    let wcY := endLT (plusW (start wcK)) wcM 0 (sumW (testLE (minusW (step wcN)) (Pack.zeroP wcL) wbY) (sumW (testLT wcM (plusW wcN) wcR) (testLE (aM (minusW (start wcK)) (sM 1 (minusW wcN))) (plusW (step wcN)) wcX))) rfl;
    let wcZ := (@Rules.npowLit false (1 - 1 / 2) 7 rfl).2;
    let wda := @Rules.inv_rules false ((1 - 1 / 2) ^ 7);
    let wdb := stack wcd (stack wce (stack waK wcG));
    let wdc := Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 1))) wdb;
    let wdd := step (start wdb);
    let wde := Pack.zeroM wdc;
    let wdf := @chainSW wau waO wce wcR (@RealTerm.eqGe wce waO wck);
    let wdg := stack wcl (stack wcd (@Pack.Slots.nil 28));
    let wdh := Pack.Env.mk 28 (Pack.up 28 (Pack.up 28 1)) wdg;
    let wdi := step (start wdg);
    let wdj := stack wcl (stack waO (@Pack.Slots.nil 3400));
    let wdk := Pack.Env.mk 3400 (Pack.up 3400 (Pack.up 3400 1)) wdj;
    let wdl := step (start wdj);
    let wdm := (@Rules.Scale.lift false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) (((1 - 1 / 2) ^ 7)⁻¹) false 1000000 1 wax rfl).1 (wda.2.1 (wcZ.1 wcW));
    let wdn := @chainSW wau (rab * rac) (rad) ((@Rules.mul_rules false (rab) (rac)).1 wbF (@chainSW wau (rae ^ m) (rac) wbK (@RealTerm.eqGe (rac) (rae ^ m) wbe))) (@RealTerm.eqGe (rad) (rab * rac) wbc);
    let wdo := wcv.1 (endLT (Pack.zeroP wcy) (minusW (step wcz)) 0 (sumW (testLT wcA (plusW (start wcx)) (endLT wcD (minusW (start wcC)) 0 (sumW (testLT (minusW wcE) wcD (endLT (plusW wcI) (Pack.zeroM wcJ) 0 (sumW (mulW 6 (testLT (minusW (start wcH))
       (Pack.zeroP wcJ) wcY)) (testEq (minusW wcI) (sP 7 (plusW (start wcH))) wcZ.2.1)) rfl)) (testRev (nM (plusW wcE)) (plusW (start wcC)) wda.1)) rfl)) (sumW (testLE wcA (plusW wcz) (@RealTerm.weaken wau waK (endLT (Pack.zeroP wdc) (minusW (step wdd)) 0
       (sumW (mulW 5 (testLT wde (plusW wdd) wdf)) (sumW (testLE wde (plusW (start wdb)) (@RealTerm.weaken wau wcd (endLT (Pack.zeroP wdh) (minusW wdi) 0 (sumW (mulW 5 (testLT (Pack.zeroM wdh) (plusW (start wdg)) (endLT (Pack.zeroP wdk) (minusW (start wdj))
       255 (sumW (mulW 593 (testLT (Pack.zeroM wdk) (plusW wdl) wcR)) (testLE (sM 594 (minusW wdl)) (sP 256 (plusW (start wdj))) wcq)) rfl))) (testRev (sM 6 (minusW (start wdg))) (plusW wdi) wcr)) rfl))) (testRev (aM (sM 6 (minusW wdd)) (minusW (start wdb)))
       (plusW (step wdd)) wcs))) rfl))) (testRev (aM (minusW (start wcx)) (minusW wcz)) (plusW (step wcz)) wdm))) rfl) wdn;
    let wdp := wcv.2.2.2.2.2.2.2.2.2.2.1 wdo;
    let wdq := @Rules.L false waB;
    let wdr := @Rules.L false wdq;
    let wds := stack (@Rules.L false (raa ^ 53)) (stack (rab * Rules.L false rae) (stack waz (stack (@Rules.L false wcF) (stack (@Rules.L false (raa ^ 53 * Rules.L false (1 - 1 / 2))) (stack (@Rules.L false wce) (stack (@Rules.L false (raa ^ 53 * Rules.Scale.K
       false 2 1)) (stack waC (stack waF (stack waI (stack way (stack (rag * Rules.L false (10 ^ 6 / (1 - 1 / 2) ^ 7)) (stack waA (stack (@Rules.L false (V z ^ count6)) (stack (@Rules.L false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4)) (stack (raa ^ 53 * Rules.L
       false (1 - 1 / 2)) (stack (@Rules.L false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * V z ^ count6)) (stack (V z ^ count6) (stack (raa ^ 53 * Rules.Scale.K false 2 1) (stack (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7)) (stack (raa * rad) (stack (@Rules.L
       false (Real.exp (raa * rad))) (stack (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7)⁻¹) (stack wdr (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raa ^ 53) (stack wdq (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rab * rac)) (stack waB
       (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raf) (stack wbz (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad) (stack waE (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rai * raf)) (stack waD (stack (Rules.L false (10 ^ 6 *
       ((1 - 1 / 2) ^ 7)⁻¹) * (raj * rad)) (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rah) (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rak) (stack waO (stack (@Rules.L false waO) (stack wbS (stack 1 (stack (@Rules.L false (rab * Rules.L
       false rae)) (@Pack.Slots.nil kQ2))))))))))))))))))))))))))))))))))))))))));
    let wdt := step (start wds);
    let wdu := step (step wdt);
    let wdv := step (step wdu);
    let wdw := step (step wdv);
    let wdx := step (step wdw);
    let wdy := step (step wdx);
    let wdz := step (step wdy);
    let wdA := step (step wdz);
    let wdB := step (step wdA);
    let wdC := step (step wdB);
    let wdD := step (step wdC);
    let wdE := step (step wdD);
    let wdF := step (step wdE);
    let wdG := step (step wdF);
    let wdH := step (step wdG);
    let wdI := @Asym.envelopeRight wbz wbv wby wbD;
    let wdJ := Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up
       kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2
       (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 1)))))))))))))))))))))))))))))))))))))))))) wds);
    let wdK := step (step wdH);
    let wdL := step (step wdK);
    let wdM := step (step wdL);
    let wdN := step (step wdM);
    let wdO := step (step wdN);
    let wdP := plusW (step wdO);
    let wdQ := @Asym.wideTail false wbz 2 (rab) (id evt664);
    let wdR := @Asym.wideTail false wbz 1 waB wdQ;
    let wdS := @Rules.exp_false (raa * rad);
    let wdT := minusW (step wdN);
    let wdU := (@Rules.npowLit false (raa) 53 rfl).2;
    let wdV := @Monomial.Proof.single waH;
    let wdW := @Monomial.Proof.single (rag);
    let wdX := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rak);
    let wdY := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rah);
    let wdZ := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (raj * rad));
    let wea := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rai * raf));
    let web := plusW (step wdH);
    let wec := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raf);
    let wed := @Rules.nat_pow z 53;
    let wee := @Monomial.Proof.rfl' (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7)⁻¹);
    let wef := @Monomial.Proof.rfl' (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7));
    let weg := sP 1048576 wdP;
    let weh := step (step wdO);
    let wei := @Rules.mul_rules false (rab) (@Rules.L false (rae));
    let wej := wei.2.2.2.2;
    let wek := minusW (start wds);
    let wel := @Rules.mul_rules false (raa ^ 53) wce;
    let wem := wel.2.2.2.2;
    let wen := sP 1 (plusW wdN);
    let weo := stack 1 (@Pack.Slots.nil 1352);
    let wep := stack waO weo;
    let weq := step (start wep);
    let wer := (@Rules.mul_rules false (raa ^ 53) wcF).2;
    let wes := wer.1 (wdU.1 wbN) wcY;
    let wet := stack waH (stack 1 (@Pack.Slots.nil 501148));
    let weu := step (start wet);
    let wev := start (stack wcw (stack waK (stack waH (stack 1 (@Pack.Slots.nil 2209392)))));
    let wew := step (step wev);
    let wex := minusW (step wew);
    let wey := start (stack wcw (stack wcB (stack 1 (@Pack.Slots.nil 2732))));
    let wez := step (step wey);
    let weA := start (stack wcF (stack wcB (stack 1 (@Pack.Slots.nil 5132))));
    let weB := step (step weA);
    let weC := stack wcF (stack waO (stack wbS (stack 1 (@Pack.Slots.nil 1476))));
    let weD := step (start weC);
    let weE := step (step weD);
    let weF := endLT (sP 100 (plusW (start weC))) (nM (sP 69 (plusW weE))) 0 (sumW (mulW 99 (testLE (minusW (step weD)) (Pack.zeroP (Pack.Env.mk 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 1)))) weC)) wbY)) (sumW (testLT (sM 69 (minusW weE))
       (sP 100 (plusW weD)) wbb.1) (mulW 99 (testLE (aM (minusW (start weC)) (sM 1 (minusW weD))) (plusW (step weD)) wcX)))) rfl;
    let weG := stack wcF weo;
    let weH := step (start weG);
    let weI := @RealTerm.scale 64 wcw;
    let weJ := @RealTerm.scale 1275 wce;
    let weK := @RealTerm.scale 64 (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7)⁻¹);
    let weL := @RealTerm.scale 1275 (raa ^ 53 * Rules.Scale.K false 2 1);
    let weM := @Monomial.Proof.single (raa ^ 53);
    let weN := start (stack wcw (stack wcl (stack wcd (stack wce (stack waO (stack waK (stack waH (@Pack.Slots.nil 22448))))))));
    let weO := step (step weN);
    let weP := step (step weO);
    let weQ := step (step weP);
    let weR := minusW (step weO);
    And.intro (Classical.byContradiction (fun hB240 => endW (sumW (mulW 999999 (testLT (Pack.zeroM wab) (plusW (start waa)) (((@Rules.inv_rules true ((1 - 1 / 2) ^ 7)).2).1 (((@Rules.npowLit true (1 - 1 / 2) 7 rfl).2).1 (endLT waf wag 1 (sumW (testLE (minusW
       wah) wai (endLE (plusW wal) (sM 2 (minusW wak)) 0 (sumW (testLE (sM 2 (minusW (step wak))) (plusW wal) wap) (mulW 1 (testRev (aM (minusW wal) (nM (plusW (step wak)))) (plusW wak) waq))) rfl)) was) rfl))))) (sumW (testLE (minusW wat) (Pack.zeroP wab)
       (@RealTerm.notLt wau (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) (@revLt (@RealTerm.lt wau (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹)) wau ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4) (((@Rules.pow_rules true (10 ^ 6 / (1 - 1 / 2) ^ 7) count4).2).1) (@RealTerm.notLt wau ((10 ^ 6 / (1
       - 1 / 2) ^ 7) ^ count4) (@revLt wav wau ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * V z ^ count6) (@skipGuard wav (@RealTerm.lt wau (V z ^ count6)) (@RealTerm.lt wau ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * V z ^ count6)) ((@Rules.mul_rules true ((10 ^ 6 / (1
       - 1 / 2) ^ 7) ^ count4) (V z ^ count6)).1) (((@Rules.pow_rules true (V z) count6).2).1 waw)) (@Asym.realNLt 0 ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * V z ^ count6) hB240)))))) (testRev (sM 1000000 (minusW (start waa))) (plusW wat) (@Rules.Scale.linear
       (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) (((1 - 1 / 2) ^ 7)⁻¹) false 1000000 0 wax)))) rfl)) (Classical.byContradiction (fun hB2908 =>
    let weS := @Asym.realNLe ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * V z ^ count6) (Real.exp (raa * rad)) hB2908;
    endW (sumW (sumW (sumW (mulW 24 (testLT (minusW (step waU)) waV waX)) (sumW (mulW 31691234782560244644200337899519 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))))))) waP)) (plusW wba) war)) (mulW 1572863 (testLT (sM 100 (minusW (step waY))) (sP 70 (plusW wba)) wbb.2)))) (sumW (sumW (mulW 26214399
       (testEq (minusW (step waQ)) (plusW waS) wbd)) (mulW 26214399 (testEq (minusW waS) (plusW (start waP)) wbf))) (sumW (mulW 26214399 (testRev (minusW (step waZ)) (plusW waR) (@Rules.compareEq false (raa * rad) (raa * rab * rae ^ m) (@eqComp (raa * rad)
       (raa * (rab * rac)) (raa * rab * rae ^ m) (@eqFlip (raa * (rab * rac)) (raa * rad) (@eqFlip (raa * rad) (raa * (rab * rac)) (@Monomial.Proof.dist (raa) (rad) (rab * rac) (raa * rad) (raa * (rab * rac)) (@Monomial.Proof.rfl' (raa * rad))
       (@Monomial.Proof.rfl' (raa * (rab * rac))) wbc))) (@Monomial.Proof.dist (raa * rab) (rac) (rae ^ m) (raa * (rab * rac)) (raa * rab * rae ^ m) (@Monomial.Proof.join (raa * rab * rac) (raa * (rab * rac)) (raa * (rab * (rac * 1))) (@Monomial.Proof.merge
       (raa * rab) (rac) (raa * (rab * 1)) (rac * 1) (raa * (rab * (rac * 1))) (@Monomial.Proof.merge (raa) (rab) (raa * 1) (rab * 1) (raa * (rab * 1)) wbg wbh (@Monomial.Proof.takeL (raa) 1 (rab * 1) (rab * 1) (@Monomial.Proof.left (rab * 1)))) wbi
       (@Monomial.Proof.takeL (raa) (rab * 1) (rac * 1) (rab * (rac * 1)) wbj)) (@Monomial.Proof.merge (raa) (rab * rac) (raa * 1) (rab * (rac * 1)) (raa * (rab * (rac * 1))) wbg (@Monomial.Proof.merge (rab) (rac) (rab * 1) (rac * 1) (rab * (rac * 1)) wbh wbi
       wbj) (@Monomial.Proof.takeL (raa) 1 (rab * (rac * 1)) (rab * (rac * 1)) (@Monomial.Proof.left (rab * (rac * 1)))))) (@Monomial.Proof.rfl' (raa * rab * rae ^ m)) wbe))))) (mulW 26214399 (testRev (minusW (step waS)) (plusW waU) (@Rules.compareEq false
       (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rab * rac)) wbl)))))) (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW waY)) (plusW (step waU)) ((@Asym.costSpecs waN 1048576 waI
       (@Asym.envelopeLeft waN waJ waL wbn)).1))) (mulW 26214374 (testLT (sM 65536 (minusW waT)) (aP waV (sP 1048576 (plusW wba))) wbt))) (sumW (mulW 26214399 (testEq (minusW (start waP)) (aP (plusW (step waR)) (plusW waQ)) wbL)) (mulW 26214399 (testRev (aM
       (minusW (step waT)) (minusW (step waR))) (plusW waZ) (wbM.2.2.2.2.2.2.2.2.2.2.1 wbO))))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW waZ) (minusW waQ)) (plusW (step waZ)) (wbP.2.2.2.2.2.2.2.2.2.2.1 (wbP.1 wbO wbK)))) (mulW 1717985279999 (testLT (sM
       kQ1 (minusW wba)) (plusW waT) wcu))) (sumW (mulW 26214399 (testEq (minusW waU) (aP (plusW waY) (plusW (step waQ))) wdp)) (mulW 26214399 (testLE (minusW waR) (aP (plusW (step waS)) (sP 6 (plusW (step waY)))) (@Rules.compareLe false false false 0 6 (raa *
       rad) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rab * rac)) ((@Rules.mul_rules false (raa) (rad)).1 wbN wdn) (endLE (plusW (step wdC)) (sM 64 (minusW (step wdF))) kQ3 (sumW (sumW (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW wdB)) (plusW
       wdH) ((@Asym.costSpecs wbz 1048576 (V z ^ count6) (@Asym.envelopeLeft wbz wbw wbx wdI)).1))) (mulW 1562788484864138579199520800084390609525254527317326990189019890261688319 (testLT wdJ wdP war))) (sumW (mulW
       24390723324542191887104957390526627401066086399 (testRev wdJ (plusW wdO) wbX)) (sumW (mulW 243907233245421918871049573612532298231578623 (testLT (sM 100 (minusW wdN)) (sP 70 wdP) wbb.2)) (mulW 1647970925953746206232548055449599 (testLT (minusW wdH)
       (plusW wdE) (@Asym.wideHead false wbz 0 wdr (@Asym.wideTail false wbz 0 wdq wdR))))))) (sumW (sumW (mulW kQ3 (testRev (minusW (step wdC)) (plusW wdD) wdS.2)) (mulW kQ3 (testEq (minusW (step wdz)) (plusW wdy) ((((@Rules.pow_rules false (10 ^ 6 / (1 - 1 /
       2) ^ 7) count4).2).2).1)))) (sumW (mulW kQ4 (testRev (minusW wdw) (plusW (step wdy)) wbd)) (sumW (mulW kQ4 (testRev (minusW wdt) (plusW (step wdt)) wbG.2.1)) (mulW kQ5 (testRev wdT (plusW wdv) (@Rules.compareEq false wce waO wck))))))) (sumW (sumW (sumW
       (mulW 24390723324542191887104573692395214726810828799 (testRev (sM 53 (minusW wdL)) (plusW (start wds)) wdU.2.1)) (mulW kQ3 (testEq (minusW wdy) (aP (plusW (step wdM)) (plusW wdM)) (@Monomial.Proof.dist waH (rag) (@RealTerm.add (rak) (rah)) (rag *
       Rules.L false (10 ^ 6 / (1 - 1 / 2) ^ 7)) (@RealTerm.add (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rak) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rah)) (@Monomial.Proof.join (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rag) (rag * Rules.L
       false (10 ^ 6 / (1 - 1 / 2) ^ 7)) (rag * (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)) (@Monomial.Proof.merge waH (rag) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (rag * 1) (rag * (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)) wdV wdW
       (@Monomial.Proof.takeR (rag) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) 1 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (@Monomial.Proof.right (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)))) (@Monomial.Proof.merge (rag) waH (rag * 1)
       (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (rag * (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)) wdW wdV (@Monomial.Proof.takeL (rag) 1 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)
       (@Monomial.Proof.left (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1))))) (@Monomial.Proof.add waH (rak) (rah) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rak) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rah) wdX wdY) (@Rules.nat_add (12 *
       count9) count6))))) (sumW (mulW kQ4 (testRev (minusW (step wdx)) (plusW wdw) wbf)) (sumW (mulW kQ3 (testEq (minusW (step wdM)) (plusW (step wdL)) (@Monomial.Proof.dist waH (rak) (raj * rad) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rak) (Rules.L
       false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (raj * rad)) wdX wdZ (@Rules.nat_mul 12 count9)))) (mulW kQ6 (testRev (minusW (step wdK)) (plusW wdM) (@Monomial.Proof.dist waH (rah) (rai * raf) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rah) (Rules.L false
       (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rai * raf)) wdY wea (@Rules.nat_mul 8 (z ^ 53)))))))) (sumW (sumW (mulW kQ3 (testEq (minusW (step wdL)) (sP 12 web) (@Monomial.Proof.dist waH (raj * rad) (@RealTerm.scale 12 (rad)) (Rules.L false (10 ^ 6 * ((1 - 1 / 2)
       ^ 7)⁻¹) * (raj * rad)) (@RealTerm.scale 12 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad)) wdZ (@Monomial.Proof.scale waH 12 (rad) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad) wbk) (@Rules.Scale.linear (raj * rad) (rad) false 12 0
       (@Rules.Scale.left (raj) (rad) false 12 1 (@Rules.Scale.nat 12)))))) (sumW (mulW kQ6 (testRev (sM 8 (minusW (step wdG))) (plusW (step wdK)) (@Monomial.Proof.dist waH (rai * raf) (@RealTerm.scale 8 (raf)) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) *
       (rai * raf)) (@RealTerm.scale 8 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raf)) wea (@Monomial.Proof.scale waH 8 (raf) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raf) wec) (@Rules.Scale.linear (rai * raf) (raf) false 8 0 (@Rules.Scale.left
       (rai) (raf) false 8 1 (@Rules.Scale.nat 8)))))) (mulW 109951162777599 (testEq (minusW (step wdH)) (plusW (step wdF)) wbl)))) (sumW (mulW kQ7 (testRev (minusW (step wdE)) (plusW (step wdG)) (@Monomial.Proof.dist waH (raf) (raa ^ 53) (Rules.L false (10 ^
       6 * ((1 - 1 / 2) ^ 7)⁻¹) * raf) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raa ^ 53) wec (@Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raa ^ 53)) wed))) (sumW (mulW kQ7 (testRev (nM (plusW wdC)) (plusW (step wdD))
       (@Monomial.Proof.dist (raa ^ 53) wcw (@RealTerm.neg wcB) (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7)⁻¹) (@RealTerm.neg (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7))) wee (@Monomial.Proof.neg (raa ^ 53) wcB (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7))
       wef) wda.1))) (mulW kQ7 (testEq (minusW wdC) (sP 7 (plusW wdA)) (@Monomial.Proof.dist (raa ^ 53) wcB (@RealTerm.scale 7 wcF) (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7)) (@RealTerm.scale 7 (raa ^ 53 * Rules.L false (1 - 1 / 2))) wef
       (@Monomial.Proof.scale (raa ^ 53) 7 wcF (raa ^ 53 * Rules.L false (1 - 1 / 2)) (@Monomial.Proof.rfl' (raa ^ 53 * Rules.L false (1 - 1 / 2)))) wcZ.2.1)))))))) (sumW (sumW (sumW (sumW (mulW 1647970925953746206232548055449574 (testLE (sM 1048576 (minusW
       wdM)) (plusW wdH) ((@Asym.costSpecs wbz 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rah) (@Asym.envelopeRight wbz wbw wbx wdI)).1))) (mulW kQ3 (testLT (minusW wdD) (plusW (step wdA)) (@liftLt false (Real.exp (raa * rad)) ((10 ^ 6 / (1 - 1 /
       2) ^ 7) ^ count4 * V z ^ count6) weS wdS.1)))) (sumW (mulW kQ3 (testEq (minusW (step wdA)) (aP (plusW (step wdz)) (plusW wdz)) ((((((((((((@Rules.mul_rules false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4) (V z ^ count6)).2).2).2).2).2).2).2).2).2).2).1
       (@chainWS wau (Real.exp (raa * rad)) ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * V z ^ count6) (@RealTerm.weaken wau (Real.exp (raa * rad)) wdS.1) weS)))) (sumW (mulW 1292708336200736170016542405696946380520973926399 (testLT (sM 65536 (minusW wdK)) (aP
       (plusW wdL) weg) wbt)) (mulW 383698131412674255257599 (testLT (sM 65536 (minusW wdF)) (aP (plusW wdG) weg) (((@Rules.log_rules false waB).2).1 (@RealTerm.weaken wau waB (@chainWS wau wbz waB wbE (@Asym.wideHead false wbz 2 waB wdQ))))))))) (sumW (sumW
       (mulW 25146040740261019992562073599 (testLT (sM 65536 (minusW wdE)) (aP (plusW wdF) weg) (((@Rules.log_rules false wdq).2).1 (@RealTerm.weaken wau wdq (@chainWS wau wbz wdq wbE (@Asym.wideHead false wbz 1 wdq wdR)))))) (mulW 26214399 (testLT (sM 65536
       (minusW wdz)) (aP (plusW wdB) weg) (((@Rules.log_rules false (V z ^ count6)).2).1 ((@Rules.pow_rules false (V z) count6).1 (@RealTerm.weaken wau (V z) waw)))))) (sumW (mulW 383692276733158673612799 (testRev (aM (minusW wdG) wdT) (plusW weh)
       (wej.2.2.2.2.2.2.1 (wei.1 wbF wcR)))) (sumW (mulW kQ4 (testLT (sM 65536 (minusW weh)) (aP (plusW wdt) weg) (((@Rules.log_rules false (rab * Rules.L false rae)).2).1 (wej.1 ((@Rules.nat_rules m).1) (@RealTerm.weaken wau waO wcR))))) (mulW kQ4 (testRev
       (aM (minusW wdG) (minusW (step wdt))) (plusW (step wdx)) wbL)))))) (sumW (sumW (sumW (mulW kQ5 (testRev (aM wek (minusW wdv)) (plusW (step wdv)) (wem.2.2.2.2.2.2.1 (wel.1 (wdU.1 wbN) wdf)))) (mulW 275403627638427013997723486599151370239999 (testLT (sM
       65536 (minusW (step wdv))) (aP (plusW (step wdB)) weg) (((@Rules.log_rules false (raa ^ 53 * Rules.Scale.K false 2 1)).2).1 (wem.1 (@chainWW wau (raf) (raa ^ 53) ((@Rules.nat_rules (z ^ 53)).1) (@RealTerm.eqLe (raf) (raa ^ 53) wed)) (@RealTerm.weaken
       wau wce wdf)))))) (sumW (mulW 18048852140911952789355190110038717358722252799 (testLT (minusW wdO) (aP (plusW (step wdN)) wen) (@Rules.compareLt false false false 0 1 1 waO war (endLT (plusW weq) (sM 2 (minusW (start wep))) 99 (sumW (mulW 1 (testLT (sM
       69 (minusW weq)) (sP 100 (plusW (start wep))) wbb.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wep)) (plusW weq) war))) rfl)))) (sumW (mulW 84718933521251445638204123099755077993822547240550399 (testLT (sM kQ1
       (minusW (step wdO))) (plusW wdK) wcu)) (mulW kQ8 (testRev (aM wek (minusW wdu)) (plusW (step wdu)) (wer.2.2.2.2.2.2.2.2.2.2 wes)))))) (sumW (sumW (mulW 96769274652561021389004017252093971660799 (testLT (sM 65536 (minusW (step wdu))) (aP (minusW wdA)
       weg) (((@Rules.log_rules false (raa ^ 53 * Rules.L false (1 - 1 / 2))).2).2 (@RealTerm.weaken (raa ^ 53 * Rules.L false (1 - 1 / 2)) wau wes)))) (sumW (mulW kQ4 (testRev (aM (minusW wdx) (minusW (step wdy))) (plusW (step wdw)) wdp)) (mulW 89335319756799
       (testLT (sM 65536 (minusW (step wdw))) (aP web weg) (((@Rules.log_rules false (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad)).2).1 (@RealTerm.weaken wau (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rad) wdo)))))) (sumW (mulW kQ4 (testLT (aM
       (minusW wdO) (sM 4 (minusW wdN))) (plusW wdx) (@Rules.compareLt false false false 4 0 1 waH war (endLT (sP 16 (plusW weu)) (minusW (start wet)) 6399 (sumW (testLT (sM 118887 (minusW weu)) (sP 6400 (plusW (start wet))) (endLT (sP 118887 (plusW (step
       wew))) (sM 6400 (minusW wew)) 3 (sumW (mulW 255 (testLT (sM 483 wex) (sP 100 (plusW wev)) (endLT (sP 483 (plusW wez)) (sM 100 (minusW wey)) 0 (sumW (testLT (sM 100 (minusW (step wey))) (sM 483 (minusW wez)) (endLT (sP 100 (plusW (step weA))) (nM (sP 483
       (plusW weB))) 0 (sumW (mulW 6 (testLT (sM 100 (minusW weA)) (sM 69 (minusW weB)) weF)) (mulW 99 (testEq (minusW (step weA)) (sP 7 (plusW weA)) wcZ.2.1))) rfl)) (mulW 99 (testRev (nM (plusW (step wey))) (plusW wey) wda.1))) rfl))) (sumW (mulW 99 (testLT
       (sM 3519 wex) (sP 256 (plusW (step wev))) wct)) (mulW 25599 (testRev (aM (minusW wev) (minusW (step wev))) (plusW wew) wdm)))) rfl)) (mulW 16486 (testLT (Pack.zeroM (Pack.Env.mk 501148 (Pack.up 501148 (Pack.up 501148 1)) wet)) (plusW weu) war))) rfl))))
       (sumW (mulW kQ8 (testLT (minusW wdO) (aP (plusW wdu) wen) (@Rules.compareLt false false true 0 1 1 wcF war (endLT (plusW weH) (sM 2 (nM (plusW (start weG)))) 99 (sumW (mulW 1 (testLT (sM 100 (minusW (start weG))) (sM 69 (minusW weH)) weF)) (mulW 37
       (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) weG)) (plusW weH) war))) rfl)))) (mulW 216002845206609422743312538509138329599 (testLE (aM (sM 64 (minusW (step wdD))) (sM 1275 (minusW (step wdB)))) (sP 64 (plusW (step wdE)))
       (@Project.posLe (raa ^ 53) (@RealTerm.add weI weJ) (@RealTerm.scale 64 waH) (@RealTerm.add weK weL) (@RealTerm.scale 64 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raa ^ 53)) (@Monomial.Proof.add (raa ^ 53) weI weJ weK weL (@Monomial.Proof.scale
       (raa ^ 53) 64 wcw (raa ^ 53 * Rules.L false ((1 - 1 / 2) ^ 7)⁻¹) wee) (@Monomial.Proof.scale (raa ^ 53) 1275 wce (raa ^ 53 * Rules.Scale.K false 2 1) (@Monomial.Proof.rfl' (raa ^ 53 * Rules.Scale.K false 2 1)))) (@Monomial.Proof.scale (raa ^ 53) 64 waH
       (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raa ^ 53) (@Monomial.Proof.join (raa ^ 53 * Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹)) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * raa ^ 53) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (raa ^ 53
       * 1)) (@Monomial.Proof.merge (raa ^ 53) waH (raa ^ 53 * 1) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (raa ^ 53 * 1)) weM wdV (@Monomial.Proof.takeR waH (raa ^ 53 * 1) 1 (raa ^ 53 * 1)
       (@Monomial.Proof.right (raa ^ 53 * 1)))) (@Monomial.Proof.merge waH (raa ^ 53) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (raa ^ 53 * 1) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (raa ^ 53 * 1)) wdV weM (@Monomial.Proof.takeL waH 1 (raa ^
       53 * 1) (raa ^ 53 * 1) (@Monomial.Proof.left (raa ^ 53 * 1)))))) (wdU.1 wbN) (endLE (aP (sP 64 (plusW weN)) (sP 1275 (plusW (step weO)))) (sM 64 (minusW weQ)) 1 (sumW (sumW (mulW 2 (testLE (sM 594 (minusW weP)) (sP 256 (plusW (step weN))) wcq)) (mulW
       127 (testRev (aM (sM 6 weR) (minusW weO)) (plusW (step weP)) wcs))) (sumW (mulW 1781 (testEq weR (plusW weP) wck)) (sumW (mulW 127 (testRev (sM 6 (minusW (step weN))) (plusW weO) wcr)) (mulW 127 (testRev (aM (minusW weN) (minusW (step weP))) (plusW weQ)
       wdm))))) rfl)))))))))) rfl)))))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

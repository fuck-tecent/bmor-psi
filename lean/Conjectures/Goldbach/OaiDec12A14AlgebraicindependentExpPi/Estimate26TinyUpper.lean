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
-- Arithmetic certificate for tinyUpper. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 5450897460088804465268406452224100
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 1569273039322387588093571004596561740600893594530111238974600
private abbrev kQ3 : ℕ := 52717846605786576730385022546224807355064152269064988262400
private abbrev kQ4 : ℕ := 858993459199
private abbrev kQ5 : ℕ := 3689348814741910323199
private abbrev kQ6 : ℕ := 5077488442381442534041195600
private abbrev kQ7 : ℕ := 1915619426082361073052869900649052273281475344018964500
private abbrev kQ8 : ℕ := 2571140102700230607761297232515189091459812853107974618251264400
private abbrev kQ9 : ℕ := 1197262141301475670658044678257689099105142062999145200
private abbrev kQ10 : ℕ := 5450897460088804465268407815372900
private abbrev kQ11 : ℕ := 39231885846166754776100481140656256640673403620977088922200
private abbrev kQ12 : ℕ := 107374182399
private abbrev kQ13 : ℕ := 461168601842738790399
private abbrev kQ14 : ℕ := 7036874417766399
private abbrev kQ15 : ℕ := 6990774909668588788497175961141252
private abbrev kQ16 : ℕ := 106462824489076771887861727244
private abbrev kQ17 : ℕ := 86008548605082944207313589041061605645708019334477616367595680565660900
private abbrev kQ18 : ℕ := 5198381024342905451518367000
private abbrev kQ19 : ℕ := 9578097130411805365258898605664279979980645398996582500
private abbrev kQ20 : ℕ := 3129968892664491404482545188028885409102936025574677308941300
private abbrev kQ21 : ℕ := 22517998136852479
private abbrev kQ22 : ℕ := 18446715926211880550399
private abbrev kQ23 : ℕ := 4294960742399
private abbrev kQ24 : ℕ := 30223606658967572106444799
private abbrev kQ25 : ℕ := 1127219174
private abbrev kQ26 : ℕ := 73873435852799
private abbrev kQ27 : ℕ := 14073748835532799
private abbrev kQ28 : ℕ := 1747693727417147197124293990285312
private abbrev kQ29 : ℕ := 26667689932512622026432708608
private abbrev kQ30 : ℕ := 51983810243429054467276800
private abbrev kQ31 : ℕ := 1208925819614629173657600
private abbrev kQ32 : ℕ := 26615706122269192971965431808
private abbrev kQ33 : ℕ := 406123445469195449401344
private abbrev kQ34 : ℕ := 6196951987750174720
private abbrev kQ35 : ℕ := 5909873950720
private abbrev kQ36 : ℕ := 235397748201384994406399
private abbrev kQ37 : ℕ := 1011025630076991372880630933094399
private abbrev kQ38 : ℕ := 6683852799
private abbrev kQ39 : ℕ := 3591884585592422399
private abbrev kQ40 : ℕ := 112589990684262399
private abbrev kQ41 : ℕ := 36792607515766004121599
private abbrev kQ42 : ℕ := 8566446489599
private abbrev kQ43 : ℕ := 8566577561599

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_tinyUpper
    (j : ℕ)
    (D : ℕ)
    (hj : 0 < j)
    (hd : 0 < D)
    (R : ℝ)
    (hr : 1 ≤ R)
    (z : ℕ)
    (m : ℕ)
    (tiny : ℝ)
    (ht : 0 < tiny)
    (ht' : tiny ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))))
    (evt321 : Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))))) 3 (rc z))
    (evt508 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))))))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ) ^ 43))) 3 (rc m)) :
    tiny * ((rc ((j + 1) * (2 ^ m + 1))) * ((rc ((j + 1) * (2 ^ m + 1))) ^ ((j + 1) * (2 ^ m + 1)) * ((rc D) * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) < Real.exp ((rc (m * 2 ^ m)) / 4) / 2 := by
  exact (
    let raa := (rc m);
    let rab := (rc z);
    let rac := (rc (2 ^ m));
    let rad := (rc (2 ^ m + 1));
    let rae := (rc (m * 2 ^ m));
    let raf := (rc j);
    let rag := (rc ((j + 1) * (2 ^ m + 1)));
    let rah := (rc 2);
    let rai := (rc D);
    let raj := (rc 1);
    let rak := (rc (j + 1));
    let ral := (rc 0);
    let waa := @Rules.L false (rag);
    let wab := @Rules.L false waa;
    let wac := @Rules.L false (rag * Rules.L false rag);
    let wad := @Rules.L false (raa * rac);
    let wae := @Rules.L false (raa);
    let waf := @Rules.L false (rak * rad);
    let wag := @Rules.L false (rab);
    let wah := @Rules.L false wag;
    let wai := @Asym.costOf 1048576 1;
    let waj := @Asym.costOf 1048576 2;
    let wak := @Asym.envelope wai waj;
    let wal := @Rules.L false (rak);
    let wam := @Asym.costOf 1048576 wal;
    let wan := @Rules.L false (rai * (2 * R));
    let wao := @Rules.L false wan;
    let wap := @Asym.costOf 1048576 wao;
    let waq := @Rules.L false 2;
    let war := @Rules.L false waq;
    let was := @Asym.costOf 1048576 war;
    let wat := @Asym.envelope wap was;
    let wau := @Asym.envelope wam wat;
    let wav := @Asym.envelope wak wau;
    let waw := @Rules.L false (raa * Rules.L false rah);
    let wax := @Rules.L false (raa * rah ^ m);
    let way := @Rules.L false (rab ^ 43);
    let waz := @Rules.L false (rah ^ m);
    let waA := @Rules.L false (rab ^ 43 * (raa * rac));
    let waB := stack wab (stack wac (stack wad (stack wae (stack waf (stack wah (stack wag (stack wav (stack war (stack waw (stack wax (stack way (stack waz (stack waA (stack waa (stack waq (stack 1 (@Pack.Slots.nil kQ0)))))))))))))))));
    let waC := step (start waB);
    let waD := step (step waC);
    let waE := step (step waD);
    let waF := step (step waE);
    let waG := plusW (step waE);
    let waH := @Asym.wideTail false wav 2 (rab) (id evt321);
    let waI := @Asym.wideHead false wav 2 wag waH;
    let waJ := step (step waF);
    let waK := step (step waJ);
    let waL := step (step waK);
    let waM := step (step waL);
    let waN := plusW (step waM);
    let waO := @Rules.one_rule;
    let waP := @Rules.log_two_false;
    let waQ := @Rules.nat_mul (j + 1) (2 ^ m + 1);
    let waR := @Rules.compareEq false (rag) (rak * rad) waQ;
    let waS := @Rules.npowLit false (rab) 43 rfl;
    let waT := @Rules.nat_pow 2 m;
    let waU := @Rules.compareEq false (raa * rac) (raa * rah ^ m) (@Monomial.Proof.dist (raa) (rac) (rah ^ m) (raa * rac) (raa * rah ^ m) (@Monomial.Proof.rfl' (raa * rac)) (@Monomial.Proof.rfl' (raa * rah ^ m)) waT);
    let waV := @RealTerm.reflex wav;
    let waW := @Asym.envelopeRight wav wak wau waV;
    let waX := @Asym.envelopeRight wav wam wat waW;
    let waY := @RealTerm.zero;
    let waZ := @Pack.Slots.nil 4194308;
    let wba := stack wav (stack 1 waZ);
    let wbb := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wba;
    let wbc := step (start wba);
    let wbd := @Asym.envelopeLeft wav wak wau waV;
    let wbe := endLT (Pack.zeroP wbb) (minusW (start wba)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbb) (plusW wbc) waO)) (testLE (sM 1048576 (minusW wbc)) (plusW (start wba)) ((@Asym.costSpecs wav 1048576 1 (@Asym.envelopeLeft wav wai waj wbd)).1))) rfl;
    let wbf := @RealTerm.weaken waY wav wbe;
    let wbg := ((@Rules.log_rules false wag).2).1 (@RealTerm.weaken waY wag (@chainWS waY wav wag wbf waI));
    let wbh := @Rules.mul_rules false (raa) (@Rules.L false (rah));
    let wbi := @Asym.costOf 1048576 wav;
    let wbj := @Asym.costOf 1048576 (rab ^ 43);
    let wbk := @Asym.envelope wbi wbj;
    let wbl := stack wav (stack wbk waZ);
    let wbm := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbl;
    let wbn := step (start wbl);
    let wbo := @RealTerm.reflex wbk;
    let wbp := @RealTerm.weaken waY wbk (endLT (Pack.zeroP wbm) (minusW wbn) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbm) (plusW (start wbl)) wbe)) (testLE (sM 1048576 (minusW (start wbl))) (plusW wbn) ((@Asym.costSpecs wbk 1048576 wav (@Asym.envelopeLeft
       wbk wbi wbj wbo)).1))) rfl);
    let wbq := @chainWS waY wbk (raa) wbp (@Asym.wideHead false wbk 3 (raa) (id evt508));
    let wbr := stack waq (stack 1 (@Pack.Slots.nil 676));
    let wbs := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wbr;
    let wbt := step (start wbr);
    let wbu := endLT (Pack.zeroP wbs) (minusW (start wbr)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wbs) (plusW wbt) (@RealTerm.weaken waY 1 waO))) (testLT (sM 69 (minusW wbt)) (sP 100 (plusW (start wbr))) waP.1)) rfl;
    let wbv := wbh.1 wbq wbu;
    let wbw := wbh.2.2.2.2.2.2.2.2.2.2.1 wbv;
    let wbx := @Rules.mul_rules false (raa) (rah ^ m);
    let wby := (@Rules.pow_rules false (rah) m).2;
    let wbz := @Pack.Slots.nil 12;
    let wbA := stack 2 (stack 1 wbz);
    let wbB := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbA;
    let wbC := step (start wbA);
    let wbD := @Rules.Scale.nat 2;
    let wbE := @Rules.Scale.linear 2 1 false 2 0 wbD;
    let wbF := wby.1 (endLT (Pack.zeroP wbB) (minusW (start wbA)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wbB) (plusW wbC) waO)) (testRev (sM 2 (minusW wbC)) (plusW (start wbA)) wbE)) rfl);
    let wbG := wbx.2.2.2.2.2.2.2.2.2.2.1 (wbx.1 wbq wbF);
    let wbH := @Rules.mul_rules false (rab ^ 43) (raa * rac);
    let wbI := @Asym.wideHead false wav 3 (rab) (id evt321);
    let wbJ := waS.2.1 (@chainWS waY wav (rab) wbf wbI);
    let wbK := @Rules.mul_rules false (raa) (rac);
    let wbL := @chainSW waY (rah ^ m) (rac) wbF (@RealTerm.eqGe (rac) (rah ^ m) waT);
    let wbM := wbK.1 wbq wbL;
    let wbN := wbH.1 wbJ wbM;
    let wbO := wbH.2.2.2.2.2.2.2.2.2.2.1 wbN;
    let wbP := @RealTerm.scale kQ1 1;
    let wbQ := @Rules.L false wah;
    let wbR := @Rules.L false 1;
    let wbS := @Asym.wideTail false wav 1 wag waH;
    let wbT := @chainWS waY wav wah wbf (@Asym.wideHead false wav 1 wah wbS);
    let wbU := stack waq (stack wbR (stack 1 (stack wbQ (@Pack.Slots.nil 83888720))));
    let wbV := step (start wbU);
    let wbW := step (step wbV);
    let wbX := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wbU;
    let wbY := @Rules.log_one_rule false;
    let wbZ := plusW (step wbV);
    let wca := start (stack waq (stack 1 (@Pack.Slots.nil 680)));
    let wcb := endLT (sP 10 (plusW wca)) (sM 7 (minusW (step wca))) 9 (testLT (sM 100 (minusW wca)) (sP 70 (plusW (step wca))) waP.2) rfl;
    let wcc := @RealTerm.scale 2097152 1;
    let wcd := start (stack wav (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wce := step (step wcd);
    let wcf := @RealTerm.scale 2 1;
    let wcg := endLE (sP 2097152 (plusW wce)) (minusW wcd) 0 (sumW (mulW 1048575 (testLE (sM 2 (minusW wce)) (plusW (step wcd)) (@RealTerm.eqGe 2 wcf wbE))) (testLE (sM 1048576 (minusW (step wcd))) (plusW wcd) ((@Asym.costSpecs wav 1048576 2
       (@Asym.envelopeRight wav wai waj wbd)).1))) rfl;
    let wch := @Asym.wideHead false wav 0 wbQ (@Asym.wideTail false wav 0 wah wbS);
    let wci := @RealTerm.notLe wah wbP (@revLe (@RealTerm.le wah wbP) wbQ (@RealTerm.add wbR (@RealTerm.scale 64 waq)) (@Rules.compareLe false false false 0 64 wah 1 wbT) (endLT (aP (plusW wbV) (sP 64 (plusW (start wbU)))) (minusW wbW) 9 (sumW (sumW (mulW 9
       (testLE (minusW wbV) (Pack.zeroP wbX) (@RealTerm.eqLe wbR waY wbY))) (mulW 63 (testLT (sM 10 (minusW (start wbU))) (sP 7 wbZ) wcb))) (sumW (mulW 9 (testLT (sM 2097152 (minusW (step wbV))) (plusW wbW) (@chainWS wcc wav wbQ wcg wch))) (mulW 20971071
       (testLT (Pack.zeroM wbX) wbZ waO)))) rfl));
    let wcj := @Rules.mul_rules false (rag) waa;
    let wck := @Rules.mul_rules false (rak) (rad);
    let wcl := stack (raj) (stack (raf) (stack (rak) wbz));
    let wcm := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcl;
    let wcn := step (start wcl);
    let wco := Pack.zeroM wcm;
    let wcp := stack (raf - ral) (stack (raf) (stack (ral) wbz));
    let wcq := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcp;
    let wcr := step (start wcp);
    let wcs := Pack.zeroM wcq;
    let wct := @RealTerm.eqGe (ral) waY (@Rules.Scale.zeroLinear (ral) 1 false 1 (@Rules.Scale.nat 0));
    let wcu := @Asym.natLt 0 j hj;
    let wcv := endLT (Pack.zeroP wcq) (minusW wcr) 0 (sumW (testLE wcs (plusW (step wcr)) wct) (sumW (testLT wcs (plusW (start wcp)) (@Monomial.Proof.grew (ral) (raf) wcu.1)) (testEq (minusW (start wcp)) (aP (plusW wcr) (minusW (step wcr))) (@Rules.sub_rule
       (raf) (ral))))) rfl;
    let wcw := @Rules.Scale.linear (raj) 1 false 1 0 (@Rules.Scale.nat 1);
    let wcx := @RealTerm.eqGe (raj) 1 wcw;
    let wcy := @chainSW waY 1 (raj) waO wcx;
    let wcz := @Rules.nat_add j 1;
    let wcA := endLT (Pack.zeroP wcm) (minusW (step wcn)) 0 (sumW (testLT wco (plusW wcn) wcv) (sumW (testLE wco (plusW (start wcl)) (@RealTerm.weaken waY (raj) wcy)) (testRev (aM (minusW wcn) (minusW (start wcl))) (plusW (step wcn)) wcz))) rfl;
    let wcB := stack (raj) (stack (rac) (stack (rad) wbz));
    let wcC := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcB;
    let wcD := step (start wcB);
    let wcE := Pack.zeroM wcC;
    let wcF := @Rules.nat_rules (2 ^ m);
    let wcG := @Rules.nat_add (2 ^ m) 1;
    let wcH := endLT (Pack.zeroP wcC) (minusW (step wcD)) 0 (sumW (testLE wcE (plusW wcD) wcF.1) (sumW (testLT wcE (plusW (start wcB)) wcy) (testRev (aM (minusW wcD) (minusW (start wcB))) (plusW (step wcD)) wcG))) rfl;
    let wcI := wck.1 wcA wcH;
    let wcJ := @chainSW waY (rak * rad) (rag) wcI (@RealTerm.eqGe (rag) (rak * rad) waQ);
    let wcK := stack waq (stack waf (stack wbR wbz));
    let wcL := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcK;
    let wcM := step (start wcK);
    let wcN := Pack.zeroM wcL;
    let wcO := @RealTerm.eqGe wbR waY wbY;
    let wcP := @RealTerm.weaken waY waq wbu;
    let wcQ := @Pack.Slots.nil 16;
    let wcR := stack (rak * rad) (stack 1 wcQ);
    let wcS := step (start wcR);
    let wcT := start (stack (rad * raj) (stack (rad * raf) (stack (rak * rad) (stack 1 (@Pack.Slots.nil 24)))));
    let wcU := step (step wcT);
    let wcV := minusW (step wcU);
    let wcW := stack (rad * raf) (stack (raf * raj) (stack (raf * rac) (stack 1 wcQ)));
    let wcX := step (start wcW);
    let wcY := step (step wcX);
    let wcZ := @Monomial.Proof.rfl' (raf * rac);
    let wda := stack (raf) (stack (ral) (stack 1 wbz));
    let wdb := step (start wda);
    let wdc := @Monomial.Proof.rfl' (raf * raj);
    let wdd := @Monomial.Proof.single (raf);
    let wde := @Monomial.Proof.rfl' 1;
    let wdf := @Monomial.Proof.single (rad);
    let wdg := @Monomial.Proof.left (rad * 1);
    let wdh := @Monomial.Proof.right (rad * 1);
    let wdi := @Pack.Slots.nil 20;
    let wdj := start (stack (raj) (stack (rac) (stack (rad) (stack 1 wdi))));
    let wdk := step (step wdj);
    let wdl := minusW (step wdk);
    let wdm := @Monomial.Proof.rfl' (rad * raj);
    let wdn := @Monomial.Proof.single (rak);
    let wdo := @RealTerm.eqGe waa waf waR;
    let wdp := @chainSW waY waf waa (endLT (Pack.zeroP wcL) (minusW wcM) 0 (sumW (testLE wcN (plusW (step wcM)) wcO) (sumW (testLE wcN (plusW (start wcK)) wcP) (testLT (aM (minusW (step wcM)) (sM 1 (minusW (start wcK)))) (plusW wcM) (@Rules.compareLt false
       false false 1 0 1 (rak * rad) waO (endLT (sP 2 (plusW wcS)) (minusW (start wcR)) 0 (sumW (testLT (sM 3 (minusW wcS)) (plusW (start wcR)) (endLT (sP 3 (plusW (step wcU))) (minusW wcU) 0 (sumW (testLT wcV (plusW (step wcT)) (endLT (plusW wcY) (minusW
       (start wcW)) 0 (sumW (testLT (Pack.zeroM (Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 1)))) wcW)) (plusW (step wcX)) (@chainSW waY (raf * rah ^ m) (raf * rac) ((@Rules.mul_rules false (raf) (rah ^ m)).1 wcv wbF) (@RealTerm.eqGe (raf *
       rac) (raf * rah ^ m) (@Monomial.Proof.dist (raf) (rac) (rah ^ m) (raf * rac) (raf * rah ^ m) wcZ (@Monomial.Proof.rfl' (raf * rah ^ m)) waT)))) (sumW (testLE (minusW wcY) (plusW wcX) (@chainWW 1 (raf) (raf * raj) (endLE (plusW (step wdb)) (minusW (start
       wda)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wda)) (plusW wdb) wct) (testLE (aM (minusW wdb) (minusW (step wdb))) (plusW (start wda)) wcu.2)) rfl) (@RealTerm.eqGe (raf * raj) (raf) (@Monomial.Proof.dist
       (raf) (raj) 1 (raf * raj) (raf) wdc (@Monomial.Proof.join (raf * 1) (raf) (raf * 1) (@Monomial.Proof.merge (raf) 1 (raf * 1) 1 (raf * 1) wdd wde (@Monomial.Proof.right (raf * 1))) wdd) wcw)))) (testRev (aM (minusW (step wcX)) (minusW wcX)) (plusW (start
       wcW)) (@Monomial.Proof.dist (raf) (rad) (@RealTerm.add (rac) (raj)) (rad * raf) (@RealTerm.add (raf * rac) (raf * raj)) (@Monomial.Proof.join (raf * rad) (rad * raf) (raf * (rad * 1)) (@Monomial.Proof.merge (raf) (rad) (raf * 1) (rad * 1) (raf * (rad *
       1)) wdd wdf (@Monomial.Proof.takeL (raf) 1 (rad * 1) (rad * 1) wdg)) (@Monomial.Proof.merge (rad) (raf) (rad * 1) (raf * 1) (raf * (rad * 1)) wdf wdd (@Monomial.Proof.takeR (raf) (rad * 1) 1 (rad * 1) wdh))) (@Monomial.Proof.add (raf) (rac) (raj) (raf *
       rac) (raf * raj) wcZ wdc) wcG)))) rfl)) (sumW (testLE (sM 2 wcV) (plusW wcT) (@chainWW wcf (rad) (rad * raj) (endLE (sP 2 (plusW (step wdk))) (minusW wdk) 0 (sumW (testLE wdl (plusW (step wdj)) (wcF.2 wbL)) (sumW (testLE wdl (plusW wdj) wcx) (testRev
       (aM (minusW (step wdj)) (minusW wdj)) (plusW wdk) wcG))) rfl) (@RealTerm.eqGe (rad * raj) (rad) (@Monomial.Proof.dist (rad) (raj) 1 (rad * raj) (rad) wdm (@Monomial.Proof.join (rad * 1) (rad) (rad * 1) (@Monomial.Proof.merge (rad) 1 (rad * 1) 1 (rad *
       1) wdf wde wdh) wdf) wcw)))) (testRev (aM (minusW (step wcT)) (minusW wcT)) (plusW wcU) (@Monomial.Proof.dist (rad) (rak) (@RealTerm.add (raf) (raj)) (rak * rad) (@RealTerm.add (rad * raf) (rad * raj)) (@Monomial.Proof.join (rad * rak) (rak * rad) (rak
       * (rad * 1)) (@Monomial.Proof.merge (rad) (rak) (rad * 1) (rak * 1) (rak * (rad * 1)) wdf wdn (@Monomial.Proof.takeR (rak) (rad * 1) 1 (rad * 1) wdh)) (@Monomial.Proof.merge (rak) (rad) (rak * 1) (rad * 1) (rak * (rad * 1)) wdn wdf
       (@Monomial.Proof.takeL (rak) 1 (rad * 1) (rad * 1) wdg))) (@Monomial.Proof.add (rad) (raf) (raj) (rad * raf) (rad * raj) (@Monomial.Proof.rfl' (rad * raf)) wdm) wcz)))) rfl)) (testLT (Pack.zeroM (Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 1)) wcR)) (plusW
       wcS) waO)) rfl))))) rfl) wdo;
    let wdq := wcj.2.2.2.2.2.2.2.2.2.2.1 (wcj.1 wcJ wdp);
    let wdr := @Rules.L false (Real.exp (rae / 4) * 2⁻¹);
    let wds := @Rules.L false ((rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)));
    let wdt := @Rules.L false (rag ^ ((j + 1) * (2 ^ m + 1)));
    let wdu := @Rules.L false (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)));
    let wdv := @Rules.L false (Real.exp (rae / 4));
    let wdw := @Rules.L false (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))));
    let wdx := @Rules.L false tiny;
    let wdy := @Rules.L false (tiny * (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))));
    let wdz := @Rules.L false (Real.exp (-(rab ^ 43 * rae)));
    let wdA := @Rules.L false wae;
    let wdB := @Rules.L false wdA;
    let wdC := @Rules.Scale.K false 1 2;
    let wdD := @Rules.Scale.K false 2 1;
    let wdE := @Rules.L false (rag * Rules.L false (rai * (2 * R)));
    let wdF := stack wab (stack wac (stack wdr (stack wad (stack (rag * Rules.L false (rai * (2 * R))) (stack (rag * Rules.L false rag) (stack waf (stack (raa * rac) (stack wds (stack wdt (stack wax (stack way (stack (rae) (stack (rab ^ 43) (stack waA (stack
       wdu (stack waa (stack (rae * 4⁻¹) (stack wdv (stack (rab ^ 43 * rae) (stack wdw (stack wdx (stack wdy (stack (-(rab ^ 43 * rae)) (stack wdz (stack wdB (stack wdA (stack wae (stack wbk (stack wah (stack wag (stack (rab) (stack (rab ^ 43 * (raa * rac))
       (stack wdC (stack waz (stack wdD (stack waq (stack wao (stack wdE (stack wbR (stack 1 (@Pack.Slots.nil kQ2)))))))))))))))))))))))))))))))))))))))));
    let wdG := step (start wdF);
    let wdH := step (step wdG);
    let wdI := step (step wdH);
    let wdJ := step (step wdI);
    let wdK := step (step wdJ);
    let wdL := step (step wdK);
    let wdM := step (step wdL);
    let wdN := step (step wdM);
    let wdO := step (step wdN);
    let wdP := step (step wdO);
    let wdQ := step (step wdP);
    let wdR := step (step wdQ);
    let wdS := step (step wdR);
    let wdT := step (step wdS);
    let wdU := step (step wdT);
    let wdV := step (step wdU);
    let wdW := plusW (step wdV);
    let wdX := Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up
       kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2
       (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 1))))))))))))))))))))))))))))))))))))))))) wdF);
    let wdY := step (step wdV);
    let wdZ := step (step wdY);
    let wea := step (step wdZ);
    let web := step (step wea);
    let wec := plusW (step web);
    let wed := @Asym.wideTail false wbk 2 (raa) (id evt508);
    let wee := @Asym.wideTail false wbk 1 wae wed;
    let wef := @Asym.wideHead false wbk 0 wdB (@Asym.wideTail false wbk 0 wdA wee);
    let weg := (@Rules.exp_false (-(rab ^ 43 * rae))).2;
    let weh := @Rules.neg_rule (rab ^ 43 * rae);
    let wei := @Rules.exp_false (rae / 4);
    let wej := @Rules.Scale.right (rae) (4⁻¹) false 1 4 (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4));
    let wek := @Rules.Scale.linear (rae * 4⁻¹) (rae) false 1 3 wej;
    let wel := minusW (step wdN);
    let wem := minusW (step wdU);
    let wen := @Rules.nat_mul m (2 ^ m);
    let weo := (((@Rules.pow_rules false (rag) ((j + 1) * (2 ^ m + 1))).2).2).1;
    let wep := plusW (step wdH);
    let weq := (((@Rules.pow_rules false (rai * (2 * R)) ((j + 1) * (2 ^ m + 1))).2).2).1;
    let wer := plusW (step wdZ);
    let wes := @Rules.Scale.K2 false;
    let wet := @Monomial.Proof.dist (rab ^ 43) (rae) (raa * rac) (rab ^ 43 * rae) (rab ^ 43 * (raa * rac)) (@Monomial.Proof.rfl' (rab ^ 43 * rae)) (@Monomial.Proof.rfl' (rab ^ 43 * (raa * rac))) wen;
    let weu := @Rules.Scale.Kinv false 2;
    let wev := (@Asym.costSpecs wbk 1048576 (rab ^ 43) (@Asym.envelopeRight wbk wbi wbj wbo)).1;
    let wew := @liftLe false tiny (Real.exp (-(rab ^ 43 * rae))) ht' ht;
    let wex := sP 1048576 wec;
    let wey := (@Rules.nat_rules z).1;
    let wez := ((@Rules.log_rules false (rab)).2).1 wey;
    let weA := @Rules.Scale.right (Real.exp (rae / 4)) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1 wbD);
    let weB := (@Rules.Scale.lift false (Real.exp (rae / 4) * 2⁻¹) (Real.exp (rae / 4)) false 1 2 weA rfl).1 wei.1;
    let weC := stack (Real.exp (rae / 4) * 2⁻¹) (stack (Real.exp (rae / 4)) wbz);
    let weD := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) weC;
    let weE := step (start weC);
    let weF := endLT (Pack.zeroP weD) (minusW (start weC)) 1 (sumW (testLT (Pack.zeroM weD) (plusW weE) wei.1) (testRev (minusW weE) (sP 2 (plusW (start weC))) (@Rules.Scale.linear (Real.exp (rae / 4) * 2⁻¹) (Real.exp (rae / 4)) false 1 1 weA))) rfl;
    let weG := ((@Rules.log_rules false wae).2).1 (@RealTerm.weaken waY wae (@chainWS waY wbk wae wbp (@Asym.wideHead false wbk 2 wae wed)));
    let weH := ((@Rules.log_rules false wdA).2).1 (@RealTerm.weaken waY wdA (@chainWS waY wbk wdA wbp (@Asym.wideHead false wbk 1 wdA wee)));
    let weI := (((((@Rules.mul_rules false tiny (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))).2).2).2).2).2;
    let weJ := plusW (step wdN);
    let weK := (((((@Rules.mul_rules false (rag) (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))).2).2).2).2).2;
    let weL := @Rules.mul_rules false (rag) wan;
    let weM := @Rules.L false (2 * R);
    let weN := @Rules.L false (rai);
    let weO := stack wan (stack weM (stack weN wbz));
    let weP := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) weO;
    let weQ := Pack.zeroM weP;
    let weR := step (start weO);
    let weS := stack (rai) (stack (ral) (stack (rai - ral) wbz));
    let weT := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) weS;
    let weU := Pack.zeroM weT;
    let weV := step (start weS);
    let weW := endLT (Pack.zeroP weT) (minusW (start weS)) 0 (sumW (testLE weU (plusW weV) wct) (sumW (testLT weU (plusW (step weV)) (@Monomial.Proof.grew (ral) (rai) ((@Asym.natLt 0 D hd).1))) (testEq (minusW (step weV)) (aP (plusW (start weS)) (minusW weV))
       (@Rules.sub_rule (rai) (ral))))) rfl;
    let weX := @chainWW waY wbR weN wcO (@liftLe false 1 (rai) ((@Rules.nat_rules D).2 weW) waO);
    let weY := @Rules.L false R;
    let weZ := stack wdD (stack weY (stack weM wbz));
    let wfa := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) weZ;
    let wfb := step (start weZ);
    let wfc := Pack.zeroM wfa;
    let wfd := @chainWW waY wbR weY wcO (@liftLe false 1 R hr waO);
    let wfe := @Rules.Scale.left 2 R false 2 1 wbD;
    let wff := @chainSW waY 1 R waO hr;
    let wfg := (@Rules.Scale.lift false (2 * R) R false 2 1 wfe rfl).1 wff;
    let wfh := @Rules.mul_rules false (rai) (2 * R);
    let wfi := stack (2 * R) (stack R wbz);
    let wfj := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wfi;
    let wfk := step (start wfi);
    let wfl := wfh.2.2.2.2.2.2.2.2.2.2.1 (wfh.1 weW (endLT (Pack.zeroP wfj) (minusW (start wfi)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wfj) (plusW wfk) wff)) (testRev (sM 2 (minusW wfk)) (plusW (start wfi)) (@Rules.Scale.linear (2 * R) R false 2 0 wfe))) rfl));
    let wfm := weL.1 wcJ (endLT (Pack.zeroP weP) (minusW (start weO)) 0 (sumW (testLE weQ (plusW (step weR)) weX) (sumW (testLT weQ (plusW weR) (endLT (Pack.zeroP wfa) (minusW (step wfb)) 0 (sumW (testLE wfc (plusW wfb) wfd) (sumW (testLT wfc (plusW (start
       weZ)) (@chainSW waY waq wdD wbu (@RealTerm.eqGe wdD waq wes))) (testRev (aM (minusW wfb) (minusW (start weZ))) (plusW (step wfb)) wfg))) rfl)) (testRev (aM (minusW (step weR)) (minusW weR)) (plusW (start weO)) wfl))) rfl);
    let wfn := weL.2.2.2.2.2.2.2.2.2.2.1 wfm;
    let wfo := ((@Rules.log_rules false (rag * Rules.L false (rai * (2 * R)))).2).1 (@RealTerm.weaken waY (rag * Rules.L false (rai * (2 * R))) wfm);
    let wfp := @Rules.L false (rad);
    let wfq := stack wfp (stack wal (stack waf wbz));
    let wfr := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wfq;
    let wfs := step (start wfq);
    let wft := Pack.zeroM wfr;
    let wfu := @Rules.nat_rules (2 ^ m + 1);
    let wfv := wck.2.2.2.2.2.2.2.2.2.2.1 wcI;
    let wfw := ((@Rules.log_rules false waa).2).1 (@chainWW waY waf waa (endLE (Pack.zeroP wfr) (minusW (step wfs)) 0 (sumW (testLE wft (plusW wfs) (@chainWW waY wbR wal wcO (@liftLe false 1 (rak) ((@Rules.nat_rules (j + 1)).2 wcA) waO))) (sumW (testLE wft
       (plusW (start wfq)) (@chainWW waY wbR wfp wcO (@liftLe false 1 (rad) (wfu.2 wcH) waO))) (testRev (aM (minusW wfs) (minusW (start wfq))) (plusW (step wfs)) wfv))) rfl) wdo);
    let wfx := stack 1 (@Pack.Slots.nil 1352);
    let wfy := stack wan wfx;
    let wfz := step (start wfy);
    let wfA := stack 1 (@Pack.Slots.nil 1476);
    let wfB := stack wan (stack weM (stack weN wfA));
    let wfC := step (start wfB);
    let wfD := step (step wfC);
    let wfE := stack wdD (stack weY (stack weM wfA));
    let wfF := step (start wfE);
    let wfG := step (step wfF);
    let wfH := start (stack wdD (stack waq (stack 1 (@Pack.Slots.nil 1076))));
    let wfI := step (step wfH);
    let wfJ := @Rules.compareLt false false false 0 1 1 wan waO (endLT (plusW wfz) (sM 2 (minusW (start wfy))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wfz)) (sP 100 (plusW (start wfy))) (endLT (sP 69 (plusW wfD)) (sM 100 (minusW (start wfB))) 0 (sumW (mulW 99
       (testLE (Pack.zeroM (Pack.Env.mk 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 1)))) wfB)) (plusW (step wfC)) weX)) (sumW (testLT (sM 69 (minusW wfD)) (sP 100 (plusW wfC)) (endLT (sP 69 (plusW wfG)) (sM 100 (minusW (step wfF))) 0 (sumW
       (mulW 99 (testLE (Pack.zeroM (Pack.Env.mk 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 1)))) wfE)) (plusW wfF) wfd)) (sumW (testLT (sM 69 (minusW wfG)) (sP 100 (plusW (start wfE))) (endLT (sP 69 (plusW wfI)) (sM 100 (minusW wfH)) 0 (sumW
       (testLT (sM 69 (minusW wfI)) (sP 100 (plusW (step wfH))) waP.1) (mulW 99 (testRev (minusW (step wfH)) (plusW wfH) wes))) rfl)) (mulW 99 (testRev (aM (minusW wfF) (minusW (start wfE))) (plusW (step wfF)) wfg)))) rfl)) (mulW 99 (testRev (aM (minusW (step
       wfC)) (minusW wfC)) (plusW (start wfB)) wfl)))) rfl))) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wfy)) (plusW wfz) waO))) rfl);
    let wfK := minusW (step wdH);
    let wfL := @RealTerm.scale 32 (rag * Rules.L false (rai * (2 * R)));
    let wfM := @Rules.L false (rac);
    let wfN := stack wfM (stack wad (stack wdB (stack wdA (stack wfp (stack wal (stack wae (stack waf (stack wbk (stack wbQ (stack wah (stack wag (stack wav (stack wax (stack way (stack waz (stack (rab ^ 43) (stack waa (stack waq (stack wao (stack wdE (stack 1
       (@Pack.Slots.nil kQ3))))))))))))))))))))));
    let wfO := step (start wfN);
    let wfP := step (step wfO);
    let wfQ := step (step wfP);
    let wfR := step (step wfQ);
    let wfS := step (step wfR);
    let wfT := step (step wfS);
    let wfU := step (step wfT);
    let wfV := step (step wfU);
    let wfW := step (step wfV);
    let wfX := step (step wfW);
    let wfY := plusW (step wfW);
    let wfZ := plusW (step wfT);
    let wga := (@Asym.costSpecs wav 1048576 wal (@Asym.envelopeLeft wav wam wat waW)).1;
    let wgb := step (step wfX);
    let wgc := @Rules.compareEq false (rac) (rah ^ m) waT;
    let wgd := (@Asym.costSpecs wav 1048576 wao (@Asym.envelopeLeft wav wap was waX)).1;
    let wge := sP 1048576 (plusW wgb);
    let wgf := plusW (step wfS);
    let wgg := ((@Rules.log_rules false (rab ^ 43)).2).1 (waS.1 wey);
    let wgh := start (stack (raj) (stack (rac) (stack (rad) wcQ)));
    let wgi := step (step wgh);
    let wgj := plusW (step wgh);
    let wgk := @RealTerm.notLe (raa * rac) wfL (@revLe (@RealTerm.le (raa * rac) wfL) wad (@RealTerm.add wdE (@RealTerm.scale 5 waq)) (@Rules.compareLe false false false 0 5 (raa * rac) (rag * Rules.L false (rai * (2 * R))) wbM) (endLT (aP (plusW (step wfX))
       (sP 5 wfY)) (minusW wfO) kQ4 (sumW (sumW (sumW (sumW (mulW 819199 (testLE (sM 1048576 (minusW wfQ)) wfZ wga)) (mulW 13179461651446644170450419613260461682322680581671181352959 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3
       (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3
       1)))))))))))))))))))))) wfN)) (plusW wgb) waO))) (sumW (mulW 51539607551 (testLT (sM 100 (minusW (step wfW))) (sP 70 (plusW wgb)) waP.2)) (sumW (mulW 1638399 (testLT (minusW (step wfT)) (plusW wfS) wch)) (mulW kQ5 (testLT (minusW (step wfR)) (plusW
       (step wfO)) wef))))) (sumW (sumW (mulW kQ4 (testEq (minusW wfW) (plusW wfR) waR)) (mulW 253530120045645880299340641075199 (testRev (sM 43 (minusW wfT)) (plusW (step wfU)) waS.2.2.1))) (sumW (mulW kQ4 (testEq (minusW (start wfN)) (plusW wfV) wgc)) (sumW
       (mulW kQ4 (testRev (minusW wfU) (plusW wfO) waU)) (mulW 819199 (testLE (sM 1048576 (minusW wfX)) wfZ wgd)))))) (sumW (sumW (sumW (mulW kQ5 (testLE (sM 1048576 (minusW (step wfV))) (plusW (step wfR)) wev)) (mulW 10901795161962772852871647566233599
       (testLT (sM 65536 (minusW (step wfS))) (aP (plusW wfT) wge) wbg))) (sumW (mulW 24 (testLT (sM 65536 (minusW wfS)) (aP wgf wge) (((@Rules.log_rules false wah).2).1 (@RealTerm.weaken waY wah wbT)))) (sumW (mulW kQ4 (testLT (sM 65536 (minusW wfP)) (aP
       (plusW (step wfQ)) wge) weG)) (mulW 56294995342131199 (testLT (sM 65536 (minusW (step wfO))) (aP (plusW wfP) wge) weH))))) (sumW (sumW (mulW 3868562622766813359059763199 (testLT (sM 65536 (minusW (step wfU))) (aP (plusW (step wfV)) wge) wgg)) (sumW
       (mulW kQ4 (testRev (aM (minusW (step wfQ)) (minusW wfV)) (plusW wfU) wbG)) (mulW kQ4 (testEq (minusW wfR) (aP (plusW wfQ) (plusW (step wfP))) wfv)))) (sumW (mulW kQ4 (testEq (minusW (step wfX)) (aP (plusW wfW) (plusW wfX)) wfn)) (sumW (mulW
       714460047734392281685796294900685209574 (testLT (sM kQ1 (minusW wgb)) wgf wci)) (mulW kQ4 (testLE (minusW (step wfP)) (aP (plusW (start wfN)) (sP 1 wfY)) (@Rules.compareLe false false false 0 1 (rad) (rac) wcH (endLE (plusW wgi) (sM 2 (minusW (step
       wgh))) 0 (sumW (testEq (minusW wgi) (aP wgj (plusW wgh)) wcG) (testLE (minusW wgh) wgj (@chainWW (raj) 1 (rac) (@RealTerm.eqLe (raj) 1 wcw) (wcF.2 wbL)))) rfl))))))))) rfl));
    let wgl := @RealTerm.scale 256 (rab);
    let wgm := @RealTerm.scale 8 waq;
    let wgn := stack wah (stack wag (stack way (stack waq (stack 1 (@Pack.Slots.nil kQ6)))));
    let wgo := step (start wgn);
    let wgp := step (step wgo);
    let wgq := plusW (step wgp);
    let wgr := @RealTerm.notLe (rab ^ 43) wgl (@revLe (@RealTerm.le (rab ^ 43) wgl) way (@RealTerm.add wag wgm) (@Rules.compareLe false false false 0 8 (rab ^ 43) (rab) wbJ) (endLT (aP (plusW wgo) (sP 8 (plusW wgp))) (minusW (step wgo)) 24 (sumW (sumW (mulW 1
       (testLT (sM 100 (minusW wgp)) (sP 70 wgq) waP.2)) (mulW 1269372110595360632340479859 (testLT (Pack.zeroM (Pack.Env.mk kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 1))))) wgn)) wgq waO))) (sumW (mulW 24 (testRev (sM 43 (minusW
       wgo)) (plusW (step wgo)) waS.2.2.1)) (sumW (mulW 1049 (testLT (sM 65536 (minusW (start wgn))) (aP (plusW wgo) (sP 1048576 wgq)) wbg)) (mulW 68812799 (testLT (sM kQ1 (minusW (step wgp))) (plusW (start wgn)) wci))))) rfl));
    let wgs := @RealTerm.scale 4 (rag * Rules.L false (rai * (2 * R)));
    let wgt := stack wad (stack wdB (stack wdA (stack wae (stack waf (stack wbk (stack wah (stack wag (stack (rab) (stack wav (stack wax (stack way (stack waz (stack (rab ^ 43) (stack waA (stack waa (stack wao (stack waq (stack wdE (stack 1 (@Pack.Slots.nil
       kQ7))))))))))))))))))));
    let wgu := step (start wgt);
    let wgv := step (step wgu);
    let wgw := step (step wgv);
    let wgx := step (step wgw);
    let wgy := step (step wgx);
    let wgz := step (step wgy);
    let wgA := step (step wgz);
    let wgB := step (step wgA);
    let wgC := step (step wgB);
    let wgD := plusW (step wgx);
    let wgE := step (step wgC);
    let wgF := sP 1048576 (plusW wgE);
    let wgG := @Rules.L false (rae);
    let wgH := stack wdr (stack wad (stack (rag * Rules.L false (rai * (2 * R))) (stack (rag * Rules.L false rag) (stack wds (stack wdt (stack wax (stack wgG (stack (rae) (stack (rab ^ 43) (stack wdu (stack waa (stack (rae * 4⁻¹) (stack wdv (stack (rab ^ 43 *
       rae) (stack wdw (stack wdx (stack wdy (stack (-(rab ^ 43 * rae)) (stack wdz (stack wdB (stack wdA (stack wae (stack wbk (stack wah (stack wag (stack (rab) (stack (rab ^ 43 * (raa * rac)) (stack war (stack waw (stack (raa * Rules.L false rah) (stack wdC
       (stack waz (stack wdD (stack waq (stack wao (stack wdE (stack wbR (stack 1 (@Pack.Slots.nil kQ8)))))))))))))))))))))))))))))))))))))));
    let wgI := step (start wgH);
    let wgJ := step (step wgI);
    let wgK := step (step wgJ);
    let wgL := step (step wgK);
    let wgM := step (step wgL);
    let wgN := step (step wgM);
    let wgO := step (step wgN);
    let wgP := step (step wgO);
    let wgQ := step (step wgP);
    let wgR := step (step wgQ);
    let wgS := step (step wgR);
    let wgT := step (step wgS);
    let wgU := step (step wgT);
    let wgV := step (step wgU);
    let wgW := Pack.zeroM (Pack.Env.mk kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up
       kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8
       (Pack.up kQ8 (Pack.up kQ8 (Pack.up kQ8 1))))))))))))))))))))))))))))))))))))))) wgH);
    let wgX := (@Rules.nat_rules (m * 2 ^ m)).1;
    let wgY := step (step wgV);
    let wgZ := step (step wgY);
    let wha := step (step wgZ);
    let whb := step (step wha);
    let whc := step (step whb);
    let whd := plusW (step whc);
    let whe := @Rules.compareEq false (rae) (raa * rac) wen;
    let whf := plusW (step wgI);
    let whg := plusW (step wha);
    let whh := sP 1048576 whd;
    let whi := minusW (step wgS);
    let whj := ((@Rules.log_rules false (raa * Rules.L false rah)).2).1 (wbh.2.2.2.2.1 ((@Rules.nat_rules m).1) wcP);
    let whk := stack waq wfx;
    let whl := step (start whk);
    let whm := @Rules.compareLt false false false 0 1 1 waq waO (endLT (plusW whl) (sM 2 (minusW (start whk))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW whl)) (sP 100 (plusW (start whk))) waP.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352
       (Pack.up 1352 1)) whk)) (plusW whl) waO))) rfl);
    let whn := stack wab (stack wac (stack wad (stack wdB (stack wdA (stack wae (stack waf (stack wbk (stack wah (stack wag (stack (rab) (stack wax (stack (raa * Rules.L false rah) (stack way (stack waz (stack (rab ^ 43) (stack waA (stack waa (stack waq (stack
       1 (@Pack.Slots.nil kQ9))))))))))))))))))));
    let who := step (start whn);
    let whp := step (step who);
    let whq := step (step whp);
    let whr := step (step whq);
    let whs := step (step whr);
    let wht := step (step whs);
    let whu := step (step wht);
    let whv := step (step whu);
    let whw := step (step whv);
    let whx := step (step whw);
    let why := minusW (step whu);
    let whz := sP 1048576 (plusW whx);
    let whA := plusW (step whw);
    let whB := @Rules.L false (rab ^ 43 * rae);
    let whC := @Rules.L false (-(rab ^ 43 * rae));
    let whD := stack whB (stack whC (stack wab (stack wac (stack wad (stack wfp (stack wal (stack wae (stack waf (stack wah (stack wag (stack wav (stack wax (stack way (stack waz (stack waA (stack waa (stack waq (stack 1 (@Pack.Slots.nil
       kQ10)))))))))))))))))));
    let whE := step (start whD);
    let whF := step (step whE);
    let whG := step (step whF);
    let whH := step (step whG);
    let whI := step (step whH);
    let whJ := step (step whI);
    let whK := plusW (step whI);
    let whL := step (step whJ);
    let whM := step (step whL);
    let whN := step (step whM);
    let whO := plusW (step whN);
    let whP := @Rules.L_neg false (rab ^ 43 * rae);
    let whQ := @Rules.compareEq false (rab ^ 43 * rae) (rab ^ 43 * (raa * rac)) wet;
    let whR := stack (raj) (stack wfM (stack (rac) (stack wdB (stack wdA (stack wae (stack (rad) (stack wbk (stack wah (stack wag (stack (rab) (stack war (stack waw (stack (raa * Rules.L false rah) (stack waz (stack (rab ^ 43) (stack (rah ^ m) (stack waq
       (stack wbR (stack 1 (@Pack.Slots.nil kQ11))))))))))))))))))));
    let whS := step (start whR);
    let whT := step (step whS);
    let whU := step (step whT);
    let whV := step (step whU);
    let whW := step (step whV);
    let whX := step (step whW);
    let whY := step (step whX);
    let whZ := step (step whY);
    let wia := plusW (step whS);
    let wib := step (step whZ);
    let wic := step (step wib);
    let wid := sP 1048576 (plusW wic);
    let wie := ((@Rules.log_rules false (rac)).2).1 wcF.1;
    let wif := Pack.zeroM (Pack.Env.mk kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11
       (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 1)))))))))))))))))))) whR);
    let wig := @Rules.compareLt false false false 0 1 (rad) (rah ^ m) wcH (endLT (plusW (step whU)) (sM 2 (minusW (step whZ))) 24 (sumW (sumW (sumW (sumW (mulW 24 (testLT (sM 65536 (minusW whS)) (aP wia wid) wie)) (mulW
       9807971461541688684986231993317053810506041712504938168294 (testLT wif (plusW wic) waO))) (sumW (mulW kQ12 (testRev wif (plusW (step wib)) wbY)) (sumW (mulW 1073741823 (testLT (sM 100 (minusW wib)) (sP 70 (plusW wic)) waP.2)) (mulW kQ13 (testLT (minusW
       whV) (plusW whT) wef))))) (sumW (sumW (mulW 24 (testEq (minusW (step whU)) (aP wia (plusW (start whR))) wcG)) (mulW 49 (testEq (minusW (step whS)) (plusW (step whZ)) waT))) (sumW (mulW 1638399 (testRev (minusW (step whY)) (plusW whS) wgc)) (sumW (mulW
       24 (testEq (minusW (start whR)) (plusW wic) wcw)) (mulW 1638399 (testRev (minusW whY) (plusW (step whY)) wby.2.1)))))) (sumW (sumW (sumW (mulW kQ13 (testLE (sM 1048576 (minusW whZ)) (plusW whV) wev)) (mulW 123794003928538027489912422399 (testLT (sM
       65536 (minusW whW)) (aP (plusW (step whW)) wid) wez))) (sumW (mulW 8112963841460668169578900514406399 (testLT (sM 65536 (minusW (step whV))) (aP (plusW whW) wid) wbg)) (sumW (mulW kQ12 (testLT (sM 65536 (minusW (step whT))) (aP (plusW whU) wid) weG))
       (mulW kQ14 (testLT (sM 65536 (minusW whT)) (aP (plusW (step whT)) wid) weH))))) (sumW (sumW (mulW kQ12 (testRev (aM (minusW whU) (minusW whX)) (plusW (step whX)) wbw)) (mulW 1638399 (testLT (sM 65536 (minusW (step whX))) (aP (plusW whY) wid) whj)))
       (sumW (mulW kQ12 (testLT (minusW (step wib)) (aP (plusW whX) (sP 1 (plusW wib))) whm)) (sumW (mulW 531691198313966349161522824112137830399 (testLT (sM kQ1 (minusW wic)) (plusW (step whV)) wci)) (mulW 483570327845851669882470399 (testLT (sM 256 (minusW
       (step whW))) (plusW whZ) wgr))))))) rfl);
    let wih := sP 8 (plusW whN);
    let wii := stack (-(rab ^ 43 * rae)) (stack 1 (@Pack.Slots.nil kQ15));
    let wij := Pack.Env.mk kQ15 (Pack.up kQ15 (Pack.up kQ15 1)) wii;
    let wik := step (start wii);
    let wil := start (stack whC (stack (-(rab ^ 43 * rae)) (stack 1 (@Pack.Slots.nil 6990774909668588788497175965597700))));
    let wim := step (step wil);
    let win := start (stack whB (stack wgG (stack way (stack 1 (@Pack.Slots.nil 106670759730050488105730834444)))));
    let wio := step (step win);
    let wip := minusW (step wio);
    let wiq := start (stack wag (stack way (stack 1 (@Pack.Slots.nil 207935240973716217869107376))));
    let wir := step (step wiq);
    let wis := start (stack wah (stack wag (stack 1 (@Pack.Slots.nil 4835703278458516699086852))));
    let wit := step (step wis);
    let wiu := stack wfM (stack wad (stack wae (stack 1 (@Pack.Slots.nil kQ16))));
    let wiv := step (start wiu);
    let wiw := step (step wiv);
    let wix := start (stack wdA (stack wae (stack 1 (@Pack.Slots.nil 106462824489076771887866183684))));
    let wiy := step (step wix);
    let wiz := start (stack wdB (stack wdA (stack 1 (@Pack.Slots.nil 1624493781876781802061828))));
    let wiA := step (step wiz);
    let wiB := start (stack (rab ^ 43) (stack wbk (stack 1 (@Pack.Slots.nil 24787807951004893188))));
    let wiC := step (step wiB);
    let wiD := start (stack way (stack (rab ^ 43) (stack 1 (@Pack.Slots.nil 23639500259332))));
    let wiE := step (step wiD);
    let wiF := start (stack wag (stack way (stack 1 (@Pack.Slots.nil 360710320))));
    let wiG := step (step wiF);
    let wiH := ((((@Rules.mul_rules false (rab ^ 43) (rae)).2).2).2).2;
    let wiI := stack (rab ^ 43 * rae) (stack (-(rab ^ 43 * rae)) (@Pack.Slots.nil 8));
    let wiJ := step (start wiI);
    let wiK := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wiI);
    let wiL := stack (raj) (stack wfM (stack wdr (stack (rac) (stack (rag * Rules.L false (rai * (2 * R))) (stack (rag * Rules.L false rag) (stack wfp (stack wal (stack waf (stack (rad) (stack (raa * rac) (stack wds (stack wdt (stack (rak * rad) (stack (rae)
       (stack (rab ^ 43) (stack wdu (stack waa (stack (rae * 4⁻¹) (stack wdv (stack (rab ^ 43 * rae) (stack wdw (stack wdx (stack wdy (stack (-(rab ^ 43 * rae)) (stack wdz (stack wdB (stack wdA (stack wae (stack wbk (stack wah (stack wag (stack (rab) (stack
       wav (stack (rab ^ 43 * (raa * rac)) (stack war (stack waw (stack (raa * Rules.L false rah) (stack waz (stack wdC (stack wdD (stack (rah ^ m) (stack waq (stack wbR (stack 1 (@Pack.Slots.nil kQ17)))))))))))))))))))))))))))))))))))))))))))));
    let wiM := step (start wiL);
    let wiN := step (step wiM);
    let wiO := step (step wiN);
    let wiP := step (step wiO);
    let wiQ := step (step wiP);
    let wiR := step (step wiQ);
    let wiS := step (step wiR);
    let wiT := step (step wiS);
    let wiU := step (step wiT);
    let wiV := step (step wiU);
    let wiW := step (step wiV);
    let wiX := step (step wiW);
    let wiY := minusW (step wiX);
    let wiZ := step (step wiX);
    let wja := step (step wiZ);
    let wjb := step (step wja);
    let wjc := step (step wjb);
    let wjd := step (step wjc);
    let wje := plusW (step wjc);
    let wjf := Pack.zeroM (Pack.Env.mk kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17
       (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17
       (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 (Pack.up kQ17 1))))))))))))))))))))))))))))))))))))))))))))) wiL);
    let wjg := step (step wjd);
    let wjh := step (step wjg);
    let wji := step (step wjh);
    let wjj := step (step wji);
    let wjk := step (step wjj);
    let wjl := plusW (step wjk);
    let wjm := minusW (step wiU);
    let wjn := plusW (step wiQ);
    let wjo := plusW (step wjj);
    let wjp := sP 1048576 wjl;
    let wjq := @RealTerm.scale 256 (raa);
    let wjr := @Monomial.Proof.single (rac);
    let wjs := @Monomial.Proof.single (raa);
    let wjt := @Monomial.Proof.right (rac * 1);
    let wju := @Monomial.Proof.left (rac * 1);
    let wjv := @Monomial.Proof.merge (raa) (rac) (raa * 1) (rac * 1) (raa * (rac * 1)) wjs wjr (@Monomial.Proof.takeL (raa) 1 (rac * 1) (rac * 1) wju);
    let wjw := @Monomial.Proof.single (rab ^ 43);
    let wjx := @Rules.L false (raa * rab ^ 43);
    let wjy := @Rules.mul_rules false (raa) (rab ^ 43);
    let wjz := wjy.1 wbq wbJ;
    let wjA := stack wah (stack wjx (stack wag (stack way (stack waq (stack wae (stack 1 (@Pack.Slots.nil kQ18)))))));
    let wjB := step (start wjA);
    let wjC := step (step wjB);
    let wjD := step (step wjC);
    let wjE := plusW (step wjD);
    let wjF := @RealTerm.scale 256 (rak * rad);
    let wjG := @Rules.L false (rae * 4⁻¹);
    let wjH := stack (rae) (stack (rae * 4⁻¹) wdi);
    let wjI := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) wjH;
    let wjJ := step (start wjH);
    let wjK := @chainSW waY (raa * rac) (rae) wbM (@RealTerm.eqGe (rae) (raa * rac) wen);
    let wjL := stack wjG (stack wad (stack wdB (stack wdA (stack wfp (stack wal (stack wae (stack waf (stack wbk (stack wah (stack wag (stack (rab) (stack wav (stack (@Rules.Scale.K false 4 1) (stack wax (stack wgG (stack (@Rules.Scale.K false 1 4) (stack waz
       (stack wdD (stack (rab ^ 43) (stack waq (stack 1 (@Pack.Slots.nil kQ19))))))))))))))))))))));
    let wjM := step (start wjL);
    let wjN := step (step wjM);
    let wjO := step (step wjN);
    let wjP := step (step wjO);
    let wjQ := step (step wjP);
    let wjR := step (step wjQ);
    let wjS := step (step wjR);
    let wjT := step (step wjS);
    let wjU := step (step wjT);
    let wjV := step (step wjU);
    let wjW := plusW (step wjV);
    let wjX := step (step wjV);
    let wjY := sP 1048576 (plusW wjX);
    let wjZ := stack wab (stack wac (stack wad (stack wfp (stack wal (stack waf (stack wax (stack way (stack (rab ^ 43) (stack waA (stack waa (stack whB (stack whC (stack wdB (stack wdA (stack wae (stack (raa) (stack wbk (stack wah (stack wag (stack (rab)
       (stack wav (stack (raa * Rules.L false rah) (stack waz (stack waq (stack 1 (@Pack.Slots.nil kQ20))))))))))))))))))))))))));
    let wka := step (start wjZ);
    let wkb := step (step wka);
    let wkc := step (step wkb);
    let wkd := step (step wkc);
    let wke := step (step wkd);
    let wkf := plusW (step wke);
    let wkg := step (step wke);
    let wkh := step (step wkg);
    let wki := step (step wkh);
    let wkj := step (step wki);
    let wkk := step (step wkj);
    let wkl := step (step wkk);
    let wkm := plusW (step wkk);
    let wkn := step (step wkl);
    let wko := step (step wkn);
    let wkp := sP 1048576 (plusW wko);
    let wkq := @Monomial.Proof.right (raa * 1);
    let wkr := @Monomial.Proof.merge (raa) waq (raa * 1) (Rules.L false 2 * 1) (Rules.L false 2 * (raa * 1)) wjs (@Monomial.Proof.single waq) (@Monomial.Proof.takeR waq (raa * 1) 1 (raa * 1) wkq);
    let wks := plusW (step wkn);
    Classical.byContradiction (fun hB7165 =>
    let wkt := @Asym.realNLt (tiny * (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) (Real.exp (rae / 4) / 2) hB7165;
    let wku := @liftLe false (Real.exp (rae / 4) * 2⁻¹) (tiny * (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) wkt weF;
    let wkv := @chainSW waY (Real.exp (rae / 4) * 2⁻¹) (tiny * (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) weF wkt;
    let wkw := weI.2.2.2.2.2.1 wkv;
    let wkx := @RealTerm.notLe (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) waY (@revLe (@RealTerm.le (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) waY) (tiny * (rag * (rag ^ ((j + 1)
       * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) waY (weI.1 (@RealTerm.weaken waY tiny ht)) wkv);
    let wky := weK.2.2.2.2.2.1 wkx;
    let wkz := (((((((((((@Rules.mul_rules false (rag ^ ((j + 1) * (2 ^ m + 1))) ((rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))) waY
       (@revLe (@RealTerm.le (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))) waY) (rag * (rag ^ ((j + 1) * (2 ^ m + 1)) * (rai * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) waY (weK.1 ((@Rules.nat_rules ((j + 1) * (2 ^ m + 1))).1)) wkx));
    @splitGuard (rak * rad) (@RealTerm.scale 8 (rah ^ m)) (fun hB4280 =>
    let wkA := @Rules.compareLe false false false 0 3 (rak * rad) (rah ^ m) wcI hB4280;
    let wkB := @RealTerm.notLe (rab ^ 43 * (raa * rac)) wgs (@revLe (@RealTerm.le (rab ^ 43 * (raa * rac)) wgs) waA (@RealTerm.add wdE (@RealTerm.scale 2 waq)) (@Rules.compareLe false false false 0 2 (rab ^ 43 * (raa * rac)) (rag * Rules.L false (rai * (2 *
       R))) wbN) (endLT (aP (plusW (step wgC)) (sP 2 (plusW wgC))) (minusW (step wgA)) 5242879 (sumW (sumW (sumW (sumW (mulW 4 (testLT (minusW wgy) wgD wbI)) (mulW 478904856520590267821865507786920766090513090134671359 (testLT (Pack.zeroM (Pack.Env.mk kQ7
       (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7
       (Pack.up kQ7 1)))))))))))))))))))) wgt)) (plusW wgE) waO))) (sumW (mulW 262143 (testLT (sM 100 (minusW wgC)) (sP 70 (plusW wgE)) waP.2)) (mulW kQ21 (testLT (minusW wgw) (plusW wgu) wef)))) (sumW (sumW (mulW 5242879 (testEq (minusW wgB) (plusW (step
       wgv)) waR)) (mulW 5242879 (testRev (sM 43 (minusW wgx)) (plusW wgz) waS.2.2.1))) (sumW (mulW 5242879 (testRev (minusW (step wgy)) (plusW (start wgt)) waU)) (sumW (mulW 4 (testLE (sM 1048576 (minusW (step wgB))) (plusW wgy) wgd)) (mulW kQ21 (testLE (sM
       1048576 (minusW wgA)) (plusW wgw) wev)))))) (sumW (sumW (sumW (mulW 6044629098073145873530874 (testLT (sM 65536 (minusW wgx)) (aP wgD wgF) wez)) (mulW 396140812571321687967944867839 (testLT (sM 65536 (minusW (step wgw))) (aP (plusW wgx) wgF) wbg)))
       (sumW (mulW 5242879 (testLT (sM 65536 (minusW (step wgu))) (aP (plusW wgv) wgF) weG)) (sumW (mulW 343597383679 (testLT (sM 65536 (minusW wgu)) (aP (plusW (step wgu)) wgF) weH)) (mulW 5242879 (testRev (aM (minusW wgv) (minusW (step wgz))) (plusW (step
       wgy)) wbG))))) (sumW (sumW (mulW 5242879 (testRev (aM (minusW wgz) (minusW (start wgt))) (plusW (step wgA)) wbO)) (mulW 5242879 (testEq (minusW (step wgC)) (aP (plusW wgB) (plusW (step wgB))) wfn))) (sumW (mulW 25961484292674138142667234858762239
       (testLT (sM kQ1 (minusW wgE)) (plusW (step wgw)) wci)) (sumW (mulW 23611832414348226068479 (testLT (sM 256 (minusW (step wgx))) (plusW wgA) wgr)) (mulW 5242879 (testLE (minusW (step wgv)) (aP (plusW (step wgz)) (sP 3 (plusW wgC))) wkA))))))) rfl));
    let wkC := @Rules.compareLt false false false 0 2 (rab ^ 43 * (raa * rac)) (rag * Rules.L false rag) wbN (endLT wdW (sM 4 (minusW wdI)) 24 (sumW (sumW (sumW (sumW (sumW (mulW 392318259830596896661837771165219240341403059795458395340729 (testLT wdX wec
       waO)) (mulW 65535999 (testRev wdX (plusW web) wbY))) (sumW (mulW 214748692480 (testLT (sM 100 (minusW (step wdZ))) (sP 70 wec) waP.2)) (sumW (mulW kQ22 (testLT (minusW (step wdT)) (plusW wdS) wef)) (mulW 99 (testEq (minusW (step wdR)) (plusW wdR)
       weg))))) (sumW (sumW (mulW 99 (testEq (minusW wdR) (minusW wdP) weh)) (mulW 99 (testRev (minusW wdO) (plusW (step wdO)) wei.2))) (sumW (mulW 24 (testRev (minusW (step wdL)) (sP 4 (plusW wdO)) wek)) (sumW (mulW kQ23 (testEq wel (plusW (step wdI)) waR))
       (mulW kQ23 (testRev (sM 43 wem) (plusW wdL) waS.2.2.1)))))) (sumW (sumW (sumW (mulW 24 (testRev (minusW wdJ) (plusW (step wdL)) wen)) (mulW 99 (testEq (minusW wdK) (plusW wdI) weo))) (sumW (mulW 99 (testEq (minusW (step wdJ)) wep weq)) (sumW (mulW 99
       (testEq (minusW wdZ) wer wes)) (mulW 99 (testRev (minusW (step wdV)) (plusW wdP) wet))))) (sumW (sumW (mulW kQ23 (testRev (minusW (step wdK)) (plusW wdH) waU)) (mulW 99 (testRev (nM (plusW wdZ)) (plusW wdY) weu))) (sumW (mulW kQ22 (testLE (sM 1048576
       (minusW wdM)) (plusW (step wdT)) wev)) (sumW (mulW 99 (testLE (minusW wdQ) (plusW (step wdR)) wew)) (mulW 4951752601355148508164154982399 (testLT (sM 65536 wem) (aP (plusW wdV) wex) wez))))))) (sumW (sumW (sumW (sumW (mulW 99 (testRev (aM (minusW (step
       wdO)) (minusW wdY)) (plusW (step wdG)) weB)) (mulW 99 (testLE (minusW (step wdG)) (plusW (step wdQ)) wku))) (sumW (mulW 324518058482411012631230744238489599 (testLT (sM 65536 (minusW wdU)) (aP (plusW (step wdU)) wex) wbg)) (sumW (mulW kQ23 (testLT (sM
       65536 (minusW (step wdS))) (aP (plusW wdT) wex) weG)) (mulW 281474547213926399 (testLT (sM 65536 (minusW wdS)) (aP (plusW (step wdS)) wex) weH))))) (sumW (sumW (mulW kQ23 (testRev (aM (minusW wdT) (minusW (step wdY))) (plusW (step wdK)) wbG)) (mulW 99
       (testEq (minusW (step wdQ)) (aP (plusW wdQ) (plusW (step wdP))) wkw))) (sumW (mulW kQ23 (testRev (aM (minusW wdL) (minusW wdH)) (plusW (step wdM)) wbO)) (sumW (mulW 99 (testEq (minusW (step wdP)) (aP weJ (plusW wdN)) wky)) (mulW 99 (testEq (minusW wdN)
       (aP (plusW wdK) (plusW (step wdJ))) wkz)))))) (sumW (sumW (sumW (mulW 65535999 (testRev (aM wel (minusW wea)) (plusW (step wea)) wfn)) (mulW 999 (testLT (sM 65536 (minusW (step wea))) (aP wep wex) wfo))) (sumW (mulW 65535899 (testLT (sM 65536 (minusW
       (start wdF))) (aP weJ wex) wfw)) (sumW (mulW 21267615480703288123800338054413654425599 (testLT (sM kQ1 (minusW (step web))) (plusW wdU) wci)) (mulW 65535999 (testLT (minusW web) (aP (plusW wea) (sP 1 wer)) wfJ))))) (sumW (sumW (mulW kQ23 (testEq (minusW
       wdG) (aP weJ (plusW (start wdF))) wdq)) (sumW (mulW 24 (testLT (sM 32 wfK) (plusW wdJ) wgk)) (mulW 19342783599043548860016230399 (testLT (sM 256 (minusW wdV)) (plusW wdM) wgr)))) (sumW (mulW kQ23 (testLE (minusW (step wdI)) (aP (plusW (step wdY)) (sP 3
       wer)) wkA)) (sumW (mulW 74 (testLT (sM 4 wfK) wdW wkB)) (mulW kQ23 (testLE (minusW (step wdM)) (aP (plusW wdG) (sP 2 wer)) (@Rules.compareLe false false false 0 2 (rab ^ 43 * (raa * rac)) (rag * Rules.L false rag) wbN (endLE (plusW wgV) (sM 4 (minusW
       wgJ)) 1638399 (sumW (sumW (sumW (sumW (sumW (mulW 3276774 (testLE wgW (plusW wgV) (wbH.2.2.2.2.1 (waS.1 wey) (@chainWW waY (rae) (raa * rac) wgX (@RealTerm.eqLe (rae) (raa * rac) wen))))) (mulW
       642785025675057651347942686146019755579134455712437925798215679 (testLT wgW whd waO))) (sumW (mulW 7036874424319999 (testRev wgW (plusW whc) wbY)) (mulW 70368744308735 (testLT (sM 100 (minusW (step wha))) (sP 70 whd) waP.2)))) (sumW (sumW (mulW kQ24
       (testLT (minusW wgT) (plusW (step wgR)) wef)) (mulW 6553599 (testEq (minusW wgR) (plusW (step wgQ)) weg))) (sumW (mulW 6553599 (testEq (minusW (step wgQ)) (minusW (step wgO)) weh)) (sumW (mulW 6553599 (testRev (minusW (step wgN)) (plusW wgO) wei.2))
       (mulW 1638399 (testRev (minusW (step wgL)) (sP 4 (plusW (step wgN))) wek)))))) (sumW (sumW (sumW (mulW kQ12 (testRev (minusW wgI) (plusW wgL) whe)) (mulW 6553599 (testEq (minusW wgK) (plusW wgJ) weo))) (sumW (mulW 6553599 (testEq (minusW (step wgJ)) whf
       weq)) (sumW (mulW kQ12 (testRev (minusW (step wgY)) (plusW (step wgZ)) wby.2.1)) (mulW 6553599 (testEq (minusW wha) whg wes))))) (sumW (sumW (mulW 6553599 (testRev (minusW wgV) (plusW (step wgO)) wet)) (mulW kQ12 (testRev (minusW (step wgK)) (plusW wgI)
       waU))) (sumW (mulW 6553599 (testRev (nM (plusW wha)) (plusW wgZ) weu)) (sumW (mulW kQ24 (testLE (sM 1048576 (minusW wgM)) (plusW wgT) wev)) (mulW 6553599 (testLE (minusW (step wgP)) (plusW wgR) wew))))))) (sumW (sumW (sumW (sumW (mulW
       8113087635464596707606390426828799 (testLT (sM 65536 (minusW wgU)) (aP (plusW (step wgU)) whh) wez)) (mulW 1638399 (testLT (sM 65536 (minusW wgL)) (aP (plusW (step wgL)) whh) (((@Rules.log_rules false (rae)).2).1 wgX)))) (sumW (mulW 6553599 (testRev (aM
       (minusW wgO) (minusW wgZ)) (plusW (start wgH)) weB)) (sumW (mulW 6553599 (testLE (minusW (start wgH)) (plusW wgQ) wku)) (mulW 531699311277807809829692403012652236799 (testLT (sM 65536 (minusW (step wgT))) (aP (plusW wgU) whh) wbg))))) (sumW (sumW (mulW
       7036981791948799 (testLT (sM 65536 (minusW wgS)) (aP (plusW (step wgS)) whh) weG)) (mulW 461175638717156556799 (testLT (sM 65536 (minusW (step wgR))) (aP (plusW wgS) whh) weH))) (sumW (mulW kQ14 (testRev (aM whi (minusW (step wgV))) (plusW wgY) wbw))
       (sumW (mulW kQ12 (testLT (sM 65536 (minusW wgY)) (aP (plusW (step wgY)) whh) whj)) (mulW kQ12 (testRev (aM whi (minusW (step wgZ))) (plusW (step wgK)) wbG)))))) (sumW (sumW (sumW (mulW 6553599 (testEq (minusW wgQ) (aP (plusW (step wgP)) (plusW wgP))
       wkw)) (mulW 6553599 (testEq (minusW wgP) (aP (plusW wgN) (plusW (step wgM))) wky))) (sumW (mulW 6553599 (testEq (minusW (step wgM)) (aP (plusW wgK) (plusW (step wgJ))) wkz)) (sumW (mulW 6553599 (testRev (aM (minusW wgN) (minusW whb)) (plusW (step whb))
       wfn)) (mulW 99 (testLT (sM 65536 (minusW (step whb))) (aP whf whh) wfo))))) (sumW (sumW (mulW kQ14 (testLT (minusW whc) (aP (plusW (step wgV)) (sP 1 whg)) whm)) (mulW 34845446063902412624998721323837176990924799 (testLT (sM kQ1 (minusW (step whc)))
       (plusW (step wgT)) wci))) (sumW (mulW 6553599 (testLT (minusW whc) (aP (plusW whb) (sP 1 whg)) wfJ)) (sumW (mulW 31691748576033580889087462604799 (testLT (sM 256 (minusW (step wgU))) (plusW wgM) wgr)) (mulW 1638424 (testLT (sM 4 (minusW (step wgI)))
       (plusW wgV) wkB)))))))) rfl)))))))))) rfl);
    endW (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW waF) waG waI)) (mulW 1362724365022201115061251494379519 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))))) waB)) waN waO))) (sumW (mulW 1572863 (testLT (sM 100 (minusW waM)) (sP 70 waN) waP.2)) (mulW 26214399 (testEq (minusW
       (step waL)) (plusW (step waD)) waR)))) (sumW (sumW (mulW 26214399 (testRev (sM 43 (minusW (step waE))) (plusW waK) waS.2.2.1)) (mulW 26214399 (testRev (minusW (step waJ)) (plusW (step waC)) waU))) (sumW (mulW 24 (testLE (sM 1048576 (minusW (step waF)))
       (plusW waF) ((@Asym.costSpecs wav 1048576 war (@Asym.envelopeRight wav wap was waX)).1))) (mulW kQ25 (testLT (sM 65536 (minusW waE)) (aP waG (sP 1048576 waN)) wbg))))) (sumW (sumW (sumW (mulW 26214399 (testEq (minusW waJ) (aP (plusW waD) (plusW (step
       waF))) wbw)) (mulW 26214399 (testRev (aM (minusW waD) (minusW (step waK))) (plusW (step waJ)) wbG))) (sumW (mulW 26214399 (testRev (aM (minusW waK) (minusW (step waC))) (plusW waL) wbO)) (mulW kQ26 (testLT (sM kQ1 (minusW (step waM))) (plusW waE)
       wci)))) (sumW (sumW (mulW 26214399 (testEq (minusW waC) (aP (plusW (step waL)) (plusW (start waB))) wdq)) (mulW 26214399 (testLE (minusW (step waD)) (aP (plusW (step waK)) (sP 3 (plusW waM))) wkA))) (sumW (mulW 26214399 (testLT (minusW waL) (aP (plusW
       waC) (sP 2 (plusW waM))) wkC)) (mulW 26214399 (testLE (minusW (start waB)) (aP (plusW waJ) (sP 1 (plusW waM))) (@Rules.compareLe false false false 0 1 waa (raa * Rules.L false rah) wdp (endLE (plusW whw) (sM 2 (minusW (step wht))) 49 (sumW (sumW (sumW
       (sumW (mulW 299315535325368917388666189954833335882625446354943789 (testLT (Pack.zeroM (Pack.Env.mk kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9
       (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 1)))))))))))))))))))) whn)) (plusW whx) waO)) (mulW 163842 (testLT (sM 100 (minusW (step whw))) (sP 70 (plusW whx)) waP.2))) (sumW (mulW
       kQ27 (testLT (minusW whr) (plusW whp) wef)) (sumW (mulW 3276899 (testEq (minusW whw) (plusW (step whq)) waR)) (mulW 3276799 (testRev (sM 43 (minusW whs)) (plusW whu) waS.2.2.1))))) (sumW (sumW (mulW 99 (testEq why (plusW (step wht)) wby.2.1)) (mulW
       3276799 (testRev (minusW wht) (plusW (step who)) waU))) (sumW (mulW kQ27 (testLE (sM 1048576 (minusW whv)) (plusW whr) wev)) (sumW (mulW 3777893186295716170956799 (testLT (sM 65536 (minusW whs)) (aP (plusW (step whs)) whz) wez)) (mulW
       247588007857076054979965747199 (testLT (sM 65536 (minusW (step whr))) (aP (plusW whs) whz) wbg)))))) (sumW (sumW (sumW (mulW 3276799 (testLT (sM 65536 (minusW (step whp))) (aP (plusW whq) whz) weG)) (mulW 214748364799 (testLT (sM 65536 (minusW whp)) (aP
       (plusW (step whp)) whz) weH))) (sumW (mulW 3276799 (testRev (aM (minusW whq) why) (plusW wht) wbG)) (sumW (mulW 3276799 (testRev (aM (minusW whu) (minusW (step who))) (plusW (step whv)) wbO)) (mulW 49 (testLT (sM 65536 (minusW (start whn))) (aP (plusW
       whw) whz) wfw))))) (sumW (sumW (mulW 16225927682921336339167035208499199 (testLT (sM kQ1 (minusW whx)) (plusW (step whr)) wci)) (mulW 3276799 (testEq (minusW who) (aP (plusW whw) (plusW (start whn))) wdq))) (sumW (mulW 14757395258967641292799 (testLT
       (sM 256 (minusW (step whs))) (plusW whv) wgr)) (sumW (mulW 3276899 (testLE (minusW (step whq)) (aP (plusW (step whu)) (sP 3 whA)) wkA)) (mulW 3276799 (testLT (minusW (step whv)) (aP (plusW who) (sP 2 whA)) wkC))))))) rfl)))))))) rfl) (fun hB7163 =>
    let wkD := @Rules.compareLe false true false 0 8 (-(rab ^ 43 * rae)) (rag * Rules.L false rag) (endLT (Pack.zeroP wij) (nM (plusW (start wii))) 0 (sumW (testLT (minusW (start wii)) (sM kQ28 (minusW wik)) (endLT (plusW (step wil)) (nM (sP kQ28 (plusW wim)))
       0 (sumW (mulW 65535 (testLT (sM kQ29 (minusW wim)) (plusW wil) (@chainSW (@RealTerm.scale kQ29 1) whB whC (endLT (sP kQ29 (plusW (step wio))) (minusW win) 0 (sumW (testLT (sM kQ30 wip) (plusW wio) (endLT (sP kQ30 (plusW wir)) (minusW (step wiq)) 0 (sumW
       (mulW 42 (testLT (sM kQ31 (minusW wir)) (plusW wiq) (endLT (sP kQ31 (plusW wit)) (minusW (step wis)) 0 (sumW (mulW 65535 (testLT (sM kQ1 (minusW wit)) (plusW wis) wci)) (testLT (sM 65536 (minusW wis)) (aP (plusW (step wis)) (sP 1048576 (plusW wit)))
       wbg)) rfl))) (testRev (sM 43 (minusW wiq)) (plusW (step wiq)) waS.2.2.1)) rfl)) (sumW (testLT (sM kQ32 wip) (plusW (step win)) (@chainSW (@RealTerm.scale kQ32 1) wad wgG (endLT (sP kQ32 (plusW wiw)) (minusW wiv) 0 (sumW (testLT (sM kQ32 (minusW wiw))
       (plusW (step wiv)) (endLT (sP kQ32 (plusW wiy)) (minusW (step wix)) 0 (sumW (mulW 65535 (testLT (sM kQ33 (minusW wiy)) (plusW wix) (endLT (sP kQ33 (plusW wiA)) (minusW (step wiz)) 0 (sumW (mulW 65535 (testLT (sM kQ34 (minusW wiA)) (plusW wiz) (@chainSW
       (@RealTerm.scale kQ34 1) wbk wdB (endLT (sP kQ34 (plusW wiC)) (minusW (step wiB)) 0 (sumW (mulW 1048575 (testLT (sM kQ35 (minusW wiC)) (plusW wiB) (endLT (sP kQ35 (plusW wiE)) (minusW (step wiD)) 0 (sumW (mulW 65535 (testLT (sM 90177536 (minusW wiE))
       (plusW wiD) (endLT (sP 90177536 (plusW wiG)) (minusW (step wiF)) 0 (sumW (mulW 42 (testLT (sM 2097152 (minusW wiG)) (plusW wiF) (@chainWS wcc wav wag wcg waI))) (testRev (sM 43 (minusW wiF)) (plusW (step wiF)) waS.2.2.1)) rfl))) (testLT (sM 65536
       (minusW wiD)) (aP (plusW (step wiD)) (sP 1048576 (plusW wiE))) wgg)) rfl))) (testLE (sM 1048576 (minusW wiB)) (plusW (step wiB)) wev)) rfl) (@RealTerm.weaken wbk wdB wef)))) (testLT (sM 65536 (minusW wiz)) (aP (plusW (step wiz)) (sP 1048576 (plusW
       wiA))) weH)) rfl))) (testLT (sM 65536 (minusW wix)) (aP (plusW (step wix)) (sP 1048576 (plusW wiy))) weG)) rfl)) (sumW (testLT (Pack.zeroM (Pack.Env.mk kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 1)))) wiu)) (plusW (start wiu))
       (@chainSW waY waz wfM (@chainSW waY (raa * Rules.L false rah) waz wbv (@RealTerm.eqGe waz (raa * Rules.L false rah) wby.2.1)) (@RealTerm.eqGe wfM waz wgc))) (testRev (aM (minusW (step wiv)) (minusW (start wiu))) (plusW wiv) (wbK.2.2.2.2.2.2.2.2.2.2.1
       wbM)))) rfl) (@RealTerm.eqGe wgG wad whe))) (testRev (aM (minusW wio) (minusW (step win))) (plusW win) (wiH.2.2.2.2.2.2.1 (@chainSW waY (rab ^ 43 * (raa * rac)) (rab ^ 43 * rae) wbN (@RealTerm.eqGe (rab ^ 43 * rae) (rab ^ 43 * (raa * rac)) wet))))))
       rfl) (@RealTerm.eqGe whC whB whP)))) (testLT (sM 65536 (minusW wil)) (aP (minusW (step wil)) (sP 1048576 (plusW wim))) (((@Rules.log_rules false (-(rab ^ 43 * rae))).2).2 (endLE (plusW wiJ) wiK 0 (sumW (testLE wiK (plusW (start wiI)) (wiH.1 (waS.1 wey)
       wgX)) (testEq (minusW wiJ) (minusW (start wiI)) weh)) rfl)))) rfl)) (mulW 1747693727417147197124293990285311 (testLT (Pack.zeroM wij) (plusW wik) waO))) rfl) (endLE wiY (sM 256 (minusW wiO)) 102399 (sumW (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW
       wjd) wje wbI)) (mulW 21502137151270736032012330654810629958500116009720482984450690517565039 (testLT wjf wjl waO))) (sumW (mulW kQ36 (testRev wjf (plusW wjk) wbY)) (sumW (mulW 2353977482013850206207 (testLT (sM 100 (minusW (step wjj))) (sP 70 wjl)
       waP.2)) (mulW kQ37 (testLT (minusW wjb) (plusW (step wiZ)) wef))))) (sumW (sumW (mulW 26214399 (testEq (minusW wiZ) (plusW (step wiX)) weg)) (sumW (mulW 26111999 (testEq wiY (minusW (step wiV)) weh)) (mulW 26214399 (testRev wjm (plusW wiV) wei.2))))
       (sumW (mulW kQ38 (testEq (sM 4 wjm) (plusW (step wiS)) wek)) (sumW (mulW 26214399 (testEq (minusW wiU) (plusW (step wiP)) waR)) (mulW kQ38 (testEq (minusW (step wiS)) wjn wen)))))) (sumW (sumW (sumW (mulW 26214399 (testEq (minusW (step wiR)) (plusW wiO)
       weo)) (mulW 26214399 (testEq (minusW wiR) (plusW (step wiN)) weq))) (sumW (mulW 399 (testEq (minusW wiQ) (aP (plusW wiN) (plusW (start wiL))) wcG)) (sumW (mulW 54807809228799 (testEq (minusW wiN) (plusW wjj) waT)) (mulW kQ39 (testRev (minusW (step wjh))
       (plusW wiM) wgc))))) (sumW (sumW (mulW 399 (testEq (minusW (start wiL)) wjl wcw)) (sumW (mulW kQ39 (testRev (minusW wjh) (plusW (step wjh)) wby.2.1)) (mulW 26214399 (testEq (minusW (step wji)) wjo wes)))) (sumW (mulW 26111999 (testRev (minusW (step
       wjd)) (plusW (step wiV)) wet)) (sumW (mulW 26214399 (testRev (nM (plusW (step wji))) (plusW wji) weu)) (mulW 24 (testLE (sM 1048576 (minusW wiP)) (plusW wjd) wga))))))) (sumW (sumW (sumW (sumW (mulW kQ37 (testLE (sM 1048576 (minusW wiT)) (plusW wjb)
       wev)) (mulW 26214399 (testLE (minusW (step wiW)) (plusW wiZ) wew))) (sumW (mulW 271395126037404494287278198092900755046374 (testLT (sM 65536 (minusW wjc)) (aP wje wjp) wez)) (sumW (mulW 399 (testLT (sM 65536 (minusW (step wiO))) (aP (plusW wiQ) wjp)
       (((@Rules.log_rules false (rad)).2).1 wfu.1))) (mulW 54807809228399 (testLT (sM 65536 (minusW wiM)) (aP (plusW wiN) wjp) wie))))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW wiV) (minusW wji)) (plusW (step wiM)) weB)) (sumW (mulW 26214399 (testLE
       (minusW (step wiM)) (plusW wiX) wku)) (mulW 17786150979987340937611063990216343882719231999 (testLT (sM 65536 (minusW (step wjb))) (aP (plusW wjc) wjp) wbg)))) (sumW (mulW kQ36 (testLT (sM 65536 (minusW wja)) (aP (plusW (step wja)) wjp) weG)) (sumW
       (mulW 15427026826125966993417830399 (testLT (sM 65536 (minusW (step wiZ))) (aP (plusW wja) wjp) weH)) (mulW kQ36 (testRev (aM (minusW (step wja)) (minusW wjg)) (plusW (step wjg)) wbw)))))) (sumW (sumW (sumW (mulW kQ39 (testLT (sM 65536 (minusW (step
       wjg))) (aP (plusW wjh) wjp) whj)) (sumW (mulW 26214399 (testEq (minusW wiX) (aP (plusW (step wiW)) (plusW wiW)) wkw)) (mulW 26214399 (testEq (minusW (step wiP)) (aP (plusW wiP) (plusW (step wiO))) wfv)))) (sumW (mulW 26214399 (testEq (minusW wiW) (aP
       (plusW wiU) (plusW (step wiT))) wky)) (sumW (mulW 26214399 (testEq (minusW (step wiT)) (aP (plusW (step wiR)) (plusW wiR)) wkz)) (mulW kQ36 (testLT (minusW wjk) (aP (plusW wjg) (sP 1 wjo)) whm))))) (sumW (sumW (mulW
       1165633190624450375687278689662818312697887588351999 (testLT (sM kQ1 (minusW (step wjk))) (plusW (step wjb)) wci)) (sumW (mulW 819199 (testLT (sM 32 (minusW (step wiN))) wjn wgk)) (mulW 1060137211083611305809680461300393574399 (testLT (sM 256 (minusW
       (step wjc))) (plusW wiT) wgr)))) (sumW (mulW 6850976153599 (testLT (sM 8 (minusW wjj)) (plusW wiS) hB7163)) (sumW (mulW 26111999 (testLT (sM 256 (minusW (step wiQ))) (plusW (step wjd)) (@Project.posLt (rac) wjq (raa * rab ^ 43) (@RealTerm.scale 256 (raa
       * rac)) (rab ^ 43 * (raa * rac)) (@Monomial.Proof.scale (rac) 256 (raa) (raa * rac) (@Monomial.Proof.join (rac * raa) (raa * rac) (raa * (rac * 1)) (@Monomial.Proof.merge (rac) (raa) (rac * 1) (raa * 1) (raa * (rac * 1)) wjr wjs (@Monomial.Proof.takeR
       (raa) (rac * 1) 1 (rac * 1) wjt)) wjv)) (@Monomial.Proof.join (rac * (raa * rab ^ 43)) (rab ^ 43 * (raa * rac)) (raa * (rab ^ 43 * (rac * 1))) (@Monomial.Proof.merge (rac) (raa * rab ^ 43) (rac * 1) (raa * (rab ^ 43 * 1)) (raa * (rab ^ 43 * (rac * 1)))
       wjr (@Monomial.Proof.merge (raa) (rab ^ 43) (raa * 1) (rab ^ 43 * 1) (raa * (rab ^ 43 * 1)) wjs wjw (@Monomial.Proof.takeL (raa) 1 (rab ^ 43 * 1) (rab ^ 43 * 1) (@Monomial.Proof.left (rab ^ 43 * 1)))) (@Monomial.Proof.takeR (raa) (rac * 1) (rab ^ 43 *
       1) (rab ^ 43 * (rac * 1)) (@Monomial.Proof.takeR (rab ^ 43) (rac * 1) 1 (rac * 1) wjt))) (@Monomial.Proof.merge (rab ^ 43) (raa * rac) (rab ^ 43 * 1) (raa * (rac * 1)) (raa * (rab ^ 43 * (rac * 1))) wjw wjv (@Monomial.Proof.takeR (raa) (rab ^ 43 * 1)
       (rac * 1) (rab ^ 43 * (rac * 1)) (@Monomial.Proof.takeL (rab ^ 43) 1 (rac * 1) (rac * 1) wju)))) wbL (@RealTerm.notLe (raa * rab ^ 43) wjq (@revLe (@RealTerm.le (raa * rab ^ 43) wjq) wjx (@RealTerm.add wae wgm) (@Rules.compareLe false false false 0 8
       (raa * rab ^ 43) (raa) wjz) (endLT (aP (plusW wjD) (sP 8 (plusW (step wjC)))) (minusW wjB) 24 (sumW (sumW (mulW 1 (testLT (sM 100 (minusW (step wjC))) (sP 70 wjE) waP.2)) (sumW (mulW 1299595256085726361681919859 (testLT (Pack.zeroM (Pack.Env.mk kQ18
       (Pack.up kQ18 (Pack.up kQ18 (Pack.up kQ18 (Pack.up kQ18 (Pack.up kQ18 (Pack.up kQ18 (Pack.up kQ18 1))))))) wjA)) wjE waO)) (mulW 24 (testRev (sM 43 (minusW (step wjB))) (plusW wjC) waS.2.2.1)))) (sumW (mulW 1074 (testLT (sM 65536 (minusW (start wjA)))
       (aP (plusW (step wjB)) (sP 1048576 wjE)) wbg)) (sumW (mulW 24 (testRev (aM (minusW wjD) (minusW wjC)) (plusW wjB) (wjy.2.2.2.2.2.2.2.2.2.2.1 wjz))) (mulW 70451199 (testLT (sM kQ1 (minusW (step wjD))) (plusW (start wjA)) wci))))) rfl)))))) (mulW
       26761625599 (testLT (sM 256 (minusW wiS)) (plusW (step wiU)) (@RealTerm.notLe (rae * 4⁻¹) wjF (@revLe (@RealTerm.le (rae * 4⁻¹) wjF) wjG (@RealTerm.add waf wgm) (@Rules.compareLe false false false 0 8 (rae * 4⁻¹) (rak * rad) (endLT (Pack.zeroP wjI)
       (minusW wjJ) 3 (sumW (testLT (Pack.zeroM wjI) (plusW (start wjH)) wjK) (testRev (minusW (start wjH)) (sP 4 (plusW wjJ)) wek)) rfl)) (endLT (aP (plusW wjP) (sP 8 wjW)) (minusW (start wjL)) 26214399 (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW (step
       wjR)) (plusW wjR) wbI)) (mulW 2394524282602951339107964814539358483847138469617336319 (testLT (Pack.zeroM (Pack.Env.mk kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19
       (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 1)))))))))))))))))))))) wjL)) (plusW wjX) waO))) (sumW (mulW 2883583
       (testLT (sM 100 (minusW (step wjV))) (sP 70 (plusW wjX)) waP.2)) (sumW (mulW kQ40 (testLT (minusW (step wjP)) (plusW (step wjM)) wef)) (mulW 26214399 (testRev (minusW wjM) (plusW wjT) whe))))) (sumW (sumW (mulW 52428799 (testEq (minusW (step wjU)) wjW
       wes)) (mulW 26214399 (testRev (minusW (step wjS)) (plusW wjM) waU))) (sumW (mulW 26214399 (testRev (nM (plusW wjS)) (plusW (step wjT)) (@Rules.Scale.Kinv false 4))) (sumW (mulW 26214399 (testEq (minusW wjS) (sP 2 (plusW (step wjU))) (@Rules.Scale.Kpower
       false 4 2 2 rfl))) (mulW 24 (testLE (sM 1048576 (minusW wjO)) (plusW (step wjR)) wga)))))) (sumW (sumW (sumW (mulW kQ40 (testLE (sM 1048576 (minusW wjV)) (plusW (step wjP)) wev)) (mulW 30223145490365729367654374 (testLT (sM 65536 (minusW (step wjQ)))
       (aP (plusW wjR) wjY) wez))) (sumW (mulW 1980704062856608439838597119999 (testLT (sM 65536 (minusW wjQ)) (aP (plusW (step wjQ)) wjY) wbg)) (sumW (mulW 26214399 (testLT (sM 65536 (minusW wjN)) (aP (plusW (step wjO)) wjY) weG)) (mulW 1717986918399 (testLT
       (sM 65536 (minusW (step wjM))) (aP (plusW wjN) wjY) weH))))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW (step wjO)) (minusW wjU)) (plusW (step wjS)) wbG)) (sumW (mulW 26214399 (testEq (minusW wjP) (aP (plusW wjO) (plusW (step wjN))) wfv)) (mulW
       26214399 (testRev (aM (minusW wjT) (minusW (step wjT))) (plusW (start wjL)) ((@Rules.Scale.lift false (rae * 4⁻¹) (rae) false 1 4 wej rfl).1 wjK))))) (sumW (mulW 129807421463370690713262300856319999 (testLT (sM kQ1 (minusW wjX)) (plusW wjQ) wci)) (sumW
       (mulW 118059162071741130342399 (testLT (sM 256 (minusW wjR)) (plusW wjV) wgr)) (mulW 26214399 (testLT (minusW (step wjN)) (aP (plusW wjU) (sP 1 wjW)) wig))))))) rfl))))))))))) rfl);
    endW (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW whJ) whK waI)) (mulW 1362724365022201115061251292528639 (testLT (Pack.zeroM (Pack.Env.mk kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up
       kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 1))))))))))))))))))) whD)) whO waO))) (sumW (mulW 4456447 (testLT (sM 100 (minusW whN)) (sP 70
       whO) waP.2)) (mulW 26214399 (testRev (minusW (start whD)) (plusW whE) whP)))) (sumW (sumW (mulW 26214399 (testEq (minusW (step whM)) (plusW (step whH)) waR)) (mulW 26214399 (testRev (sM 43 (minusW (step whI))) (plusW whL) waS.2.2.1))) (sumW (mulW
       26214399 (testRev (minusW whM) (plusW (start whD)) whQ)) (sumW (mulW 26214399 (testRev (minusW (step whJ)) (plusW (step whF)) waU)) (mulW 24 (testLE (sM 1048576 (minusW (step whG))) (plusW whJ) wga)))))) (sumW (sumW (sumW (mulW kQ25 (testLT (sM 65536
       (minusW whI)) (aP whK (sP 1048576 whO)) wbg)) (mulW 26214399 (testRev (aM (minusW whH) (minusW (step whL))) (plusW (step whJ)) wbG))) (sumW (mulW 26214399 (testEq (minusW (step whH)) (aP (plusW (step whG)) (plusW whG)) wfv)) (mulW 26214399 (testRev (aM
       (minusW whL) (minusW (step whF))) (plusW whM) wbO)))) (sumW (sumW (mulW kQ26 (testLT (sM kQ1 (minusW (step whN))) (plusW whI) wci)) (mulW 26214399 (testEq (minusW whF) (aP (plusW (step whM)) (plusW (step whE))) wdq))) (sumW (mulW 26214399 (testLT
       (minusW whG) (aP (plusW (step whL)) (sP 1 (plusW whN))) wig)) (sumW (mulW 26214399 (testLE (minusW whE) (aP (plusW whF) wih) wkD)) (mulW 26214399 (testLE (minusW (step whE)) (aP (plusW whH) wih) (@Rules.compareLe false false false 0 8 waa (raa) wdp
       (endLE wkf (sM 256 (minusW (step wki))) 358399 (sumW (sumW (sumW (sumW (mulW 8169724 (testLT (minusW wkl) wkm wbI)) (sumW (mulW 782492223166122850399502490473302057816328105881190014648319 (testLT (Pack.zeroM (Pack.Env.mk kQ20 (Pack.up kQ20 (Pack.up
       kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up
       kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 (Pack.up kQ20 1)))))))))))))))))))))))))) wjZ)) (plusW wko) waO)) (mulW 770981494783 (testLT (sM 100 (minusW (step wkn))) (sP 70 (plusW wko)) waP.2)))) (sumW (mulW kQ41 (testLT
       (minusW wkj) (plusW wkh) wef)) (sumW (mulW kQ42 (testRev (minusW wkg) (plusW (step wkg)) whP)) (mulW kQ43 (testEq (minusW (step wke)) (plusW wkc) waR))))) (sumW (sumW (mulW kQ42 (testRev (sM 43 (minusW wkk)) (plusW wkd) waS.2.2.1)) (sumW (mulW 131071999
       (testEq (minusW wkn) (plusW (step wkl)) wby.2.1)) (mulW kQ42 (testRev (minusW wke) (plusW wkg) whQ)))) (sumW (sumW (mulW kQ42 (testRev (minusW (step wkc)) (plusW (step wka)) waU)) (mulW 8169724 (testLE (sM 1048576 (minusW (step wkb))) (plusW wkl) wga)))
       (sumW (mulW kQ41 (testLE (sM 1048576 (minusW (step wkd))) (plusW wkj) wev)) (mulW 9876440375923674505679567279874 (testLT (sM 65536 (minusW wkk)) (aP wkm wkp) wez)))))) (sumW (sumW (sumW (mulW 647262396476533932404584478452940799 (testLT (sM 65536
       (minusW (step wkj))) (aP (plusW wkk) wkp) wbg)) (sumW (mulW kQ42 (testLT (sM 65536 (minusW (step wkh))) (aP (plusW wki) wkp) weG)) (mulW 561410637142425599 (testLT (sM 65536 (minusW wkh)) (aP (plusW (step wkh)) wkp) weH)))) (sumW (mulW kQ42 (testRev (aM
       (minusW wki) (minusW wkn)) (plusW (step wkc)) wbG)) (sumW (mulW kQ43 (testEq (minusW wkc) (aP (plusW (step wkb)) (plusW wkb)) wfv)) (mulW kQ42 (testRev (aM (minusW wkd) (minusW (step wka))) (plusW wke) wbO))))) (sumW (sumW (mulW 130713599 (testLT (sM
       65536 (minusW (start wjZ))) (aP wkf wkp) wfw)) (sumW (mulW 42418988415486127794066848379891928268799 (testLT (sM kQ1 (minusW wko)) (plusW (step wkj)) wci)) (mulW kQ42 (testEq (minusW wka) (aP wkf (plusW (start wjZ))) wdq)))) (sumW (sumW (mulW 13107199
       (testLT (sM 10 (minusW (step wkl))) (sP 7 (plusW (step wki))) (@Project.posLt (raa) (@RealTerm.scale 10 waq) (@RealTerm.scale 7 1) (@RealTerm.scale 10 (raa * Rules.L false rah)) (@RealTerm.scale 7 (raa)) (@Monomial.Proof.scale (raa) 10 waq (raa *
       Rules.L false rah) (@Monomial.Proof.join (raa * Rules.L false 2) (raa * Rules.L false rah) (Rules.L false 2 * (raa * 1)) wkr wkr)) (@Monomial.Proof.scale (raa) 7 1 (raa) (@Monomial.Proof.join (raa * 1) (raa) (raa * 1) (@Monomial.Proof.merge (raa) 1 (raa
       * 1) 1 (raa * 1) wjs wde wkq) wjs)) wbq wcb))) (mulW 38579845218451853537810841599 (testLT (sM 256 (minusW (step wkk))) (plusW (step wkd)) wgr))) (sumW (mulW kQ43 (testLT (minusW wkb) (aP (plusW wkn) (sP 1 wks)) wig)) (mulW kQ42 (testLE (minusW (step
       wkg)) (aP (plusW wka) (sP 8 wks)) wkD))))))) rfl))))))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

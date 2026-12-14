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
-- Arithmetic certificate for testSizeBound. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 241785163922925834954343800
private abbrev kQ1 : ℕ := 488761328042330780860456
private abbrev kQ2 : ℕ := 7457906006505291836
private abbrev kQ3 : ℕ := 233059562703290368
private abbrev kQ4 : ℕ := 3556206706688
private abbrev kQ5 : ℕ := 18446744073709551616
private abbrev kQ6 : ℕ := 122190332010582695215109
private abbrev kQ7 : ℕ := 122190332010582695215104
private abbrev kQ8 : ℕ := 1864476501626322944
private abbrev kQ9 : ℕ := 26175143564203511849746605878487393353960858354183054480
private abbrev kQ10 : ℕ := 2170618320
private abbrev kQ11 : ℕ := 51982248746170950078333138328376454551586600804534153380640
private abbrev kQ12 : ℕ := 15863723372244549113751058282884391592731901416072806400
private abbrev kQ13 : ℕ := 25904350386243531658232008
private abbrev kQ14 : ℕ := 241785163922925834954344400
private abbrev kQ15 : ℕ := 185773484629032959
private abbrev kQ16 : ℕ := 194797617418372865064959
private abbrev kQ17 : ℕ := 1558380939346982920519679
private abbrev kQ18 : ℕ := 60446290980731458682879929
private abbrev kQ19 : ℕ := 85898035199
private abbrev kQ20 : ℕ := 368934881474191032319
private abbrev kQ21 : ℕ := 386856262276681335905976319
private abbrev kQ22 : ℕ := 3094850098213450687247810559
private abbrev kQ23 : ℕ := 118059162071741104127999
private abbrev kQ24 : ℕ := 944473296573928833023999
private abbrev kQ25 : ℕ := 6476087596560882914557977
private abbrev kQ26 : ℕ := 6476087596560882914557952
private abbrev kQ27 : ℕ := 809510949570110364319744
private abbrev kQ28 : ℕ := 12352156823274389504

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_testSizeBound
    (z : ℕ)
    (m : ℕ)
    (evt633 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))))) 3 (rc m))
    (evt972 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))) 3 (rc z)) :
    (rc (2 ^ m)) * (Real.exp ((rc z) * (rc (m * 2 ^ m))) * (((rc (z ^ 40 * 2 ^ m)) + 1) ^ 2 ^ m * ((rc (8 * z ^ 53)) + 1) ^ (z ^ 40 * 2 ^ m))) ≤ Real.exp ((rc z) ^ 2 * (rc (m * 2 ^ m))) := by
  exact (
    let count8 : ℕ := z ^ 40 * 2 ^ m;
    let raa := (rc z);
    let rab := (rc m);
    let rac := (rc (2 ^ m));
    let rad := (rc (m * 2 ^ m));
    let rae := (rc count8);
    let raf := (rc (z ^ 40));
    let rag := (rc (8 * z ^ 53));
    let rah := (rc 2);
    let rai := (rc (z ^ 53));
    let raj := (rc 8);
    let waa := @Rules.L false (raa ^ 2 * (rab * rac));
    let wab := @Rules.L false (rab);
    let wac := @Rules.L false (raa ^ 2);
    let wad := @Rules.L false (raa ^ 2 * rad);
    let wae := @Rules.L false (raa);
    let waf := @Rules.L false wae;
    let wag := @Rules.L false (rab * rac);
    let wah := @Rules.L false (rac);
    let wai := @Rules.L false (rae + 1);
    let waj := @Rules.L false 2;
    let wak := stack waa (stack wab (stack wac (stack wad (stack waf (stack wag (stack wae (stack wah (stack (@Rules.L false wai) (stack waj (stack (@Rules.L false (rac * Rules.L false (rae + 1))) (stack 1 (@Pack.Slots.nil kQ0))))))))))));
    let wal := step (start wak);
    let wam := step (step wal);
    let wan := step (step wam);
    let wao := step (step wan);
    let wap := step (step wao);
    let waq := sP 2 (plusW wap);
    let war := @Rules.L false 1;
    let was := stack war (@Pack.Slots.nil 264);
    let wat := stack waj (stack wai was);
    let wau := Pack.Env.mk 264 (Pack.up 264 (Pack.up 264 (Pack.up 264 1))) wat;
    let wav := step (start wat);
    let waw := Pack.zeroM wau;
    let wax := @RealTerm.zero;
    let way := @Rules.log_one_rule false;
    let waz := @RealTerm.eqGe war wax way;
    let waA := stack waj (stack 1 (@Pack.Slots.nil 676));
    let waB := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) waA;
    let waC := step (start waA);
    let waD := @Rules.one_rule;
    let waE := @Rules.log_two_false;
    let waF := endLT (Pack.zeroP waB) (minusW (start waA)) 99 (sumW (mulW 68 (testLE (Pack.zeroM waB) (plusW waC) (@RealTerm.weaken wax 1 waD))) (testLT (sM 69 (minusW waC)) (sP 100 (plusW (start waA))) waE.1)) rfl;
    let waG := @RealTerm.weaken wax waj waF;
    let waH := stack 1 (@Pack.Slots.nil kQ1);
    let waI := stack (rae + 1) waH;
    let waJ := step (start waI);
    let waK := start (stack (rae + 1) (stack (rae) (stack 1 (@Pack.Slots.nil 488761328042330780860476))));
    let waL := step (step waK);
    let waM := start (stack (raf * rac) (stack (rae) waH));
    let waN := step (step waM);
    let waO := @Rules.L false (raf * rac);
    let waP := start (stack waO (stack (raf * rac) (stack 1 (@Pack.Slots.nil 488761328042330803142676))));
    let waQ := step (step waP);
    let waR := @Rules.L false (rah ^ m * raa ^ 40);
    let waS := start (stack waR (stack waO (stack 1 (@Pack.Slots.nil 7457906006505291816))));
    let waT := step (step waS);
    let waU := @Rules.L false (rah ^ m);
    let waV := @Rules.L false (raa ^ 40);
    let waW := stack waR (stack waU (stack waV (stack 1 (@Pack.Slots.nil kQ2))));
    let waX := step (start waW);
    let waY := step (step waX);
    let waZ := @Rules.mul_rules false (rab) (@Rules.L false (rah));
    let wba := @Asym.costOf 1048576 1;
    let wbb := @Rules.Scale.K false 8 1;
    let wbc := @Asym.costOf 1048576 wbb;
    let wbd := @Asym.envelope wba wbc;
    let wbe := @Asym.costOf 1048576 wbd;
    let wbf := @Asym.costOf 1048576 (rag + 1);
    let wbg := @Rules.L false (rag + 1);
    let wbh := @Rules.L false wbg;
    let wbi := @Asym.costOf 1048576 wbh;
    let wbj := @Asym.envelope wbf wbi;
    let wbk := @Asym.envelope wbe wbj;
    let wbl := @Pack.Slots.nil 4194308;
    let wbm := stack wbk (stack wbd wbl);
    let wbn := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbm;
    let wbo := step (start wbm);
    let wbp := stack wbd (stack 1 wbl);
    let wbq := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbp;
    let wbr := step (start wbp);
    let wbs := @RealTerm.reflex wbd;
    let wbt := endLT (Pack.zeroP wbq) (minusW (start wbp)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbq) (plusW wbr) waD)) (testLE (sM 1048576 (minusW wbr)) (plusW (start wbp)) ((@Asym.costSpecs wbd 1048576 1 (@Asym.envelopeLeft wbd wba wbc wbs)).1))) rfl;
    let wbu := @RealTerm.reflex wbk;
    let wbv := @RealTerm.weaken wax wbk (endLT (Pack.zeroP wbn) (minusW (start wbm)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbn) (plusW wbo) wbt)) (testLE (sM 1048576 (minusW wbo)) (plusW (start wbm)) ((@Asym.costSpecs wbk 1048576 wbd (@Asym.envelopeLeft
       wbk wbe wbj wbu)).1))) rfl);
    let wbw := @chainWS wax wbk (rab) wbv (@Asym.wideHead false wbk 3 (rab) (id evt633));
    let wbx := waZ.1 wbw waF;
    let wby := (@Rules.pow_rules false (rah) m).2;
    let wbz := start (stack wae (stack waV (stack 1 (@Pack.Slots.nil 37289530032526462980))));
    let wbA := step (step wbz);
    let wbB := start (stack waf (stack wae (stack 1 (@Pack.Slots.nil 932238250924572772))));
    let wbC := step (step wbB);
    let wbD := @Rules.L false waf;
    let wbE := start (stack wbD (stack waf (stack 1 (@Pack.Slots.nil 14224938238052))));
    let wbF := step (step wbE);
    let wbG := start (stack wbD (stack wbd (stack 1 (@Pack.Slots.nil 217055432))));
    let wbH := step (step wbG);
    let wbI := start (stack wbd (stack wbb (stack 1 (@Pack.Slots.nil 1287651728))));
    let wbJ := step (step wbI);
    let wbK := @Rules.Scale.K false 2 1;
    let wbL := start (stack wbK (stack wbb (stack 1 (@Pack.Slots.nil 2428))));
    let wbM := step (step wbL);
    let wbN := start (stack wbK (stack waj (stack 1 (@Pack.Slots.nil 1076))));
    let wbO := step (step wbN);
    let wbP := @Asym.wideTail false wbd 2 (raa) (id evt972);
    let wbQ := @Asym.wideTail false wbd 1 wae wbP;
    let wbR := endLT (sP 54263808 (plusW wbH)) (sM 25 (minusW wbG)) 0 (sumW (testLT (sM 54263808 (minusW wbH)) (sP 25 (plusW (step wbG))) (endLT (sP 54263808 (plusW wbJ)) (sM 25 (minusW wbI)) 3 (sumW (mulW 1048575 (testLT (sM 207 (minusW wbJ)) (sP 100 (plusW
       (step wbI))) (endLT (sP 207 (plusW wbM)) (sM 100 (minusW (step wbL))) 0 (sumW (mulW 2 (testLT (sM 69 (minusW wbM)) (sP 100 (plusW wbL)) (endLT (sP 69 (plusW wbO)) (sM 100 (minusW wbN)) 0 (sumW (testLT (sM 69 (minusW wbO)) (sP 100 (plusW (step wbN)))
       waE.1) (mulW 99 (testRev (minusW (step wbN)) (plusW wbN) (@Rules.Scale.K2 false)))) rfl))) (mulW 99 (testRev (sM 3 (minusW wbL)) (plusW (step wbL)) (@Rules.Scale.Kpower false 8 3 2 rfl)))) rfl))) (mulW 99 (testLE (sM 1048576 (minusW (step wbI))) (plusW
       wbI) ((@Asym.costSpecs wbd 1048576 wbb (@Asym.envelopeRight wbd wba wbc wbs)).1)))) rfl)) (mulW 24 (testLT (minusW (step wbG)) (plusW wbG) (@Asym.wideHead false wbd 0 wbD (@Asym.wideTail false wbd 0 waf wbQ))))) rfl;
    let wbS := @RealTerm.weaken wax wbd wbt;
    let wbT := @chainWS wax wbd waf wbS (@Asym.wideHead false wbd 1 waf wbQ);
    let wbU := ((@Rules.log_rules false wae).2).1 (@RealTerm.weaken wax wae (@chainWS wax wbd wae wbS (@Asym.wideHead false wbd 2 wae wbP)));
    let wbV := endLT (sP kQ3 (plusW wbC)) (sM 25 (minusW (step wbB))) 0 (sumW (mulW 65535 (testLT (sM kQ4 (minusW wbC)) (sP 25 (plusW wbB)) (endLT (sP kQ4 (plusW wbF)) (sM 25 (minusW (step wbE))) 0 (sumW (mulW 65535 (testLT (sM 54263808 (minusW wbF)) (sP 25
       (plusW wbE)) wbR)) (mulW 24 (testLT (sM 65536 (minusW wbE)) (aP (plusW (step wbE)) (sP 1048576 (plusW wbF))) (((@Rules.log_rules false waf).2).1 (@RealTerm.weaken wax waf wbT))))) rfl))) (mulW 24 (testLT (sM 65536 (minusW wbB)) (aP (plusW (step wbB))
       (sP 1048576 (plusW wbC))) wbU))) rfl;
    let wbW := (@Rules.npowLit false (raa) 40 rfl).2;
    let wbX := @Rules.mul_rules false (rah ^ m) (raa ^ 40);
    let wbY := stack 1 (@Pack.Slots.nil 12);
    let wbZ := stack 2 wbY;
    let wca := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbZ;
    let wcb := step (start wbZ);
    let wcc := @chainWS wax wbd (raa) wbS (@Asym.wideHead false wbd 3 (raa) (id evt972));
    let wcd := wbW.1 wcc;
    let wce := wbX.2.2.2.2.2.2.2.2.2.2.1 (wbX.1 (wby.1 (endLT (Pack.zeroP wca) (minusW (start wbZ)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wca) (plusW wcb) waD)) (testRev (sM 2 (minusW wcb)) (plusW (start wbZ)) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat
       2)))) rfl)) wcd);
    let wcf := @Rules.nat_pow 2 m;
    let wcg := @Monomial.Proof.single (rah ^ m);
    let wch := @Monomial.Proof.single (raf);
    let wci := @Rules.nat_pow z 40;
    let wcj := @Rules.compareEq false (raf * rac) (rah ^ m * raa ^ 40) (@eqComp (raf * rac) (raf * rah ^ m) (rah ^ m * raa ^ 40) (@eqFlip (raf * rah ^ m) (raf * rac) (@eqFlip (raf * rac) (raf * rah ^ m) (@Monomial.Proof.dist (raf) (rac) (rah ^ m) (raf * rac)
       (raf * rah ^ m) (@Monomial.Proof.rfl' (raf * rac)) (@Monomial.Proof.rfl' (raf * rah ^ m)) wcf))) (@Monomial.Proof.dist (rah ^ m) (raf) (raa ^ 40) (raf * rah ^ m) (rah ^ m * raa ^ 40) (@Monomial.Proof.join (rah ^ m * raf) (raf * rah ^ m) (rah ^ m * (raf
       * 1)) (@Monomial.Proof.merge (rah ^ m) (raf) (rah ^ m * 1) (raf * 1) (rah ^ m * (raf * 1)) wcg wch (@Monomial.Proof.takeL (rah ^ m) 1 (raf * 1) (raf * 1) (@Monomial.Proof.left (raf * 1)))) (@Monomial.Proof.merge (raf) (rah ^ m) (raf * 1) (rah ^ m * 1)
       (rah ^ m * (raf * 1)) wch wcg (@Monomial.Proof.takeR (rah ^ m) (raf * 1) 1 (raf * 1) (@Monomial.Proof.right (raf * 1))))) (@Monomial.Proof.rfl' (rah ^ m * raa ^ 40)) wci));
    let wck := @Rules.nat_rules count8;
    let wcl := @Rules.nat_mul (z ^ 40) (2 ^ m);
    let wcm := @Rules.add_rule (rae) 1;
    let wcn := endLT (Pack.zeroP wau) (minusW wav) 0 (sumW (testLE waw (plusW (step wav)) waz) (sumW (mulW 63 (testLE waw (plusW (start wat)) waG)) (testLT (aM (minusW (step wav)) (sM 64 (minusW (start wat)))) (plusW wav) (@Rules.compareLt false false false 64
       0 1 (rae + 1) waD (endLT (sP kQ5 (plusW waJ)) (minusW (start waI)) 4 (sumW (testLT (sM kQ6 (minusW waJ)) (sP 5 (plusW (start waI))) (endLT (sP kQ6 (plusW waL)) (sM 5 (minusW waK)) 0 (sumW (testLT (sM kQ7 (minusW waL)) (sP 5 (plusW (step waK))) (endLT
       (sP kQ7 (plusW waN)) (sM 5 (minusW (step waM))) 0 (sumW (testLT (sM kQ7 (minusW waN)) (sP 5 (plusW waM)) (endLT (sP kQ7 (plusW waQ)) (sM 5 (minusW (step waP))) 0 (sumW (mulW 65535 (testLT (sM kQ8 (minusW waQ)) (sP 5 (plusW waP)) (endLT (sP kQ8 (plusW
       waT)) (sM 5 (minusW (step waS))) 0 (sumW (testLT (sM kQ8 (minusW waT)) (sP 5 (plusW waS)) (endLT (sP kQ8 (plusW waY)) (sM 5 (minusW (start waW))) 0 (sumW (mulW 4 (testLT (Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2
       1)))) waW)) (plusW waX) (@chainSW wax (rab * Rules.L false rah) waU wbx (@RealTerm.eqGe waU (rab * Rules.L false rah) wby.2.1)))) (sumW (testLT (sM kQ8 (minusW waY)) (sP 5 (plusW (step waX))) (endLT (sP kQ8 (plusW wbA)) (sM 5 (minusW (step wbz))) 4
       (sumW (mulW 39 (testLT (sM kQ3 (minusW wbA)) (sP 25 (plusW wbz)) wbV)) (mulW 24 (testRev (sM 40 (minusW wbz)) (plusW (step wbz)) wbW.2.1))) rfl)) (mulW 4 (testRev (aM (minusW waX) (minusW (step waX))) (plusW (start waW)) wce)))) rfl)) (mulW 4 (testRev
       (minusW waS) (plusW (step waS)) wcj))) rfl))) (mulW 4 (testLT (sM 65536 (minusW waP)) (aP (plusW (step waP)) (sP 1048576 (plusW waQ))) (((@Rules.log_rules false (raf * rac)).2).1 (@chainWW wax (rae) (raf * rac) wck.1 (@RealTerm.eqLe (rae) (raf * rac)
       wcl)))))) rfl)) (mulW 4 (testRev (minusW waM) (plusW (step waM)) wcl))) rfl)) (mulW 4 (testRev (aM (minusW (step waK)) (minusW waL)) (plusW waK) wcm))) rfl)) (mulW 122098098290214147457028 (testLT (Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1
       1)) waI)) (plusW waJ) waD))) rfl))))) rfl;
    let wco := @Rules.L false (rae);
    let wcp := @Rules.L false waj;
    let wcq := @Rules.L false (rab * Rules.L false rah);
    let wcr := @Rules.L false wab;
    let wcs := @Rules.L false wcr;
    let wct := @Rules.L false (raa ^ 53);
    let wcu := stack (rai) (stack waO (stack (raj * rai) (stack wco (stack (rag) (stack wai (stack (rag + 1) (stack wcp (stack wcq (stack (rab * Rules.L false rah) (stack waU (stack waR (stack wcs (stack wcr (stack wab (stack (rab) (stack wbk (stack waf (stack
       wae (stack wct (stack waj (stack waV (stack (raa ^ 53) (stack war (stack 1 (@Pack.Slots.nil kQ9)))))))))))))))))))))))));
    let wcv := step (start wcu);
    let wcw := step (step wcv);
    let wcx := step (step wcw);
    let wcy := step (step wcx);
    let wcz := step (step wcy);
    let wcA := step (step wcz);
    let wcB := step (step wcA);
    let wcC := step (step wcB);
    let wcD := step (step wcC);
    let wcE := step (step wcD);
    let wcF := sP 1 (plusW (step wcE));
    let wcG := stack (rae + 1) (stack (rae) wbY);
    let wcH := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcG;
    let wcI := Pack.zeroM wcH;
    let wcJ := step (start wcG);
    let wcK := start (stack (rae + 1) (stack (rae) (stack 1 (@Pack.Slots.nil 16))));
    let wcL := plusW (step wcK);
    let wcM := step (step wcK);
    let wcN := @RealTerm.le (rac) wax;
    let wcO := (((((@Rules.mul_rules false (rac) (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))).2).2).2).2).2;
    let wcP := @Rules.exp_false (raa ^ 2 * rad);
    let wcQ := Pack.zeroM (Pack.Env.mk kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up
       kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 1))))))))))))))))))))))))) wcu);
    let wcR := step (step wcE);
    let wcS := step (step wcR);
    let wcT := plusW (step wcS);
    let wcU := @Asym.wideTail false wbk 2 (rab) (id evt633);
    let wcV := @Asym.wideTail false wbk 1 wab wcU;
    let wcW := @Asym.wideHead false wbk 0 wcs (@Asym.wideTail false wbk 0 wcr wcV);
    let wcX := minusW (step wcS);
    let wcY := @Rules.add_rule (rag) 1;
    let wcZ := @Rules.compareEq false (rae) (raf * rac) wcl;
    let wda := @Rules.nat_mul 8 (z ^ 53);
    let wdb := @Rules.Scale.linear (raj * rai) (rai) false 8 0 (@Rules.Scale.left (raj) (rai) false 8 1 (@Rules.Scale.nat 8));
    let wdc := @Rules.nat_pow z 53;
    let wdd := plusW (step wcD);
    let wde := (((@Rules.npowLit false (raa) 53 rfl).2).2).1;
    let wdf := @Asym.envelopeRight wbk wbe wbj wbu;
    let wdg := (@Asym.costSpecs wbk 1048576 (rag + 1) (@Asym.envelopeLeft wbk wbf wbi wdf)).1;
    let wdh := sP 1048576 wcT;
    let wdi := ((@Rules.log_rules false (raa ^ 53)).2).1 (@chainWW wax (rai) (raa ^ 53) ((@Rules.nat_rules (z ^ 53)).1) (@RealTerm.eqLe (rai) (raa ^ 53) wdc));
    let wdj := ((@Rules.log_rules false wab).2).1 (@RealTerm.weaken wax wab (@chainWS wax wbk wab wbv (@Asym.wideHead false wbk 2 wab wcU)));
    let wdk := ((@Rules.log_rules false wcr).2).1 (@RealTerm.weaken wax wcr (@chainWS wax wbk wcr wbv (@Asym.wideHead false wbk 1 wcr wcV)));
    let wdl := waZ.2.2.2.2.2.2.2.2.2.2.1 wbx;
    let wdm := ((@Rules.log_rules false (rab * Rules.L false rah)).2).1 (waZ.2.2.2.2.1 ((@Rules.nat_rules m).1) waG);
    let wdn := stack waj (stack 1 (@Pack.Slots.nil 1352));
    let wdo := step (start wdn);
    let wdp := @Rules.compareLt false false false 0 1 1 waj waD (endLT (plusW wdo) (sM 2 (minusW (start wdn))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wdo)) (sP 100 (plusW (start wdn))) waE.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352
       (Pack.up 1352 1)) wdn)) (plusW wdo) waD))) rfl);
    let wdq := @RealTerm.scale kQ5 1;
    let wdr := stack wbD (stack waj (stack war (stack 1 (@Pack.Slots.nil kQ10))));
    let wds := step (start wdr);
    let wdt := Pack.Env.mk kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 1)))) wdr;
    let wdu := step (step wds);
    let wdv := start (stack waj (stack 1 (@Pack.Slots.nil 680)));
    let wdw := endLT (sP 10 (plusW wdv)) (sM 7 (minusW (step wdv))) 9 (testLT (sM 100 (minusW wdv)) (sP 70 (plusW (step wdv))) waE.2) rfl;
    let wdx := @RealTerm.notLe waf wdq (@revLe (@RealTerm.le waf wdq) wbD (@RealTerm.add war (@RealTerm.scale 64 waj)) (@Rules.compareLe false false false 0 64 waf 1 wbT) (endLT (aP (plusW (step wds)) (sP 64 (plusW wds))) (minusW (start wdr)) 249 (sumW (sumW
       (mulW 249 (testLE (minusW (step wds)) (Pack.zeroP wdt) (@RealTerm.eqLe war wax way))) (mulW 1599 (testLT (sM 10 (minusW wds)) (sP 7 (plusW wdu)) wdw))) (sumW (mulW 9 (testLT (sM 54263808 (minusW wdu)) (sP 25 (plusW (start wdr))) wbR)) (mulW 542626879
       (testLT (Pack.zeroM wdt) (plusW wdu) waD)))) rfl));
    let wdy := @Monomial.Proof.single (rab);
    let wdz := @Monomial.Proof.right (rab * 1);
    let wdA := @Monomial.Proof.merge (rab) waj (rab * 1) (Rules.L false 2 * 1) (Rules.L false 2 * (rab * 1)) wdy (@Monomial.Proof.single waj) (@Monomial.Proof.takeR waj (rab * 1) 1 (rab * 1) wdz);
    let wdB := step (step wap);
    let wdC := (@Rules.npowLit false (raa) 2 rfl).2;
    let wdD := @Rules.nat_mul m (2 ^ m);
    let wdE := @Monomial.Proof.dist (raa ^ 2) (rad) (rab * rac) (raa ^ 2 * rad) (raa ^ 2 * (rab * rac)) (@Monomial.Proof.rfl' (raa ^ 2 * rad)) (@Monomial.Proof.rfl' (raa ^ 2 * (rab * rac))) wdD;
    let wdF := @Rules.compareEq false (raa ^ 2 * rad) (raa ^ 2 * (rab * rac)) wdE;
    let wdG := @Rules.mul_rules false (rab) (rac);
    let wdH := @Rules.mul_rules false (raa ^ 2) (rab * rac);
    let wdI := @Rules.mul_rules false (rac) wai;
    let wdJ := @Rules.L false (raa * rad);
    let wdK := @Rules.L false (raa * (rab * rac));
    let wdL := stack (rai) (stack (raj * rai) (stack (rag) (stack (rae * Rules.L false (rag + 1)) (stack (rag + 1) (stack (rac * Rules.L false (rae + 1)) (stack wdJ (stack wcp (stack wcq (stack wag (stack (@Rules.L false ((rag + 1) ^ count8)) (stack (@Rules.L
       false ((rae + 1) ^ 2 ^ m)) (stack (raa * rad) (stack (rab * Rules.L false rah) (stack waU (stack (@Rules.L false ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8)) (stack (@Rules.L false (Real.exp (raa * rad))) (stack (@Rules.L false (Real.exp (raa * rad) *
       ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))) (stack wah (stack (@Rules.L false (rac * (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8)))) (stack wdK (stack (raa ^ 2 * rad) (stack (@Rules.L false (Real.exp (raa ^ 2 * rad))) (stack wcs
       (stack wcr (stack wab (stack wbk (stack waf (stack wae (stack wct (stack waj (stack (raa ^ 53) (stack war (stack 1 (@Pack.Slots.nil kQ11))))))))))))))))))))))))))))))))));
    let wdM := step (start wdL);
    let wdN := step (step wdM);
    let wdO := step (step wdN);
    let wdP := step (step wdO);
    let wdQ := step (step wdP);
    let wdR := step (step wdQ);
    let wdS := step (step wdR);
    let wdT := step (step wdS);
    let wdU := step (step wdT);
    let wdV := step (step wdU);
    let wdW := step (step wdV);
    let wdX := Pack.zeroM (Pack.Env.mk kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11
       (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11 (Pack.up kQ11
       (Pack.up kQ11 1)))))))))))))))))))))))))))))))))) wdL);
    let wdY := step (step wdW);
    let wdZ := step (step wdY);
    let wea := step (step wdZ);
    let web := step (step wea);
    let wec := step (step web);
    let wed := step (step wec);
    let wee := plusW (step wdU);
    let wef := @Rules.compareEq false (rac) (rah ^ m) wcf;
    let weg := plusW (step wdR);
    let weh := @Rules.exp_false (raa * rad);
    let wei := minusW (step wea);
    let wej := @Rules.compareEq false (raa * rad) (raa * (rab * rac)) (@Monomial.Proof.dist (raa) (rad) (rab * rac) (raa * rad) (raa * (rab * rac)) (@Monomial.Proof.rfl' (raa * rad)) (@Monomial.Proof.rfl' (raa * (rab * rac))) wdD);
    let wek := sP 1048576 (plusW wed);
    let wel := @Rules.mul_rules false (raa) (rab * rac);
    let wem := (((((@Rules.mul_rules false (Real.exp (raa * rad)) ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8)).2).2).2).2).2;
    let wen := @RealTerm.scale 4 (rae * Rules.L false (rag + 1));
    let weo := @Rules.L false (rae * Rules.L false (rag + 1));
    let wep := @RealTerm.scale 2 waj;
    let weq := stack (rai) (stack waO (stack (raj * rai) (stack wbh (stack wco (stack weo (stack (rag) (stack (rag + 1) (stack wag (stack waU (stack waR (stack wac (stack wad (stack wah (stack waa (stack wcs (stack wcr (stack wab (stack wbk (stack waf (stack
       wae (stack wct (stack waj (stack waV (stack (raa ^ 53) (stack 1 (@Pack.Slots.nil kQ12))))))))))))))))))))))))));
    let wer := step (start weq);
    let wes := step (step wer);
    let wet := step (step wes);
    let weu := step (step wet);
    let wev := step (step weu);
    let wew := step (step wev);
    let wex := step (step wew);
    let wey := step (step wex);
    let wez := step (step wey);
    let weA := step (step wez);
    let weB := step (step weA);
    let weC := plusW (step wez);
    let weD := step (step weB);
    let weE := step (step weD);
    let weF := minusW (step weA);
    let weG := plusW (step weA);
    let weH := sP 1048576 (plusW weE);
    let weI := @Rules.mul_rules false (rae) wbg;
    let weJ := stack wbg (stack waj was);
    let weK := Pack.Env.mk 264 (Pack.up 264 (Pack.up 264 (Pack.up 264 1))) weJ;
    let weL := Pack.zeroM weK;
    let weM := step (start weJ);
    let weN := stack 1 (@Pack.Slots.nil kQ13);
    let weO := stack (rag + 1) weN;
    let weP := step (start weO);
    let weQ := start (stack (rag + 1) (stack (rag) (stack 1 (@Pack.Slots.nil 25904350386243531658232108))));
    let weR := step (step weQ);
    let weS := start (stack (raj * rai) (stack (rag) weN));
    let weT := step (step weS);
    let weU := start (stack (rai) (stack (raj * rai) (stack 1 (@Pack.Slots.nil 25904350386243531658232708))));
    let weV := step (step weU);
    let weW := start (stack (rai) (stack (raa ^ 53) (stack 1 (@Pack.Slots.nil 3238043798280441457279176))));
    let weX := step (step weW);
    let weY := start (stack wct (stack (raa ^ 53) (stack 1 (@Pack.Slots.nil 3238043798280441568690276))));
    let weZ := step (step weY);
    let wfa := start (stack wae (stack wct (stack 1 (@Pack.Slots.nil 49408627293097563416))));
    let wfb := step (step wfa);
    let wfc := @RealTerm.scale 4 (raa * rad);
    let wfd := stack waa (stack wdJ (stack wac (stack wad (stack waf (stack wag (stack wae (stack waj (stack wdK (stack 1 (@Pack.Slots.nil kQ14))))))))));
    let wfe := step (start wfd);
    let wff := step (step wfe);
    let wfg := step (step wff);
    let wfh := step (step wfg);
    let wfi := step (step wfh);
    let wfj := plusW (step wfg);
    Classical.byContradiction (fun hB3626 =>
    let wfk := @Asym.realNLe (rac * (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))) (Real.exp (raa ^ 2 * rad)) hB3626;
    let wfl := @chainWS wax (Real.exp (raa ^ 2 * rad)) (rac * (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))) (@RealTerm.weaken wax (Real.exp (raa ^ 2 * rad)) wcP.1) wfk;
    let wfm := @RealTerm.notLe (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8)) wax (@revLe (@RealTerm.le (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8)) wax) (rac * (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^
       count8))) wax (wcO.1 ((@Rules.nat_rules (2 ^ m)).1)) wfl);
    let wfn := @RealTerm.notLe (rac) wax (@revLe wcN (rac * (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))) wax (@skipGuard wcN (@RealTerm.le wax (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))) (@RealTerm.le (rac *
       (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))) wax) wcO.2.1 (@RealTerm.weaken wax (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8)) wfm)) wfl);
    let wfo := @chainSW wax (raf * rac) (rae) ((@Rules.mul_rules false (raf) (rac)).1 (@chainSW wax (raa ^ 40) (raf) wcd (@RealTerm.eqGe (raf) (raa ^ 40) wci)) wfn) (@RealTerm.eqGe (rae) (raf * rac) wcl);
    let wfp := wdG.1 wbw wfn;
    let wfq := wdG.2.2.2.2.2.2.2.2.2.2.1 wfp;
    let wfr := wdH.1 (wdC.1 wcc) wfp;
    let wfs := wdH.2.2.2.2.2.2.2.2.2.2.1 wfr;
    let wft := @chainSW wax (raa ^ 2 * (rab * rac)) (raa ^ 2 * rad) wfr (@RealTerm.eqGe (raa ^ 2 * rad) (raa ^ 2 * (rab * rac)) wdE);
    let wfu := wel.2.2.2.2.2.2.2.2.2.2.1 (wel.1 wcc wfp);
    endW (sumW (sumW (sumW (mulW 24 (testLE (minusW (step wao)) (aP (plusW wal) waq) (@Rules.compareLe false false false 0 2 wai (rab) wcn (endLE (plusW wcx) (sM 4 (minusW wcC)) 139 (sumW (sumW (sumW (sumW (mulW 139 (testLE (minusW wcx) (aP (plusW wcw) wcF)
       (@Rules.compareLe false false false 0 1 (rae + 1) (rae) (endLT (Pack.zeroP wcH) (minusW (start wcG)) 0 (sumW (testLE wcI (plusW wcJ) wck.1) (sumW (testLT wcI (plusW (step wcJ)) waD) (testRev (aM (minusW wcJ) (minusW (step wcJ))) (plusW (start wcG))
       wcm))) rfl) (endLE (plusW wcK) (sM 2 (minusW (step wcK))) 0 (sumW (testEq (minusW wcK) (aP wcL (plusW wcM)) wcm) (testLE (minusW wcM) wcL (wck.2 wfo))) rfl)))) (sumW (mulW 6543785891050877956406075473060669140191970829240762269 (testLT wcQ wcT waD))
       (mulW 43253759 (testRev wcQ (plusW wcS) way)))) (sumW (mulW 432538 (testLT (sM 100 (minusW (step wcE))) (sP 70 wcT) waE.2)) (sumW (mulW kQ15 (testLT (minusW (step wcC)) (plusW (step wcA)) wcW)) (mulW 139 (testEq (minusW (step wcz)) (plusW wcz)
       wby.2.1))))) (sumW (sumW (mulW kQ16 (testRev (aM (minusW (step wcw)) wcX) (plusW (step wcx)) wcY)) (sumW (mulW 139 (testEq (minusW wcw) (plusW wcv) wcZ)) (mulW kQ16 (testRev (minusW (step wcv)) (plusW (step wcw)) wda)))) (sumW (mulW kQ16 (testRev (sM 8
       (minusW (start wcu))) (plusW (step wcv)) wdb)) (sumW (mulW kQ17 (testRev (minusW (step wcR)) (plusW (start wcu)) wdc)) (mulW 139 (testEq (minusW wcR) (sP 40 wdd) wbW.2.1)))))) (sumW (sumW (sumW (mulW 102130053241043872679177748479 (testRev (sM 53
       (minusW (step wcD))) (plusW wcE) wde)) (sumW (mulW 139 (testEq (minusW wcv) (plusW wcA) wcj)) (mulW kQ15 (testLE (sM 1048576 (minusW (step wcx))) (plusW (step wcC)) wdg)))) (sumW (mulW kQ17 (testLT (sM 65536 (minusW wcE)) (aP (plusW (step wcR)) wdh)
       wdi)) (sumW (mulW 5412892821775325251996420663839 (testLT (sM 65536 (minusW wcD)) (aP wdd wdh) wbU)) (mulW 43253759 (testLT (sM 65536 (minusW wcB)) (aP (plusW (step wcB)) wdh) wdj))))) (sumW (sumW (mulW 2834678415359 (testLT (sM 65536 (minusW (step
       wcA))) (aP (plusW wcB) wdh) wdk)) (sumW (mulW 43253759 (testRev (aM (minusW (step wcB)) (minusW wcy)) (plusW (step wcy)) wdl)) (mulW 659 (testLT (sM 65536 (minusW (step wcy))) (aP (plusW wcz) wdh) wdm)))) (sumW (sumW (mulW 139 (testEq (minusW wcA) (aP
       (plusW (step wcz)) (plusW wcR)) wce)) (mulW 43253759 (testLT (minusW wcS) (aP (plusW wcy) wcF) wdp))) (sumW (mulW 354739343967867715714837424625418239 (testLT (sM kQ5 wcX) (plusW wcD) wdx)) (mulW 79 (testLT (sM 10 (minusW wcz)) (sP 7 (plusW wcC))
       (@Project.posLt (rab) (@RealTerm.scale 10 waj) (@RealTerm.scale 7 1) (@RealTerm.scale 10 (rab * Rules.L false rah)) (@RealTerm.scale 7 (rab)) (@Monomial.Proof.scale (rab) 10 waj (rab * Rules.L false rah) (@Monomial.Proof.join (rab * Rules.L false 2)
       (rab * Rules.L false rah) (Rules.L false 2 * (rab * 1)) wdA wdA)) (@Monomial.Proof.scale (rab) 7 1 (rab) (@Monomial.Proof.join (rab * 1) (rab) (rab * 1) (@Monomial.Proof.merge (rab) 1 (rab * 1) 1 (rab * 1) wdy (@Monomial.Proof.rfl' 1) wdz) wdy)) wbw
       wdw)))))))) rfl)))) (mulW kQ18 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))) wak)) (plusW
       wdB) waD))) (sumW (testLT (sM 100 (minusW wap)) (sP 70 (plusW wdB)) waE.2) (sumW (mulW 24 (testRev (sM 2 (minusW (step wan))) (plusW (step wal)) wdC.2.1)) (mulW 24 (testRev (minusW (start wak)) (plusW wam) wdF))))) (sumW (sumW (mulW 49 (testLT (sM 65536
       (minusW (step wam))) (aP (plusW (step wan)) (sP 1048576 (plusW wdB))) wbU)) (sumW (mulW 24 (testRev (aM (minusW wal) (minusW wao)) (plusW wan) wfq)) (mulW 24 (testRev (aM (minusW (step wal)) (minusW wan)) (plusW (start wak)) wfs)))) (sumW (mulW 3276799
       (testLT (sM kQ5 (minusW wdB)) (plusW (step wam)) wdx)) (sumW (mulW 24 (testEq (minusW (step wap)) (aP (plusW wao) (plusW (step wao))) (wdI.2.2.2.2.2.2.2.2.2.2.1 (wdI.1 wfn wcn)))) (mulW 24 (testLE (minusW wam) (aP (plusW (step wap)) waq)
       (@Rules.compareLe false false false 0 2 (raa ^ 2 * rad) (rac * Rules.L false (rae + 1)) wft (endLE (plusW wdW) (sM 4 (minusW wdO)) 4 (sumW (sumW (sumW (sumW (sumW (mulW 12995562186542737507606926142377948791239871308197692047359 (testLT wdX (plusW wed)
       waD)) (mulW kQ19 (testRev wdX (plusW (step wec)) way))) (sumW (mulW 858980351 (testLT (sM 100 (minusW (step web))) (sP 70 (plusW wed)) waE.2)) (mulW kQ20 (testLT (minusW (step wdZ)) (plusW wdY) wcW)))) (sumW (sumW (mulW 19 (testRev (minusW wdW) (plusW
       (step wdW)) wcP.2)) (mulW 1310699 (testRev (minusW (step wdS)) wee wef))) (sumW (mulW 1310699 (testRev (minusW wdS) (plusW (step wdS)) wby.2.1)) (mulW 19 (testEq (minusW (step wdT)) weg weh.2))))) (sumW (sumW (sumW (mulW 19 (testEq (minusW wdR) (plusW
       wdO) ((((@Rules.pow_rules false (rae + 1) (2 ^ m)).2).2).1))) (mulW 19 (testEq (minusW (step wdQ)) (plusW wdN) ((((@Rules.pow_rules false (rag + 1) count8).2).2).1)))) (sumW (mulW kQ21 (testRev (aM (minusW (step wdM)) (minusW wed)) (plusW (step wdN))
       wcY)) (mulW kQ21 (testRev (minusW wdM) (plusW (step wdM)) wda)))) (sumW (sumW (mulW kQ21 (testRev (sM 8 (minusW (start wdL))) (plusW wdM) wdb)) (mulW kQ22 (testRev (minusW wec) (plusW (start wdL)) wdc))) (sumW (mulW 202824096036516704239472512860159
       (testRev (sM 53 wei) (plusW web) wde)) (sumW (mulW 1310719 (testRev (minusW (step wdV)) (plusW (step wdO)) wej)) (mulW kQ20 (testLE (sM 1048576 (minusW (step wdN))) (plusW (step wdZ)) wdg))))))) (sumW (sumW (sumW (sumW (mulW 19 (testLT (minusW (step
       wdW)) (plusW wdV) (@liftLt false (Real.exp (raa ^ 2 * rad)) (rac * (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8))) wfk wcP.1))) (mulW kQ22 (testLT (sM 65536 (minusW web)) (aP (plusW wec) wek) wdi))) (sumW (mulW 19 (testEq (minusW wdV)
       (aP wee (plusW wdU)) (wcO.2.2.2.2.2.1 wfl))) (mulW 10749677089935385324692043182899199 (testLT (sM 65536 (minusW wea)) (aP (plusW (step wea)) wek) wbU)))) (sumW (sumW (mulW 85899345919 (testLT (sM 65536 (minusW (step wdY))) (aP (plusW wdZ) wek) wdj))
       (mulW 5629499534213119 (testLT (sM 65536 (minusW wdY)) (aP (plusW (step wdY)) wek) wdk))) (sumW (mulW 1310719 (testRev (aM (minusW wdZ) (minusW (step wdU))) (plusW wdQ) wfq)) (mulW kQ19 (testRev (aM (minusW wdZ) (minusW wdP)) (plusW (step wdP)) wdl)))))
       (sumW (sumW (sumW (mulW 1310699 (testLT (sM 65536 (minusW (step wdP))) (aP (plusW wdS) wek) wdm)) (mulW 19 (testLT (sM 65536 (minusW (step wdO))) (aP weg wek) (((@Rules.log_rules false (raa * rad)).2).1 ((((((@Rules.mul_rules false (raa)
       (rad)).2).2).2).2).1 ((@Rules.nat_rules z).1) ((@Rules.nat_rules (m * 2 ^ m)).1)))))) (sumW (mulW 1310719 (testRev (aM wei (minusW wdQ)) (plusW (step wdV)) wfu)) (mulW 19 (testEq (minusW wdU) (aP (plusW (step wdT)) (plusW wdT)) (wem.2.2.2.2.2.1 wfm)))))
       (sumW (sumW (mulW 19 (testEq (minusW wdT) (aP (plusW wdR) (plusW (step wdQ))) ((((((((((((@Rules.mul_rules false ((rae + 1) ^ 2 ^ m) ((rag + 1) ^ count8)).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8) wax
       (@revLe (@RealTerm.le ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8) wax) (Real.exp (raa * rad) * ((rae + 1) ^ 2 ^ m * (rag + 1) ^ count8)) wax (wem.1 (@RealTerm.weaken wax (Real.exp (raa * rad)) weh.1)) wfm))))) (mulW kQ19 (testLT (minusW (step wec)) (aP
       (plusW wdP) (sP 1 (plusW (step web)))) wdp))) (sumW (mulW 704490837766005412639017742034481971199 (testLT (sM kQ5 (minusW wed)) (plusW wea) wdx)) (sumW (mulW 4 (testLT (sM 4 (minusW wdN)) (plusW wdW) (@RealTerm.notLe (raa ^ 2 * rad) wen (@revLe
       (@RealTerm.le (raa ^ 2 * rad) wen) wad (@RealTerm.add weo wep) (@Rules.compareLe false false false 0 2 (raa ^ 2 * rad) (rae * Rules.L false (rag + 1)) wft) (endLT (aP (plusW wet) (sP 2 (plusW (step weB)))) (minusW (step wew)) 26214399 (sumW (sumW (sumW
       (sumW (mulW 24 (testLE (sM 1048576 (minusW wes)) weC ((@Asym.costSpecs wbk 1048576 wbh (@Asym.envelopeRight wbk wbf wbi wdf)).1))) (sumW (mulW 3965930843061137274782870027350687074401431150175191039 (testLT (Pack.zeroM (Pack.Env.mk kQ12 (Pack.up kQ12
       (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12
       (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 1)))))))))))))))))))))))))) weq)) (plusW weE) waD)) (mulW 524287 (testLT (sM 100 (minusW (step weB))) (sP 70 (plusW weE)) waE.2)))) (sumW (mulW
       112589990684262399 (testLT (minusW (step wez)) (plusW wey) wcW)) (sumW (mulW 26214399 (testRev (minusW wev) (plusW wex) wef)) (mulW 26214399 (testRev (sM 2 weF) (plusW wew) wdC.2.1))))) (sumW (sumW (mulW kQ23 (testRev (aM (minusW (step wet)) (minusW
       weE)) (plusW weu) wcY)) (sumW (mulW 26214399 (testEq (minusW (step wes)) (plusW wer) wcZ)) (mulW kQ23 (testRev (minusW (step wer)) (plusW (step wet)) wda)))) (sumW (mulW kQ23 (testRev (sM 8 (minusW (start weq))) (plusW (step wer)) wdb)) (sumW (mulW kQ24
       (testRev (minusW (step weD)) (plusW (start weq)) wdc)) (mulW 26214399 (testEq (minusW weD) (sP 40 weG) wbW.2.1)))))) (sumW (sumW (sumW (mulW 61897001964269000001060863999 (testRev (sM 53 weF) (plusW weB) wde)) (sumW (mulW 26214399 (testRev (minusW (step
       wex)) (plusW (step wew)) wdF)) (mulW 26214399 (testEq (minusW wer) (plusW (step wev)) wcj)))) (sumW (mulW 112589990684262374 (testLE (sM 1048576 (minusW weu)) weC wdg)) (sumW (mulW kQ24 (testLT (sM 65536 (minusW weB)) (aP (plusW (step weD)) weH) wdi))
       (mulW 3280541104106257000055229644799 (testLT (sM 65536 (minusW weA)) (aP weG weH) wbU))))) (sumW (sumW (mulW 26214399 (testLT (sM 65536 (minusW (step wey))) (aP (plusW wez) weH) wdj)) (sumW (mulW 1717986918399 (testLT (sM 65536 (minusW wey)) (aP (plusW
       (step wey)) weH) wdk)) (mulW 26214399 (testRev (aM (minusW wez) (minusW wex)) (plusW (step weu)) wfq)))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW wew) (minusW (step weu))) (plusW (step wex)) wfs)) (mulW 26214399 (testEq (minusW (step wev)) (aP
       (plusW wev) (plusW weD)) wce))) (sumW (mulW 214993541798707658755619530001612799 (testLT (sM kQ5 (minusW weE)) (plusW weA) wdx)) (mulW 26214399 (testEq (minusW wet) (aP (plusW (step wes)) (plusW wes)) (weI.2.2.2.2.2.2.2.2.2.2.1 (weI.1 wfo (endLT
       (Pack.zeroP weK) (minusW (start weJ)) 0 (sumW (testLE weL (plusW (step weM)) waz) (sumW (mulW 63 (testLE weL (plusW weM) waG)) (testLT (aM (minusW (step weM)) (sM 64 (minusW weM))) (plusW (start weJ)) (@Rules.compareLt false false false 64 0 1 (rag + 1)
       waD (endLT (sP kQ5 (plusW weP)) (minusW (start weO)) 24 (sumW (testLT (sM kQ25 (minusW weP)) (sP 25 (plusW (start weO))) (endLT (sP kQ25 (plusW weR)) (sM 25 (minusW weQ)) 0 (sumW (testLT (sM kQ26 (minusW weR)) (sP 25 (plusW (step weQ))) (endLT (sP kQ26
       (plusW weT)) (sM 25 (minusW (step weS))) 0 (sumW (testLT (sM kQ26 (minusW weT)) (sP 25 (plusW weS)) (endLT (sP kQ26 (plusW weV)) (sM 25 (minusW (step weU))) 0 (sumW (mulW 7 (testLT (sM kQ27 (minusW weV)) (sP 25 (plusW weU)) (endLT (sP kQ27 (plusW weX))
       (sM 25 (minusW weW)) 0 (sumW (testLT (sM kQ27 (minusW weX)) (sP 25 (plusW (step weW))) (endLT (sP kQ27 (plusW weZ)) (sM 25 (minusW (step weY))) 0 (sumW (mulW 65535 (testLT (sM kQ28 (minusW weZ)) (sP 25 (plusW weY)) (endLT (sP kQ28 (plusW wfb)) (sM 25
       (minusW (step wfa))) 0 (sumW (mulW 52 (testLT (sM kQ3 (minusW wfb)) (sP 25 (plusW wfa)) wbV)) (mulW 24 (testRev (sM 53 (minusW wfa)) (plusW (step wfa)) wde))) rfl))) (mulW 24 (testLT (sM 65536 (minusW weY)) (aP (plusW (step weY)) (sP 1048576 (plusW
       weZ))) wdi))) rfl)) (mulW 24 (testRev (minusW (step weW)) (plusW weW) wdc))) rfl))) (mulW 24 (testRev (sM 8 (minusW weU)) (plusW (step weU)) wdb))) rfl)) (mulW 24 (testRev (minusW weS) (plusW (step weS)) wda))) rfl)) (mulW 24 (testRev (aM (minusW (step
       weQ)) (minusW weR)) (plusW weQ) wcY))) rfl)) (mulW 6475626427959040175767576 (testLT (Pack.zeroM (Pack.Env.mk kQ13 (Pack.up kQ13 (Pack.up kQ13 1)) weO)) (plusW weP) waD))) rfl))))) rfl)))))))))) rfl))))) (mulW 9 (testLT (sM 4 (minusW (step wdR))) (plusW
       wdW) (@RealTerm.notLe (raa ^ 2 * rad) wfc (@revLe (@RealTerm.le (raa ^ 2 * rad) wfc) wad (@RealTerm.add wdJ wep) (@Rules.compareLe false false false 0 2 (raa ^ 2 * rad) (raa * rad) wft) (endLT (aP (plusW wfe) (sP 2 (plusW wfh))) (minusW wff) 49 (sumW
       (sumW (sumW (mulW kQ18 (testLT (Pack.zeroM (Pack.Env.mk kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 1)))))))))) wfd)) (plusW wfi) waD)) (testLT (sM 100
       (minusW wfh)) (sP 70 (plusW wfi)) waE.2)) (sumW (mulW 49 (testRev (sM 2 (minusW (step wfg))) (plusW (step wfe)) wdC.2.1)) (mulW 49 (testRev (minusW (start wfd)) (plusW wff) wdF)))) (sumW (sumW (mulW 49 (testEq (minusW wfe) (plusW (step wfh)) wej)) (mulW
       49 (testLT (sM 65536 (minusW (step wff))) (aP wfj (sP 1048576 (plusW wfi))) wbU))) (sumW (mulW 49 (testRev (aM (minusW (step wfe)) (minusW wfg)) (plusW (start wfd)) wfs)) (sumW (mulW 49 (testEq (minusW (step wfh)) (aP wfj (plusW wfg)) wfu)) (mulW
       3276799 (testLT (sM kQ5 (minusW wfi)) (plusW (step wff)) wdx)))))) rfl))))))))))) rfl)))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

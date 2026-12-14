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
-- Arithmetic certificate for jetSize. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 483570327845851669908692400
private abbrev kQ1 : ℕ := 5131993944444473209520328
private abbrev kQ2 : ℕ := 7457906006505291836
private abbrev kQ3 : ℕ := 233059562703290368
private abbrev kQ4 : ℕ := 3556206706688
private abbrev kQ5 : ℕ := 122190332010582695215104
private abbrev kQ6 : ℕ := 1864476501626322944
private abbrev kQ7 : ℕ := 41018483035779105068
private abbrev kQ8 : ℕ := 18446744073709551616
private abbrev kQ9 : ℕ := 1282998486111118302380057
private abbrev kQ10 : ℕ := 1282998486111118302380032
private abbrev kQ11 : ℕ := 672046826058204826304512
private abbrev kQ12 : ℕ := 10254620758944776192
private abbrev kQ13 : ℕ := 801272036522109799547076226836976873929627528015307371100902400
private abbrev kQ14 : ℕ := 17965140388557619199
private abbrev kQ15 : ℕ := 18837815048072194110259199
private abbrev kQ16 : ℕ := 150702520384577552882073599
private abbrev kQ17 : ℕ := 4182835199
private abbrev kQ18 : ℕ := 2170618320
private abbrev kQ19 : ℕ := 1455501378520449377738075882033013360440899799555429881584800
private abbrev kQ20 : ℕ := 25904350386243531658232008
private abbrev kQ21 : ℕ := 6476087596560882914557977
private abbrev kQ22 : ℕ := 6476087596560882914557952
private abbrev kQ23 : ℕ := 809510949570110364319744
private abbrev kQ24 : ℕ := 12352156823274389504
private abbrev kQ25 : ℕ := 259911243730854750391665691610191007752227268983535304707900
private abbrev kQ26 : ℕ := 1934281311383406679634760800
private abbrev kQ27 : ℕ := 488761328042330780860436
private abbrev kQ28 : ℕ := 967140655691703339817380800
private abbrev kQ29 : ℕ := 10154976884762885068082407628
private abbrev kQ30 : ℕ := 15863723372244549113750424457584277478031118704731750400
private abbrev kQ31 : ℕ := 519782828153278889401740860595118685386439456865617497310800
private abbrev kQ32 : ℕ := 15863723372244552636210190950131452491480846273341030500
private abbrev kQ33 : ℕ := 389866865596282125587501650701778142148339678090600972290400
private abbrev kQ34 : ℕ := 2767011611056432742399
private abbrev kQ35 : ℕ := 2901421967075110019294822399
private abbrev kQ36 : ℕ := 23211375736600880154358579199
private abbrev kQ37 : ℕ := 644245094399
private abbrev kQ38 : ℕ := 1934281311383406679634762000
private abbrev kQ39 : ℕ := 77973373119256425117500330140355628429667935618120210186720
private abbrev kQ40 : ℕ := 553402322211286548479
private abbrev kQ41 : ℕ := 580284393415022003858964479
private abbrev kQ42 : ℕ := 4642275147320176030871715839
private abbrev kQ43 : ℕ := 128849018879
private abbrev kQ44 : ℕ := 51982248746170950078333553426903752286445290412080134881520
private abbrev kQ45 : ℕ := 368934881474191032319
private abbrev kQ46 : ℕ := 386856262276681335905976319
private abbrev kQ47 : ℕ := 3094850098213450687247810559
private abbrev kQ48 : ℕ := 85899345919
private abbrev kQ49 : ℕ := 25991124373085475039166776713451876143222645206040070062380
private abbrev kQ50 : ℕ := 4714810696497053781609681700
private abbrev kQ51 : ℕ := 483570327845851669908690200
private abbrev kQ52 : ℕ := 1088033237653166257294547100
private abbrev kQ53 : ℕ := 5718039430217118386340372799752098989274548461189192482713600
private abbrev kQ54 : ℕ := 5718039430217118386340327138280228384137127468629472103532800
private abbrev kQ55 : ℕ := 134370963624192316565934917550160
private abbrev kQ56 : ℕ := 429503283199
private abbrev kQ57 : ℕ := 1844674407370955161599
private abbrev kQ58 : ℕ := 1934281311383406679529881599
private abbrev kQ59 : ℕ := 15474250491067253436239052799
private abbrev kQ60 : ℕ := 429496729599
private abbrev kQ61 : ℕ := 112589990684262399
private abbrev kQ62 : ℕ := 118059162071741104127999
private abbrev kQ63 : ℕ := 944473296573928833023999
private abbrev kQ64 : ℕ := 1717986918399
private abbrev kQ65 : ℕ := 3965930843061138155397653194162451487537913413996380159
private abbrev kQ66 : ℕ := 118059162071741130342399
private abbrev kQ67 : ℕ := 944473296573929042739199
private abbrev kQ68 : ℕ := 61897001964269013744956211199
private abbrev kQ69 : ℕ := 3280541104106257728482705407974
private abbrev kQ70 : ℕ := 214993541798707706493842581617049599
private abbrev kQ71 : ℕ := 10330165422278280478719
private abbrev kQ72 : ℕ := 10831963537830870231254302719
private abbrev kQ73 : ℕ := 86655708302646961850034421759
private abbrev kQ74 : ℕ := 2405179064319
private abbrev kQ75 : ℕ := 858927923199
private abbrev kQ76 : ℕ := 3689067339765199667199
private abbrev kQ77 : ℕ := 3868267474861634006233907199
private abbrev kQ78 : ℕ := 30946139798893072049871257599
private abbrev kQ79 : ℕ := 184467440737095516159
private abbrev kQ80 : ℕ := 193428131138340667952988159
private abbrev kQ81 : ℕ := 1547425049106725343623905279
private abbrev kQ82 : ℕ := 42949672959
private abbrev kQ83 : ℕ := 9448914943999
private abbrev kQ84 : ℕ := 40582780667165671423999
private abbrev kQ85 : ℕ := 42554129820853911079092223999
private abbrev kQ86 : ℕ := 340433038566831288632737791999
private abbrev kQ87 : ℕ := 22310619615515855331835103936511199
private abbrev kQ88 : ℕ := 619244089769983999

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_jetSize
    (A : ℝ)
    (hA : 1 ≤ A)
    (z : ℕ)
    (m : ℕ)
    (evt843 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))))) 3 (rc m))
    (evt1181 : Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) 3 (rc z)) :
    0 < (rc (2 ^ m)) * (2 ^ 2 ^ m * (((rc (z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m)) + 1) ^ 2 ^ m * ((rc (8 * z ^ 53)) + 1) ^ (z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m)) * A ^ 2 ^ m) ∧ (rc (2 ^ m)) * (2 ^ 2 ^ m * (((rc (z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m)) + 1) ^ 2 ^ m * ((rc (8 * z ^ 53)) + 1) ^ (z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m)) * A ^ 2 ^ m) ≤ Real.exp ((rc z) * (rc (m * 2 ^ m))) := by
  exact (
    let count0 : ℕ := z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m;
    let count7 : ℕ := z ^ 44 * 2 ^ m;
    let count8 : ℕ := z ^ 40 * 2 ^ m;
    let raa := (rc (2 ^ m));
    let rab := (rc (8 * z ^ 53));
    let rac := (rc z);
    let rad := (rc count0);
    let rae := (rc m);
    let raf := (rc (z ^ 40));
    let rag := (rc 2);
    let rah := (rc (z ^ 44));
    let rai := (rc (z ^ 53));
    let raj := (rc count8);
    let rak := (rc (m * 2 ^ m));
    let ral := (rc count7);
    let ram := (rc 8);
    let waa := @Pack.Slots.nil 4;
    let wab := stack ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0) waa;
    let wac := Pack.Env.mk 4 (Pack.up 4 1) wab;
    let wad := @RealTerm.zero;
    let wae := @RealTerm.lt wad (2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0));
    let waf := @RealTerm.lt wad ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m));
    let wag := @Rules.one_rule;
    let wah := @chainSW wad 1 A wag hA;
    let wai := @Rules.nat_pow 2 m;
    let waj := @Pack.Slots.nil 12;
    let wak := stack (rad) (stack (rad + 1) (stack 1 waj));
    let wal := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wak;
    let wam := Pack.zeroP wal;
    let wan := step (start wak);
    let wao := Pack.zeroM wal;
    let wap := plusW (start wak);
    let waq := plusW (step wan);
    let war := @Rules.add_rule (rad) 1;
    let was := testRev (aM (minusW (start wak)) (minusW (step wan))) (plusW wan) war;
    let wat := endLT wam (minusW wan) 0 (sumW (testLE wao wap ((@Rules.nat_rules count0).1)) (sumW (testLT wao waq wag) was)) rfl;
    let wau := stack (rab) (stack (rab + 1) (stack 1 waj));
    let wav := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wau;
    let waw := Pack.zeroP wav;
    let wax := step (start wau);
    let way := Pack.zeroM wav;
    let waz := plusW (start wau);
    let waA := @Rules.nat_rules (8 * z ^ 53);
    let waB := plusW (step wax);
    let waC := @Rules.add_rule (rab) 1;
    let waD := testRev (aM (minusW (start wau)) (minusW (step wax))) (plusW wax) waC;
    let waE := endLT waw (minusW wax) 0 (sumW (testLE way waz waA.1) (sumW (testLT way waB wag) waD)) rfl;
    let waF := @Rules.L false (rae);
    let waG := @Rules.L false (rad + 1);
    let waH := @Rules.L false waG;
    let waI := @Rules.L false (rac);
    let waJ := @Rules.L false waI;
    let waK := @Rules.L false (raa * Rules.L false (rad + 1));
    let waL := @Rules.L false (rac * rak);
    let waM := @Rules.L false (rae * raa);
    let waN := @Rules.L false (raa);
    let waO := @Rules.L false (rac * (rae * raa));
    let waP := @Rules.L false 2;
    let waQ := stack waF (stack waH (stack waJ (stack waK (stack waL (stack waI (stack waM (stack waN (stack waO (stack waP (stack 1 (@Pack.Slots.nil kQ0)))))))))));
    let waR := step (start waQ);
    let waS := step (step waR);
    let waT := step (step waS);
    let waU := step (step waT);
    let waV := step (step waU);
    let waW := aP (plusW (start waQ)) (sP 8 (plusW waV));
    let waX := @Rules.L false 1;
    let waY := stack waP (stack waX (@Pack.Slots.nil 264));
    let waZ := stack waG waY;
    let wba := Pack.Env.mk 264 (Pack.up 264 (Pack.up 264 (Pack.up 264 1))) waZ;
    let wbb := Pack.zeroM wba;
    let wbc := step (start waZ);
    let wbd := @Rules.log_one_rule false;
    let wbe := @RealTerm.eqGe waX wad wbd;
    let wbf := stack waP (stack 1 (@Pack.Slots.nil 676));
    let wbg := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wbf;
    let wbh := step (start wbf);
    let wbi := @Rules.log_two_false;
    let wbj := endLT (Pack.zeroP wbg) (minusW (start wbf)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wbg) (plusW wbh) (@RealTerm.weaken wad 1 wag))) (testLT (sM 69 (minusW wbh)) (sP 100 (plusW (start wbf))) wbi.1)) rfl;
    let wbk := @RealTerm.weaken wad waP wbj;
    let wbl := stack (rad + 1) (stack 1 (@Pack.Slots.nil kQ1));
    let wbm := step (start wbl);
    let wbn := start (stack (rad) (stack (rad + 1) (stack 1 (@Pack.Slots.nil 5131993944444473209520428))));
    let wbo := step (step wbn);
    let wbp := start (stack (rad) (stack (ral) (stack (raj) (stack 1 (@Pack.Slots.nil 25659969722222366047602140)))));
    let wbq := step (step wbp);
    let wbr := minusW (step wbq);
    let wbs := start (stack (raf * raa) (stack (raj) (stack 1 (@Pack.Slots.nil 488761328042330780860456))));
    let wbt := step (step wbs);
    let wbu := @Rules.L false (raf * raa);
    let wbv := start (stack wbu (stack (raf * raa) (stack 1 (@Pack.Slots.nil 488761328042330803142676))));
    let wbw := step (step wbv);
    let wbx := @Rules.L false (rag ^ m * rac ^ 40);
    let wby := start (stack wbu (stack wbx (stack 1 (@Pack.Slots.nil 7457906006505291816))));
    let wbz := step (step wby);
    let wbA := @Rules.L false (rag ^ m);
    let wbB := @Rules.L false (rac ^ 40);
    let wbC := stack wbx (stack wbA (stack wbB (stack 1 (@Pack.Slots.nil kQ2))));
    let wbD := step (start wbC);
    let wbE := step (step wbD);
    let wbF := @Rules.mul_rules false (rae) (@Rules.L false (rag));
    let wbG := @Asym.costOf 1048576 1;
    let wbH := @Rules.L false waP;
    let wbI := @Asym.costOf 1048576 wbH;
    let wbJ := @Asym.envelope wbG wbI;
    let wbK := @Rules.L false A;
    let wbL := @Rules.L false wbK;
    let wbM := @Asym.costOf 1048576 wbL;
    let wbN := @Rules.Scale.K false 8 1;
    let wbO := @Asym.costOf 1048576 wbN;
    let wbP := @Asym.envelope wbM wbO;
    let wbQ := @Asym.envelope wbJ wbP;
    let wbR := @Asym.costOf 1048576 wbQ;
    let wbS := @Asym.costOf 1048576 (rab + 1);
    let wbT := @Rules.L false (rab + 1);
    let wbU := @Rules.L false wbT;
    let wbV := @Asym.costOf 1048576 wbU;
    let wbW := @Asym.envelope wbS wbV;
    let wbX := @Asym.envelope wbR wbW;
    let wbY := @Pack.Slots.nil 4194308;
    let wbZ := stack wbX (stack wbQ wbY);
    let wca := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbZ;
    let wcb := step (start wbZ);
    let wcc := stack wbQ (stack 1 wbY);
    let wcd := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wcc;
    let wce := step (start wcc);
    let wcf := @RealTerm.reflex wbQ;
    let wcg := @Asym.envelopeLeft wbQ wbJ wbP wcf;
    let wch := endLT (Pack.zeroP wcd) (minusW (start wcc)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wcd) (plusW wce) wag)) (testLE (sM 1048576 (minusW wce)) (plusW (start wcc)) ((@Asym.costSpecs wbQ 1048576 1 (@Asym.envelopeLeft wbQ wbG wbI wcg)).1))) rfl;
    let wci := @RealTerm.reflex wbX;
    let wcj := @RealTerm.weaken wad wbX (endLT (Pack.zeroP wca) (minusW (start wbZ)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wca) (plusW wcb) wch)) (testLE (sM 1048576 (minusW wcb)) (plusW (start wbZ)) ((@Asym.costSpecs wbX 1048576 wbQ (@Asym.envelopeLeft
       wbX wbR wbW wci)).1))) rfl);
    let wck := @chainWS wad wbX (rae) wcj (@Asym.wideHead false wbX 3 (rae) (id evt843));
    let wcl := wbF.1 wck wbj;
    let wcm := (@Rules.pow_rules false (rag) m).2;
    let wcn := @chainSW wad (rae * Rules.L false rag) wbA wcl (@RealTerm.eqGe wbA (rae * Rules.L false rag) wcm.2.1);
    let wco := start (stack waI (stack wbB (stack 1 (@Pack.Slots.nil 37289530032526462980))));
    let wcp := step (step wco);
    let wcq := start (stack waJ (stack waI (stack 1 (@Pack.Slots.nil 932238250924572772))));
    let wcr := step (step wcq);
    let wcs := @Rules.L false waJ;
    let wct := start (stack wcs (stack waJ (stack 1 (@Pack.Slots.nil 14224938238052))));
    let wcu := step (step wct);
    let wcv := start (stack wcs (stack wbQ (stack 1 (@Pack.Slots.nil 217055432))));
    let wcw := step (step wcv);
    let wcx := start (stack wbQ (stack wbN (stack 1 (@Pack.Slots.nil 1287651728))));
    let wcy := step (step wcx);
    let wcz := @Rules.Scale.K false 2 1;
    let wcA := start (stack wcz (stack wbN (stack 1 (@Pack.Slots.nil 2428))));
    let wcB := step (step wcA);
    let wcC := start (stack wcz (stack waP (stack 1 (@Pack.Slots.nil 1076))));
    let wcD := step (step wcC);
    let wcE := @Rules.Scale.K2 false;
    let wcF := @Rules.Scale.Kpower false 8 3 2 rfl;
    let wcG := @Asym.envelopeRight wbQ wbJ wbP wcf;
    let wcH := @Asym.wideTail false wbQ 2 (rac) (id evt1181);
    let wcI := @Asym.wideTail false wbQ 1 waI wcH;
    let wcJ := endLT (sP 54263808 (plusW wcw)) (sM 25 (minusW wcv)) 0 (sumW (testLT (sM 54263808 (minusW wcw)) (sP 25 (plusW (step wcv))) (endLT (sP 54263808 (plusW wcy)) (sM 25 (minusW wcx)) 3 (sumW (mulW 1048575 (testLT (sM 207 (minusW wcy)) (sP 100 (plusW
       (step wcx))) (endLT (sP 207 (plusW wcB)) (sM 100 (minusW (step wcA))) 0 (sumW (mulW 2 (testLT (sM 69 (minusW wcB)) (sP 100 (plusW wcA)) (endLT (sP 69 (plusW wcD)) (sM 100 (minusW wcC)) 0 (sumW (testLT (sM 69 (minusW wcD)) (sP 100 (plusW (step wcC)))
       wbi.1) (mulW 99 (testRev (minusW (step wcC)) (plusW wcC) wcE))) rfl))) (mulW 99 (testRev (sM 3 (minusW wcA)) (plusW (step wcA)) wcF))) rfl))) (mulW 99 (testLE (sM 1048576 (minusW (step wcx))) (plusW wcx) ((@Asym.costSpecs wbQ 1048576 wbN
       (@Asym.envelopeRight wbQ wbM wbO wcG)).1)))) rfl)) (mulW 24 (testLT (minusW (step wcv)) (plusW wcv) (@Asym.wideHead false wbQ 0 wcs (@Asym.wideTail false wbQ 0 waJ wcI))))) rfl;
    let wcK := @RealTerm.weaken wad wbQ wch;
    let wcL := @chainWS wad wbQ waJ wcK (@Asym.wideHead false wbQ 1 waJ wcI);
    let wcM := @Asym.wideHead false wbQ 2 waI wcH;
    let wcN := @chainWS wad wbQ waI wcK wcM;
    let wcO := ((@Rules.log_rules false waI).2).1 (@RealTerm.weaken wad waI wcN);
    let wcP := endLT (sP kQ3 (plusW wcr)) (sM 25 (minusW (step wcq))) 0 (sumW (mulW 65535 (testLT (sM kQ4 (minusW wcr)) (sP 25 (plusW wcq)) (endLT (sP kQ4 (plusW wcu)) (sM 25 (minusW (step wct))) 0 (sumW (mulW 65535 (testLT (sM 54263808 (minusW wcu)) (sP 25
       (plusW wct)) wcJ)) (mulW 24 (testLT (sM 65536 (minusW wct)) (aP (plusW (step wct)) (sP 1048576 (plusW wcu))) (((@Rules.log_rules false waJ).2).1 (@RealTerm.weaken wad waJ wcL))))) rfl))) (mulW 24 (testLT (sM 65536 (minusW wcq)) (aP (plusW (step wcq))
       (sP 1048576 (plusW wcr))) wcO))) rfl;
    let wcQ := (@Rules.npowLit false (rac) 40 rfl).2;
    let wcR := @Rules.mul_rules false (rag ^ m) (rac ^ 40);
    let wcS := stack 2 (stack 1 waj);
    let wcT := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wcS;
    let wcU := step (start wcS);
    let wcV := endLT (Pack.zeroP wcT) (minusW (start wcS)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wcT) (plusW wcU) wag)) (testRev (sM 2 (minusW wcU)) (plusW (start wcS)) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2)))) rfl;
    let wcW := @chainWS wad wbQ (rac) wcK (@Asym.wideHead false wbQ 3 (rac) (id evt1181));
    let wcX := wcQ.1 wcW;
    let wcY := wcR.2.2.2.2.2.2.2.2.2.2.1 (wcR.1 (wcm.1 wcV) wcX);
    let wcZ := @Monomial.Proof.single (rag ^ m);
    let wda := @Monomial.Proof.single (raf);
    let wdb := @Monomial.Proof.left (raf * 1);
    let wdc := @Monomial.Proof.right (raf * 1);
    let wdd := @Rules.nat_pow z 40;
    let wde := @Rules.compareEq false (raf * raa) (rag ^ m * rac ^ 40) (@eqComp (raf * raa) (raf * rag ^ m) (rag ^ m * rac ^ 40) (@eqFlip (raf * rag ^ m) (raf * raa) (@eqFlip (raf * raa) (raf * rag ^ m) (@Monomial.Proof.dist (raf) (raa) (rag ^ m) (raf * raa)
       (raf * rag ^ m) (@Monomial.Proof.rfl' (raf * raa)) (@Monomial.Proof.rfl' (raf * rag ^ m)) wai))) (@Monomial.Proof.dist (rag ^ m) (raf) (rac ^ 40) (raf * rag ^ m) (rag ^ m * rac ^ 40) (@Monomial.Proof.join (rag ^ m * raf) (raf * rag ^ m) (rag ^ m * (raf
       * 1)) (@Monomial.Proof.merge (rag ^ m) (raf) (rag ^ m * 1) (raf * 1) (rag ^ m * (raf * 1)) wcZ wda (@Monomial.Proof.takeL (rag ^ m) 1 (raf * 1) (raf * 1) wdb)) (@Monomial.Proof.merge (raf) (rag ^ m) (raf * 1) (rag ^ m * 1) (rag ^ m * (raf * 1)) wda wcZ
       (@Monomial.Proof.takeR (rag ^ m) (raf * 1) 1 (raf * 1) wdc))) (@Monomial.Proof.rfl' (rag ^ m * rac ^ 40)) wdd));
    let wdf := @Rules.nat_mul (z ^ 40) (2 ^ m);
    let wdg := endLT (sP kQ5 (plusW wbt)) (sM 5 (minusW (step wbs))) 0 (sumW (testLT (sM kQ5 (minusW wbt)) (sP 5 (plusW wbs)) (endLT (sP kQ5 (plusW wbw)) (sM 5 (minusW (step wbv))) 0 (sumW (mulW 65535 (testLT (sM kQ6 (minusW wbw)) (sP 5 (plusW wbv)) (endLT (sP
       kQ6 (plusW wbz)) (sM 5 (minusW wby)) 0 (sumW (testLT (sM kQ6 (minusW wbz)) (sP 5 (plusW (step wby))) (endLT (sP kQ6 (plusW wbE)) (sM 5 (minusW (start wbC))) 0 (sumW (mulW 4 (testLT (Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2
       (Pack.up kQ2 1)))) wbC)) (plusW wbD) wcn)) (sumW (testLT (sM kQ6 (minusW wbE)) (sP 5 (plusW (step wbD))) (endLT (sP kQ6 (plusW wcp)) (sM 5 (minusW (step wco))) 4 (sumW (mulW 39 (testLT (sM kQ3 (minusW wcp)) (sP 25 (plusW wco)) wcP)) (mulW 24 (testRev
       (sM 40 (minusW wco)) (plusW (step wco)) wcQ.2.1))) rfl)) (mulW 4 (testRev (aM (minusW wbD) (minusW (step wbD))) (plusW (start wbC)) wcY)))) rfl)) (mulW 4 (testRev (minusW (step wby)) (plusW wby) wde))) rfl))) (mulW 4 (testLT (sM 65536 (minusW wbv)) (aP
       (plusW (step wbv)) (sP 1048576 (plusW wbw))) (((@Rules.log_rules false (raf * raa)).2).1 (@chainWW wad (raj) (raf * raa) ((@Rules.nat_rules count8).1) (@RealTerm.eqLe (raj) (raf * raa) wdf)))))) rfl)) (mulW 4 (testRev (minusW wbs) (plusW (step wbs))
       wdf))) rfl;
    let wdh := start (stack (rah * raa) (stack (ral) (stack 1 (@Pack.Slots.nil 2688187304232819305218248))));
    let wdi := step (step wdh);
    let wdj := @Rules.L false (rah * raa);
    let wdk := start (stack wdj (stack (rah * raa) (stack 1 (@Pack.Slots.nil 2688187304232819416629348))));
    let wdl := step (step wdk);
    let wdm := @Rules.L false (rag ^ m * rac ^ 44);
    let wdn := start (stack wdj (stack wdm (stack 1 (@Pack.Slots.nil 41018483035779104968))));
    let wdo := step (step wdn);
    let wdp := @Rules.L false (rac ^ 44);
    let wdq := stack wdm (stack wdp (stack wbA (stack 1 (@Pack.Slots.nil kQ7))));
    let wdr := step (start wdq);
    let wds := step (step wdr);
    let wdt := start (stack waI (stack wdp (stack 1 (@Pack.Slots.nil 41018483035779109268))));
    let wdu := step (step wdt);
    let wdv := (@Rules.npowLit false (rac) 44 rfl).2;
    let wdw := @Rules.mul_rules false (rag ^ m) (rac ^ 44);
    let wdx := wdv.1 wcW;
    let wdy := wdw.2.2.2.2.2.2.2.2.2.2.1 (wdw.1 (wcm.1 wcV) wdx);
    let wdz := @Monomial.Proof.single (rah);
    let wdA := @Rules.nat_pow z 44;
    let wdB := @Rules.compareEq false (rah * raa) (rag ^ m * rac ^ 44) (@eqComp (rah * raa) (rah * rag ^ m) (rag ^ m * rac ^ 44) (@eqFlip (rah * rag ^ m) (rah * raa) (@eqFlip (rah * raa) (rah * rag ^ m) (@Monomial.Proof.dist (rah) (raa) (rag ^ m) (rah * raa)
       (rah * rag ^ m) (@Monomial.Proof.rfl' (rah * raa)) (@Monomial.Proof.rfl' (rah * rag ^ m)) wai))) (@Monomial.Proof.dist (rag ^ m) (rah) (rac ^ 44) (rah * rag ^ m) (rag ^ m * rac ^ 44) (@Monomial.Proof.join (rag ^ m * rah) (rah * rag ^ m) (rag ^ m * (rah
       * 1)) (@Monomial.Proof.merge (rag ^ m) (rah) (rag ^ m * 1) (rah * 1) (rag ^ m * (rah * 1)) wcZ wdz (@Monomial.Proof.takeL (rag ^ m) 1 (rah * 1) (rah * 1) (@Monomial.Proof.left (rah * 1)))) (@Monomial.Proof.merge (rah) (rag ^ m) (rah * 1) (rag ^ m * 1)
       (rag ^ m * (rah * 1)) wdz wcZ (@Monomial.Proof.takeR (rag ^ m) (rah * 1) 1 (rah * 1) (@Monomial.Proof.right (rah * 1))))) (@Monomial.Proof.rfl' (rag ^ m * rac ^ 44)) wdA));
    let wdC := (@Rules.nat_rules count7).1;
    let wdD := @Rules.nat_mul (z ^ 44) (2 ^ m);
    let wdE := @Rules.nat_add count8 count7;
    let wdF := endLT (Pack.zeroP wba) (minusW (start waZ)) 0 (sumW (testLE wbb (plusW (step wbc)) wbe) (sumW (mulW 63 (testLE wbb (plusW wbc) wbk)) (testLT (aM (minusW (step wbc)) (sM 64 (minusW wbc))) (plusW (start waZ)) (@Rules.compareLt false false false 64
       0 1 (rad + 1) wag (endLT (sP kQ8 (plusW wbm)) (minusW (start wbl)) 24 (sumW (testLT (sM kQ9 (minusW wbm)) (sP 25 (plusW (start wbl))) (endLT (sP kQ9 (plusW wbo)) (sM 25 (minusW (step wbn))) 0 (sumW (testLT (sM kQ10 (minusW wbo)) (sP 25 (plusW wbn))
       (endLT (sP kQ10 (plusW (step wbq))) (sM 25 (minusW wbp)) 4 (sumW (mulW 24 (testLT (sM kQ5 wbr) (sP 5 (plusW wbq)) wdg)) (sumW (mulW 4 (testLT (sM kQ11 wbr) (sP 25 (plusW (step wbp))) (endLT (sP kQ11 (plusW wdi)) (sM 25 (minusW (step wdh))) 0 (sumW
       (testLT (sM kQ11 (minusW wdi)) (sP 25 (plusW wdh)) (endLT (sP kQ11 (plusW wdl)) (sM 25 (minusW (step wdk))) 0 (sumW (mulW 65535 (testLT (sM kQ12 (minusW wdl)) (sP 25 (plusW wdk)) (endLT (sP kQ12 (plusW wdo)) (sM 25 (minusW wdn)) 0 (sumW (testLT (sM kQ12
       (minusW wdo)) (sP 25 (plusW (step wdn))) (endLT (sP kQ12 (plusW wds)) (sM 25 (minusW (start wdq))) 0 (sumW (mulW 24 (testLT (Pack.zeroM (Pack.Env.mk kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 (Pack.up kQ7 1)))) wdq)) (plusW (step wdr)) wcn)) (sumW
       (testLT (sM kQ12 (minusW wds)) (sP 25 (plusW wdr)) (endLT (sP kQ12 (plusW wdu)) (sM 25 (minusW (step wdt))) 0 (sumW (mulW 43 (testLT (sM kQ3 (minusW wdu)) (sP 25 (plusW wdt)) wcP)) (mulW 24 (testRev (sM 44 (minusW wdt)) (plusW (step wdt)) wdv.2.1)))
       rfl)) (mulW 24 (testRev (aM (minusW (step wdr)) (minusW wdr)) (plusW (start wdq)) wdy)))) rfl)) (mulW 24 (testRev (minusW (step wdn)) (plusW wdn) wdB))) rfl))) (mulW 24 (testLT (sM 65536 (minusW wdk)) (aP (plusW (step wdk)) (sP 1048576 (plusW wdl)))
       (((@Rules.log_rules false (rah * raa)).2).1 (@chainWW wad (ral) (rah * raa) wdC (@RealTerm.eqLe (ral) (rah * raa) wdD)))))) rfl)) (mulW 24 (testRev (minusW wdh) (plusW (step wdh)) wdD))) rfl))) (mulW 124 (testRev (aM (minusW wbq) (minusW (step wbp)))
       (plusW wbp) wdE)))) rfl)) (mulW 24 (testRev (aM (minusW wbn) (minusW wbo)) (plusW (step wbn)) war))) rfl)) (mulW 1282537317509275563589656 (testLT (Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1 1)) wbl)) (plusW wbm) wag))) rfl))))) rfl;
    let wdG := @Rules.L false waF;
    let wdH := @Rules.L false wdG;
    let wdI := stack (rab) (stack waH (stack waK (stack waG (stack wdm (stack (rab + 1) (stack waM (stack waO (stack (rae * Rules.L false rag) (stack wbA (stack waL (stack waN (stack wdp (stack wdH (stack wdG (stack (rac ^ 44) (stack waF (stack (rac ^ 40)
       (stack (rac ^ 53) (stack (rae) (stack wbX (stack wdj (stack waJ (stack waI (stack (rac) (stack (rai) (stack waP (stack (ram * rai) (stack 1 (@Pack.Slots.nil kQ13)))))))))))))))))))))))))))));
    let wdJ := step (start wdI);
    let wdK := step (step wdJ);
    let wdL := step (step wdK);
    let wdM := step (step wdL);
    let wdN := step (step wdM);
    let wdO := step (step wdN);
    let wdP := step (step wdO);
    let wdQ := step (step wdP);
    let wdR := step (step wdQ);
    let wdS := step (step wdR);
    let wdT := sM 256 (minusW wdS);
    let wdU := step (step wdS);
    let wdV := step (step wdU);
    let wdW := step (step wdV);
    let wdX := step (step wdW);
    let wdY := plusW (step wdX);
    let wdZ := @Asym.wideTail false wbX 2 (rae) (id evt843);
    let wea := @Asym.wideTail false wbX 1 waF wdZ;
    let web := @Asym.wideHead false wbX 0 wdH (@Asym.wideTail false wbX 0 wdG wea);
    let wec := minusW (step wdX);
    let wed := @Rules.nat_mul 8 (z ^ 53);
    let wee := @Rules.Scale.left (ram) (rai) false 8 1 (@Rules.Scale.nat 8);
    let wef := @Rules.Scale.linear (ram * rai) (rai) false 8 0 wee;
    let weg := @Rules.nat_pow z 53;
    let weh := @Monomial.Proof.dist (rac) (rak) (rae * raa) (rac * rak) (rac * (rae * raa)) (@Monomial.Proof.rfl' (rac * rak)) (@Monomial.Proof.rfl' (rac * (rae * raa))) (@Rules.nat_mul m (2 ^ m));
    let wei := @Rules.compareEq false (rac * rak) (rac * (rae * raa)) weh;
    let wej := @Asym.envelopeRight wbX wbR wbW wci;
    let wek := (@Asym.costSpecs wbX 1048576 (rab + 1) (@Asym.envelopeLeft wbX wbS wbV wej)).1;
    let wel := sP 1048576 wdY;
    let wem := @Rules.nat_rules z;
    let wen := sumW (sumW (sumW (mulW 200318009130527449702158802236560840332682630043580735944577279 (testLT (Pack.zeroM (Pack.Env.mk kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up
       kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up
       kQ13 (Pack.up kQ13 (Pack.up kQ13 1))))))))))))))))))))))))))))) wdI)) wdY wag)) (sumW (mulW 125485695 (testLT (sM 100 (minusW (step wdW))) (sP 70 wdY) wbi.2)) (mulW kQ14 (testLT (minusW (step wdS)) (plusW wdP) web)))) (sumW (sumW (mulW 63999 (testEq
       (minusW wdN) (plusW (step wdM)) wcm.2.1)) (mulW kQ15 (testRev (aM (minusW (start wdI)) wec) (plusW wdL) waC))) (sumW (mulW kQ15 (testRev (minusW wdX) (plusW (start wdI)) wed)) (mulW kQ15 (testRev (sM 8 (minusW wdW)) (plusW wdX) wef))))) (sumW (sumW
       (mulW kQ16 (testRev (minusW (step wdR)) (plusW wdW) weg)) (sumW (mulW 63999 (testEq (minusW (step wdO)) (sP 44 (plusW wdV)) wdv.2.1)) (mulW kQ17 (testRev (minusW wdM) (plusW (step wdN)) wei)))) (sumW (sumW (mulW 63999 (testEq (minusW wdU) (plusW (step
       wdK)) wdB)) (mulW kQ14 (testLE (sM 1048576 (minusW wdL)) (plusW (step wdS)) wek))) (sumW (mulW 2528368736236460673453971315097599 (testLT (sM 65536 (minusW wdV)) (aP (plusW (step wdV)) wel) (((@Rules.log_rules false (rac)).2).1 wem.1))) (mulW
       165699173497992686695479464110416332799 (testLT (sM 65536 (minusW (step wdU))) (aP (plusW wdV) wel) wcO)))));
    let weo := ((@Rules.log_rules false waF).2).1 (@RealTerm.weaken wad waF (@chainWS wad wbX waF wcj (@Asym.wideHead false wbX 2 waF wdZ)));
    let wep := ((@Rules.log_rules false wdG).2).1 (@RealTerm.weaken wad wdG (@chainWS wad wbX wdG wcj (@Asym.wideHead false wbX 1 wdG wea)));
    let weq := @Rules.mul_rules false (rae) (raa);
    let wer := @RealTerm.le (raa) wad;
    let wes := (((((@Rules.mul_rules false (raa) ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))).2).2).2).2).2;
    let wet := @RealTerm.le ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m)) wad;
    let weu := (@Rules.nat_rules (2 ^ m)).1;
    let wev := @Rules.exp_false (rac * rak);
    let wew := @Rules.mul_rules false (rac) (rae * raa);
    let wex := @RealTerm.scale kQ8 1;
    let wey := stack wcs (stack waP (stack waX (stack 1 (@Pack.Slots.nil kQ18))));
    let wez := step (start wey);
    let weA := Pack.Env.mk kQ18 (Pack.up kQ18 (Pack.up kQ18 (Pack.up kQ18 (Pack.up kQ18 1)))) wey;
    let weB := step (step wez);
    let weC := start (stack waP (stack 1 (@Pack.Slots.nil 680)));
    let weD := endLT (sP 10 (plusW weC)) (sM 7 (minusW (step weC))) 9 (testLT (sM 100 (minusW weC)) (sP 70 (plusW (step weC))) wbi.2) rfl;
    let weE := @RealTerm.notLe waJ wex (@revLe (@RealTerm.le waJ wex) wcs (@RealTerm.add waX (@RealTerm.scale 64 waP)) (@Rules.compareLe false false false 0 64 waJ 1 wcL) (endLT (aP (plusW (step wez)) (sP 64 (plusW wez))) (minusW (start wey)) 249 (sumW (sumW
       (mulW 249 (testLE (minusW (step wez)) (Pack.zeroP weA) (@RealTerm.eqLe waX wad wbd))) (mulW 1599 (testLT (sM 10 (minusW wez)) (sP 7 (plusW weB)) weD))) (sumW (mulW 9 (testLT (sM 54263808 (minusW weB)) (sP 25 (plusW (start wey))) wcJ)) (mulW 542626879
       (testLT (Pack.zeroM weA) (plusW weB) wag)))) rfl));
    let weF := ((@Rules.log_rules false waG).2).1 (@RealTerm.weaken wad waG wdF);
    let weG := @Rules.mul_rules false (raa) waG;
    let weH := @RealTerm.scale 10 waP;
    let weI := @RealTerm.scale 7 1;
    let weJ := @Monomial.Proof.single (rae);
    let weK := @Monomial.Proof.single waP;
    let weL := @Monomial.Proof.right (rae * 1);
    let weM := @Monomial.Proof.merge (rae) waP (rae * 1) (Rules.L false 2 * 1) (Rules.L false 2 * (rae * 1)) weJ weK (@Monomial.Proof.takeR waP (rae * 1) 1 (rae * 1) weL);
    let weN := @Monomial.Proof.rfl' 1;
    let weO := @Monomial.Proof.join (rae * 1) (rae) (rae * 1) (@Monomial.Proof.merge (rae) 1 (rae * 1) 1 (rae * 1) weJ weN weL) weJ;
    let weP := mulW 6399 (testLT (sM 10 (minusW (step wdM))) (sP 7 (plusW wdS)) (@Project.posLt (rae) weH weI (@RealTerm.scale 10 (rae * Rules.L false rag)) (@RealTerm.scale 7 (rae)) (@Monomial.Proof.scale (rae) 10 waP (rae * Rules.L false rag)
       (@Monomial.Proof.join (rae * Rules.L false 2) (rae * Rules.L false rag) (Rules.L false 2 * (rae * 1)) weM weM)) (@Monomial.Proof.scale (rae) 7 1 (rae) weO) wck weD));
    let weQ := minusW (step wdN);
    let weR := plusW (step wdW);
    let weS := aP (plusW (step wdJ)) (sP 3 weR);
    let weT := @Rules.L false (raj);
    let weU := @Rules.L false (Rules.L false (rab + 1) * raj);
    let weV := @Rules.L false (rac ^ 53);
    let weW := @Rules.L false ((rab + 1) ^ count0);
    let weX := @Rules.L false ((rad + 1) ^ 2 ^ m);
    let weY := @Rules.L false ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0);
    let weZ := @Rules.L false (2 ^ 2 ^ m);
    let wfa := @Rules.L false (A ^ 2 ^ m);
    let wfb := @Rules.L false (2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0));
    let wfc := @Rules.L false ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m));
    let wfd := @Rules.L false ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m)));
    let wfe := @Rules.L false (Real.exp (rac * rak));
    let wff := @Rules.L false (rai);
    let wfg := @Rules.L false (ram * rai);
    let wfh := @Rules.L false (rab);
    let wfi := stack wdm (stack wbx (stack weT (stack weU (stack waO (stack (Rules.L false (rab + 1) * (rah * raa)) (stack (Rules.L false (rab + 1) * ral) (stack (Rules.L false (rab + 1) * raj) (stack wdp (stack wbB (stack weV (stack (rac ^ 53) (stack wdj
       (stack wbu (stack (rai) (stack (ram * rai) (stack wbU (stack wbT (stack (rab) (stack waH (stack waK (stack waG (stack (rad * Rules.L false (rab + 1)) (stack (rab + 1) (stack (raa * Rules.L false (rad + 1)) (stack weW (stack weX (stack (raa * Rules.L
       false 2) (stack waM (stack (raa * Rules.L false A) (stack weY (stack weZ (stack wbA (stack wfa (stack wfb (stack waL (stack wfc (stack waN (stack wfd (stack (rac * rak) (stack wfe (stack wdH (stack wdG (stack waF (stack wbX (stack waJ (stack waI (stack
       wcz (stack wbN (stack wff (stack waP (stack wfg (stack wfh (stack 1 (@Pack.Slots.nil kQ19))))))))))))))))))))))))))))))))))))))))))))))))))))));
    let wfj := step (start wfi);
    let wfk := step (step wfj);
    let wfl := step (step wfk);
    let wfm := step (step wfl);
    let wfn := step (step wfm);
    let wfo := step (step wfn);
    let wfp := step (step wfo);
    let wfq := step (step wfp);
    let wfr := step (step wfq);
    let wfs := step (step wfr);
    let wft := step (step wfs);
    let wfu := step (step wft);
    let wfv := step (step wfu);
    let wfw := step (step wfv);
    let wfx := step (step wfw);
    let wfy := step (step wfx);
    let wfz := step (step wfy);
    let wfA := step (step wfz);
    let wfB := step (step wfA);
    let wfC := step (step wfB);
    let wfD := Pack.Env.mk kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19
       (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19
       (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19 (Pack.up kQ19
       (Pack.up kQ19 (Pack.up kQ19 1)))))))))))))))))))))))))))))))))))))))))))))))))))))) wfi;
    let wfE := step (step wfC);
    let wfF := step (step wfE);
    let wfG := step (step wfF);
    let wfH := step (step wfG);
    let wfI := step (step wfH);
    let wfJ := step (step wfI);
    let wfK := step (step wfJ);
    let wfL := minusW (step wfI);
    let wfM := plusW (step wfy);
    let wfN := @Rules.compareEq false (raa) (rag ^ m) wai;
    let wfO := @Rules.pow_rules false A (2 ^ m);
    let wfP := @Rules.pow_rules false 2 (2 ^ m);
    let wfQ := (((@Rules.pow_rules false (rad + 1) (2 ^ m)).2).2).1;
    let wfR := plusW (step wft);
    let wfS := (((@Rules.pow_rules false (rab + 1) count0).2).2).1;
    let wfT := @Rules.compareEq false (rab) (ram * rai) wed;
    let wfU := @Rules.compareEq false (raj) (raf * raa) wdf;
    let wfV := plusW (step wfn);
    let wfW := @Rules.compareEq false (rai) (rac ^ 53) weg;
    let wfX := minusW (step wfG);
    let wfY := (@Rules.npowLit false (rac) 53 rfl).2;
    let wfZ := plusW (step wfG);
    let wga := @Monomial.Proof.single wbT;
    let wgb := @Monomial.Proof.single (rad);
    let wgc := @Monomial.Proof.right (Rules.L false (rab + 1) * 1);
    let wgd := @Monomial.Proof.join (Rules.L false (rab + 1) * rad) (rad * Rules.L false (rab + 1)) (rad * (Rules.L false (rab + 1) * 1)) (@Monomial.Proof.merge wbT (rad) (Rules.L false (rab + 1) * 1) (rad * 1) (rad * (Rules.L false (rab + 1) * 1)) wga wgb
       (@Monomial.Proof.takeR (rad) (Rules.L false (rab + 1) * 1) 1 (Rules.L false (rab + 1) * 1) wgc)) (@Monomial.Proof.merge (rad) wbT (rad * 1) (Rules.L false (rab + 1) * 1) (rad * (Rules.L false (rab + 1) * 1)) wgb wga (@Monomial.Proof.takeL (rad) 1
       (Rules.L false (rab + 1) * 1) (Rules.L false (rab + 1) * 1) (@Monomial.Proof.left (Rules.L false (rab + 1) * 1))));
    let wge := @Monomial.Proof.rfl' (Rules.L false (rab + 1) * raj);
    let wgf := @Monomial.Proof.rfl' (Rules.L false (rab + 1) * ral);
    let wgg := @Monomial.Proof.dist wbT (rad) (@RealTerm.add (raj) (ral)) (rad * Rules.L false (rab + 1)) (@RealTerm.add (Rules.L false (rab + 1) * raj) (Rules.L false (rab + 1) * ral)) wgd (@Monomial.Proof.add wbT (raj) (ral) (Rules.L false (rab + 1) * raj)
       (Rules.L false (rab + 1) * ral) wge wgf) wdE;
    let wgh := @Monomial.Proof.dist wbT (ral) (rah * raa) (Rules.L false (rab + 1) * ral) (Rules.L false (rab + 1) * (rah * raa)) wgf (@Monomial.Proof.rfl' (Rules.L false (rab + 1) * (rah * raa))) wdD;
    let wgi := plusW (step wfI);
    let wgj := sP 1048576 (plusW wfK);
    let wgk := ((@Rules.log_rules false (rac ^ 53)).2).1 (@chainWW wad (rai) (rac ^ 53) ((@Rules.nat_rules (z ^ 53)).1) (@RealTerm.eqLe (rai) (rac ^ 53) weg));
    let wgl := ((((((@Rules.mul_rules false (2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) (A ^ 2 ^ m)).2).2).2).2).2).2;
    let wgm := (((((@Rules.mul_rules false (2 ^ 2 ^ m) ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)).2).2).2).2).2;
    let wgn := @RealTerm.le (2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) wad;
    let wgo := wfY.1 wcW;
    let wgp := @chainSW wad (rac ^ 53) (rai) wgo (@RealTerm.eqGe (rai) (rac ^ 53) weg);
    let wgq := (@Rules.Scale.lift false (ram * rai) (rai) false 8 1 wee rfl).1 wgp;
    let wgr := start (stack (rab) (stack (rab + 1) (stack 1 (@Pack.Slots.nil 16))));
    let wgs := step (step wgr);
    let wgt := stack (rai) (stack (ram * rai) (@Pack.Slots.nil 36));
    let wgu := Pack.Env.mk 36 (Pack.up 36 (Pack.up 36 1)) wgt;
    let wgv := step (start wgt);
    let wgw := @chainSW wad (ram * rai) (rab) (endLT (Pack.zeroP wgu) (minusW wgv) 0 (sumW (mulW 7 (testLT (Pack.zeroM wgu) (plusW (start wgt)) wgp)) (testRev (sM 8 (minusW (start wgt))) (plusW wgv) wef)) rfl) (@RealTerm.eqGe (rab) (ram * rai) wed);
    let wgx := @Rules.compareLe false false false 0 1 (rab + 1) (rab) waE (endLE (plusW (step wgr)) (sM 2 (minusW wgr)) 0 (sumW (testEq (minusW (step wgr)) (aP (plusW wgr) (plusW wgs)) waC) (testLE (minusW wgs) (plusW wgr) (waA.2 wgw))) rfl);
    let wgy := @Rules.mul_rules false wbT (raj);
    let wgz := stack wbT waY;
    let wgA := Pack.Env.mk 264 (Pack.up 264 (Pack.up 264 (Pack.up 264 1))) wgz;
    let wgB := Pack.zeroM wgA;
    let wgC := step (start wgz);
    let wgD := stack 1 (@Pack.Slots.nil kQ20);
    let wgE := stack (rab + 1) wgD;
    let wgF := step (start wgE);
    let wgG := start (stack (rab) (stack (rab + 1) (stack 1 (@Pack.Slots.nil 25904350386243531658232108))));
    let wgH := step (step wgG);
    let wgI := start (stack (rab) (stack (ram * rai) wgD));
    let wgJ := step (step wgI);
    let wgK := start (stack (rai) (stack (ram * rai) (stack 1 (@Pack.Slots.nil 25904350386243531658232708))));
    let wgL := step (step wgK);
    let wgM := start (stack (rac ^ 53) (stack (rai) (stack 1 (@Pack.Slots.nil 3238043798280441457279176))));
    let wgN := step (step wgM);
    let wgO := start (stack (rac ^ 53) (stack weV (stack 1 (@Pack.Slots.nil 3238043798280441568690276))));
    let wgP := step (step wgO);
    let wgQ := start (stack waI (stack 1 (stack weV (@Pack.Slots.nil 49408627293097563416))));
    let wgR := step (step wgQ);
    let wgS := endLT (Pack.zeroP wgA) (minusW (start wgz)) 0 (sumW (testLE wgB (plusW (step wgC)) wbe) (sumW (mulW 63 (testLE wgB (plusW wgC) wbk)) (testLT (aM (minusW (step wgC)) (sM 64 (minusW wgC))) (plusW (start wgz)) (@Rules.compareLt false false false 64
       0 1 (rab + 1) wag (endLT (sP kQ8 (plusW wgF)) (minusW (start wgE)) 24 (sumW (testLT (sM kQ21 (minusW wgF)) (sP 25 (plusW (start wgE))) (endLT (sP kQ21 (plusW wgH)) (sM 25 (minusW (step wgG))) 0 (sumW (testLT (sM kQ22 (minusW wgH)) (sP 25 (plusW wgG))
       (endLT (sP kQ22 (plusW wgJ)) (sM 25 (minusW wgI)) 0 (sumW (testLT (sM kQ22 (minusW wgJ)) (sP 25 (plusW (step wgI))) (endLT (sP kQ22 (plusW wgL)) (sM 25 (minusW (step wgK))) 0 (sumW (mulW 7 (testLT (sM kQ23 (minusW wgL)) (sP 25 (plusW wgK)) (endLT (sP
       kQ23 (plusW wgN)) (sM 25 (minusW (step wgM))) 0 (sumW (testLT (sM kQ23 (minusW wgN)) (sP 25 (plusW wgM)) (endLT (sP kQ23 (plusW wgP)) (sM 25 (minusW wgO)) 0 (sumW (mulW 65535 (testLT (sM kQ24 (minusW wgP)) (sP 25 (plusW (step wgO))) (endLT (sP kQ24
       (plusW (step wgQ))) (sM 25 (minusW wgR)) 0 (sumW (mulW 52 (testLT (sM kQ3 (minusW (step wgQ))) (sP 25 (plusW wgQ)) wcP)) (mulW 24 (testRev (sM 53 (minusW wgQ)) (plusW wgR) wfY.2.1))) rfl))) (mulW 24 (testLT (sM 65536 (minusW (step wgO))) (aP (plusW wgO)
       (sP 1048576 (plusW wgP))) wgk))) rfl)) (mulW 24 (testRev (minusW wgM) (plusW (step wgM)) weg))) rfl))) (mulW 24 (testRev (sM 8 (minusW wgK)) (plusW (step wgK)) wef))) rfl)) (mulW 24 (testRev (minusW (step wgI)) (plusW wgI) wed))) rfl)) (mulW 24 (testRev
       (aM (minusW wgG) (minusW wgH)) (plusW (step wgG)) waC))) rfl)) (mulW 6475626427959040175767576 (testLT (Pack.zeroM (Pack.Env.mk kQ20 (Pack.up kQ20 (Pack.up kQ20 1)) wgE)) (plusW wgF) wag))) rfl))))) rfl;
    let wgT := @chainSW wad (rac ^ 40) (raf) wcX (@RealTerm.eqGe (raf) (rac ^ 40) wdd);
    let wgU := @Rules.L false (raa * Rules.L false 2);
    let wgV := @Rules.L false (rae * Rules.L false rag);
    let wgW := stack (rab) (stack (rad) (stack (rab + 1) (stack (rad + 1) (stack wgU (stack (raa * Rules.L false 2) (stack wbH (stack wgV (stack (rae * Rules.L false rag) (stack wbA (stack waN (stack (raa) (stack weV (stack wdH (stack wdG (stack waF (stack
       (rac ^ 53) (stack wbX (stack waJ (stack waI (stack (rai) (stack (rah * raa) (stack (raf * raa) (stack (ram * rai) (stack waP (stack (ral) (stack waX (stack (raj) (stack 1 (@Pack.Slots.nil kQ25)))))))))))))))))))))))))))));
    let wgX := step (start wgW);
    let wgY := step (step wgX);
    let wgZ := step (step wgY);
    let wha := step (step wgZ);
    let whb := step (step wha);
    let whc := step (step whb);
    let whd := step (step whc);
    let whe := step (step whd);
    let whf := step (step whe);
    let whg := step (step whf);
    let whh := step (step whg);
    let whi := Pack.zeroM (Pack.Env.mk kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25
       (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 1))))))))))))))))))))))))))))) wgW);
    let whj := step (step whh);
    let whk := step (step whj);
    let whl := step (step whk);
    let whm := plusW (step whl);
    let whn := minusW (step whl);
    let who := plusW (step whh);
    let whp := sP 1048576 whm;
    let whq := minusW (step wgZ);
    let whr := wbF.2.2.2.2.2.2.2.2.2.2.1 wcl;
    let whs := @Rules.nat_rules m;
    let wht := ((@Rules.log_rules false (rae * Rules.L false rag)).2).1 (wbF.2.2.2.2.1 whs.1 wbk);
    let whu := @Rules.mul_rules false (raa) (@Rules.L false 2);
    let whv := whu.2.2.2.2;
    let whw := stack waP (stack 1 (@Pack.Slots.nil 1352));
    let whx := step (start whw);
    let why := @Rules.compareLt false false false 0 1 1 waP wag (endLT (plusW whx) (sM 2 (minusW (start whw))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW whx)) (sP 100 (plusW (start whw))) wbi.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352
       (Pack.up 1352 1)) whw)) (plusW whx) wag))) rfl);
    let whz := @Monomial.Proof.single (raa);
    let whA := @Monomial.Proof.right (raa * 1);
    let whB := @Monomial.Proof.merge (raa) waP (raa * 1) (Rules.L false 2 * 1) (Rules.L false 2 * (raa * 1)) whz weK (@Monomial.Proof.takeR waP (raa * 1) 1 (raa * 1) whA);
    let whC := @Monomial.Proof.join (raa * 1) (raa) (raa * 1) (@Monomial.Proof.merge (raa) 1 (raa * 1) 1 (raa * 1) whz weN whA) whz;
    let whD := @RealTerm.scale 2 (raf * raa);
    let whE := @Rules.L false (rad);
    let whF := stack (rad) (stack (ral) (stack (raj) waj));
    let whG := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) whF;
    let whH := Pack.zeroP whG;
    let whI := minusW (start whF);
    let whJ := Pack.zeroM whG;
    let whK := step (start whF);
    let whL := plusW (step whK);
    let whM := testRev (aM (minusW (step whK)) (minusW whK)) (plusW (start whF)) wdE;
    let whN := @Rules.L false (ral);
    let whO := stack whE (stack wdm (stack wbx (stack wdp (stack wbB (stack whN (stack wdj (stack waJ (stack waI (stack wbu (stack waP (stack wbA (stack 1 (@Pack.Slots.nil kQ26)))))))))))));
    let whP := step (start whO);
    let whQ := step (step whP);
    let whR := step (step whQ);
    let whS := step (step whR);
    let whT := step (step whS);
    let whU := stack (raj) (stack 1 (@Pack.Slots.nil kQ27));
    let whV := Pack.zeroM (Pack.Env.mk kQ27 (Pack.up kQ27 (Pack.up kQ27 1)) whU);
    let whW := step (start whU);
    let whX := step (step whT);
    let whY := plusW (step whX);
    let whZ := @Rules.compareEq false (ral) (rah * raa) wdD;
    let wia := plusW (step whS);
    let wib := start (stack (rad) (stack (rad + 1) (stack (raf * raa) (stack (raj) (stack 1 (@Pack.Slots.nil 44))))));
    let wic := step (step wib);
    let wid := step (step wic);
    let wie := @RealTerm.scale 4 (raf * raa);
    let wif := stack whE (stack waG (stack wdm (stack wbx (stack wdp (stack wbB (stack whN (stack wdj (stack waJ (stack waI (stack wbu (stack waP (stack wbA (stack 1 (@Pack.Slots.nil kQ28))))))))))))));
    let wig := step (start wif);
    let wih := step (step wig);
    let wii := step (step wih);
    let wij := step (step wii);
    let wik := step (step wij);
    let wil := step (step wik);
    let wim := step (step wil);
    let win := start (stack 1 waa);
    let wio := Pack.zeroM (Pack.Env.mk 4 (Pack.up 4 1) (stack 1 waa));
    let wip := endLE (minusW win) wio 0 (testLT wio (plusW win) wag) rfl;
    let wiq := stack wbT (stack waJ (stack waI (stack wcz (stack wbN (stack waP (stack wff (stack wfg (stack wfh (stack 1 (stack weV (@Pack.Slots.nil kQ29)))))))))));
    let wir := step (start wiq);
    let wis := plusW (step wir);
    let wit := step (step wir);
    let wiu := step (step wit);
    let wiv := step (step wiu);
    let wiw := step (step wiv);
    let wix := @Rules.compareLt false false false 5 0 waI wbT wcN (endLT (sP 32 wis) (minusW (start wiq)) 99 (sumW (sumW (sumW (mulW 99 (testLE (minusW (step wiv)) (plusW (start wiq)) (@Rules.compareLe false false false 0 0 (rab) (rab + 1) wgw (endLE waz
       (minusW wax) 0 (sumW waD (testLE (nM waB) waw wip)) rfl)))) (mulW 2538744221190721264680960206 (testLT (Pack.zeroM (Pack.Env.mk kQ29 (Pack.up kQ29 (Pack.up kQ29 (Pack.up kQ29 (Pack.up kQ29 (Pack.up kQ29 (Pack.up kQ29 (Pack.up kQ29 (Pack.up kQ29 (Pack.up
       kQ29 (Pack.up kQ29 (Pack.up kQ29 1))))))))))) wiq)) (plusW wiw) wag))) (sumW (mulW 2 (testLT (sM 69 (minusW wiw)) (sP 100 (plusW wiu)) wbi.1)) (sumW (mulW 99 (testRev (minusW wiv) (plusW (step wiv)) wfT)) (mulW 99 (testRev (minusW (step wiw)) (plusW
       (step wiu)) wfW))))) (sumW (sumW (mulW 99 (testRev (sM 53 (minusW (step wir))) (plusW (step wiw)) wfY.2.1)) (sumW (mulW 99 (testRev (sM 3 (minusW wit)) (plusW (step wit)) wcF)) (mulW 299 (testRev (minusW wiu) (plusW wit) wcE)))) (sumW (mulW 2099 (testLT
       (sM 65536 (minusW wir)) (aP wis (sP 1048576 (plusW wiw))) wcO)) (sumW (mulW 99 (testRev (aM (minusW (step wiu)) (minusW (step wit))) (plusW wiv) wgq)) (mulW 137625599 (testLT (sM kQ8 (minusW wiw)) (plusW wir) weE)))))) rfl);
    let wiy := @RealTerm.scale 8 (Rules.L false (rab + 1) * (rah * raa));
    let wiz := @Rules.L false (Rules.L false (rab + 1) * (rah * raa));
    let wiA := @RealTerm.scale 3 waP;
    let wiB := stack (rab) (stack wdm (stack (rab + 1) (stack wiz (stack whN (stack (@Rules.L false (Rules.L false (rab + 1) * ral)) (stack waM (stack waO (stack wbA (stack waL (stack waN (stack wdp (stack weV (stack wdH (stack wdG (stack waF (stack (rac ^ 53)
       (stack wbX (stack wdj (stack waJ (stack waI (stack (rai) (stack waP (stack (ram * rai) (stack wbU (stack 1 (@Pack.Slots.nil kQ30))))))))))))))))))))))))));
    let wiC := step (start wiB);
    let wiD := step (step wiC);
    let wiE := step (step wiD);
    let wiF := step (step wiE);
    let wiG := step (step wiF);
    let wiH := step (step wiG);
    let wiI := step (step wiH);
    let wiJ := step (step wiI);
    let wiK := step (step wiJ);
    let wiL := step (step wiK);
    let wiM := step (step wiL);
    let wiN := step (step wiM);
    let wiO := step (step wiN);
    let wiP := minusW (step wiL);
    let wiQ := plusW (step wiL);
    let wiR := sP 1048576 (plusW wiO);
    let wiS := @Rules.mul_rules false wbT (ral);
    let wiT := stack wbx (stack weT (stack weU (stack (Rules.L false (rab + 1) * (rah * raa)) (stack (Rules.L false (rab + 1) * ral) (stack (Rules.L false (rab + 1) * raj) (stack (rac * (rae * raa)) (stack wbB (stack weV (stack (rac ^ 53) (stack wbu (stack
       (rai) (stack (ram * rai) (stack wbU (stack wbT (stack (rab) (stack (rad * Rules.L false (rab + 1)) (stack (rab + 1) (stack (raa * Rules.L false (rad + 1)) (stack weW (stack weX (stack (raa * Rules.L false 2) (stack wbH (stack wgV (stack (raa * Rules.L
       false A) (stack weY (stack weZ (stack (rae * Rules.L false rag) (stack wbA (stack (rae * raa) (stack wfa (stack wfb (stack wfc (stack waN (stack wfd (stack (raa) (stack (rac * rak) (stack wfe (stack wdH (stack wdG (stack waF (stack wbX (stack waJ (stack
       waI (stack wcz (stack wbN (stack wff (stack waP (stack wfg (stack waX (stack wfh (stack 1 (@Pack.Slots.nil kQ31))))))))))))))))))))))))))))))))))))))))))))))))))));
    let wiU := step (start wiT);
    let wiV := step (step wiU);
    let wiW := step (step wiV);
    let wiX := step (step wiW);
    let wiY := step (step wiX);
    let wiZ := step (step wiY);
    let wja := step (step wiZ);
    let wjb := step (step wja);
    let wjc := step (step wjb);
    let wjd := step (step wjc);
    let wje := step (step wjd);
    let wjf := step (step wje);
    let wjg := step (step wjf);
    let wjh := step (step wjg);
    let wji := step (step wjh);
    let wjj := step (step wji);
    let wjk := step (step wjj);
    let wjl := step (step wjk);
    let wjm := plusW (step wjl);
    let wjn := Pack.Env.mk kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31
       (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31
       (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31
       1)))))))))))))))))))))))))))))))))))))))))))))))))))) wiT;
    let wjo := Pack.zeroM wjn;
    let wjp := step (step wjl);
    let wjq := step (step wjp);
    let wjr := step (step wjq);
    let wjs := step (step wjr);
    let wjt := step (step wjs);
    let wju := step (step wjt);
    let wjv := step (step wju);
    let wjw := step (step wjv);
    let wjx := plusW (step wjh);
    let wjy := plusW (step wjb);
    let wjz := plusW (step wiX);
    let wjA := sP 1048576 (plusW wjw);
    let wjB := minusW (step wjr);
    let wjC := sP 1 (plusW wju);
    let wjD := @Monomial.Proof.takeR (rae) (raa * 1) 1 (raa * 1) whA;
    let wjE := @Monomial.Proof.merge (rae) (raa) (rae * 1) (raa * 1) (rae * (raa * 1)) weJ whz (@Monomial.Proof.takeL (rae) 1 (raa * 1) (raa * 1) (@Monomial.Proof.left (raa * 1)));
    let wjF := @Monomial.Proof.join (raa * rae) (rae * raa) (rae * (raa * 1)) (@Monomial.Proof.merge (raa) (rae) (raa * 1) (rae * 1) (rae * (raa * 1)) whz weJ wjD) wjE;
    let wjG := @Monomial.Proof.single (rac);
    let wjH := @Monomial.Proof.merge (rac) (rae) (rac * 1) (rae * 1) (rac * (rae * 1)) wjG weJ (@Monomial.Proof.takeL (rac) 1 (rae * 1) (rae * 1) (@Monomial.Proof.left (rae * 1)));
    let wjI := @RealTerm.scale 8 (raa * Rules.L false 2);
    let wjJ := stack waJ (stack waI (stack waM (stack wbQ (stack (rai) (stack waO (stack (ram * rai) (stack waP (stack 1 (@Pack.Slots.nil kQ32)))))))));
    let wjK := stack (rab) (stack waL (stack (rab + 1) (stack waN (stack wgU (stack weV (stack wdH (stack wdG (stack waF (stack (rac ^ 53) (stack wbX (stack wbH wjJ)))))))))));
    let wjL := step (start wjK);
    let wjM := step (step wjL);
    let wjN := step (step wjM);
    let wjO := step (step wjN);
    let wjP := step (step wjO);
    let wjQ := step (step wjP);
    let wjR := step (step wjQ);
    let wjS := step (step wjR);
    let wjT := step (step wjS);
    let wjU := step (step wjT);
    let wjV := plusW (step wjU);
    let wjW := minusW (step wjU);
    let wjX := sP 1048576 wjV;
    let wjY := aP (plusW wdU) (sP 1 weR);
    let wjZ := stack (rab) (stack waH (stack waK (stack waG (stack (rad) (stack wdm (stack (rab + 1) (stack (rad + 1) (stack waM (stack waO (stack wbA (stack waL (stack waN (stack (raa) (stack wdp (stack weV (stack wdH (stack wdG (stack waF (stack (rac ^ 53)
       (stack wbX (stack wdj (stack waJ (stack waI (stack (rai) (stack (rah * raa) (stack (raf * raa) (stack (ram * rai) (stack waP (stack (ral) (stack (raj) (stack 1 (@Pack.Slots.nil kQ33))))))))))))))))))))))))))))))));
    let wka := step (start wjZ);
    let wkb := step (step wka);
    let wkc := step (step wkb);
    let wkd := step (step wkc);
    let wke := step (step wkd);
    let wkf := step (step wke);
    let wkg := step (step wkf);
    let wkh := step (step wkg);
    let wki := step (step wkh);
    let wkj := step (step wki);
    let wkk := step (step wkj);
    let wkl := step (step wkk);
    let wkm := step (step wkl);
    let wkn := sM 2 (minusW wkm);
    let wko := minusW (step wkf);
    let wkp := step (step wkm);
    let wkq := step (step wkp);
    let wkr := step (step wkq);
    let wks := sP 1048576 (plusW wkr);
    let wkt := ((@Rules.log_rules false (raa)).2).1 weu;
    let wku := plusW (step wkf);
    let wkv := plusW (step wkm);
    let wkw := sumW (sumW (sumW (sumW (mulW 149 (testLT (sM 65536 wko) (aP (plusW wkg) wks) wkt)) (mulW 97466716399070531307052724377573299187158360552520656814029 (testLT (Pack.zeroM (Pack.Env.mk kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33
       (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33
       (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 (Pack.up kQ33 1)))))))))))))))))))))))))))))))) wjZ)) (plusW wkr) wag))) (sumW (mulW 19327451135 (testLT (sM 100 (minusW (step
       wkp))) (sP 70 (plusW wkr)) wbi.2)) (mulW kQ34 (testLT (minusW (step wkj)) (plusW (step wkh)) web)))) (sumW (sumW (mulW 9830399 (testRev (minusW (step wke)) wku wfN)) (mulW 49 (testEq (minusW wkd) (aP (plusW (step wkb)) (plusW wkr)) war))) (sumW (mulW
       kQ35 (testRev (aM (minusW (start wjZ)) (minusW wkr)) (plusW (step wkc)) waC)) (mulW 49 (testEq (minusW (step wkb)) (aP (plusW (step wkq)) (plusW wkq)) wdE))))) (sumW (sumW (sumW (mulW kQ35 (testRev (minusW wkp) (plusW (start wjZ)) wed)) (mulW 49 (testEq
       (minusW (step wkq)) wkv wdf))) (sumW (mulW 49 (testEq (minusW wkq) (plusW wkm) wdD)) (mulW kQ35 (testRev (sM 8 (minusW (step wkl))) (plusW wkp) wef)))) (sumW (sumW (mulW kQ36 (testRev (minusW wkj) (plusW (step wkl)) weg)) (mulW
       1521180720273875281796043846451199 (testRev (sM 53 (minusW wkl)) (plusW wkh) wfY.2.1))) (sumW (mulW 9830399 (testEq (minusW (step wkg)) (sP 44 (plusW wkl)) wdv.2.1)) (mulW kQ37 (testRev (minusW wke) (plusW wkf) wei)))));
    let wkx := plusW (step wkp);
    let wky := aP (plusW (step wka)) (sP 3 wkx);
    let wkz := sM 8 (minusW (step wkm));
    let wkA := @RealTerm.scale 8 (raf * raa);
    let wkB := @RealTerm.le (rad + 1) wkA;
    let wkC := @RealTerm.add wbu wiA;
    let wkD := @Rules.compareLe false false false 0 3 (rad + 1) (raf * raa) wat;
    let wkE := stack whE (stack waG (stack wdm (stack wbx (stack wdp (stack wbB (stack whN (stack wdj (stack waJ (stack waI (stack wbu (stack waP (stack wbA (stack 1 (@Pack.Slots.nil kQ38))))))))))))));
    let wkF := step (start wkE);
    let wkG := step (step wkF);
    let wkH := step (step wkG);
    let wkI := step (step wkH);
    let wkJ := step (step wkI);
    let wkK := step (step wkJ);
    let wkL := aP (plusW (step wkJ)) (sP 3 (plusW wkK));
    let wkM := step (step wkK);
    let wkN := sumW (mulW 483570327845851669463039789 (testLT (Pack.zeroM (Pack.Env.mk kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38 (Pack.up kQ38
       (Pack.up kQ38 (Pack.up kQ38 1)))))))))))))) wkE)) (plusW wkM) wag)) (mulW 2 (testLT (sM 100 (minusW wkK)) (sP 70 (plusW wkM)) wbi.2));
    let wkO := sumW (mulW 99 (testRev (minusW wkI) (plusW (step wkH)) whZ)) (sumW (mulW 99 (testEq (minusW wkH) (sP 40 (plusW wkJ)) wcQ.2.1)) (mulW 99 (testRev (sM 44 (minusW wkJ)) (plusW (step wkG)) wdv.2.1)));
    let wkP := sumW (mulW 99 (testEq (minusW (step wkJ)) (plusW wkG) wde)) (sumW (mulW 99 (testRev (minusW (step wkF)) (plusW wkI) wdB)) (mulW 399 (testLT (sM 65536 (minusW (step wkI))) (aP (plusW wkJ) (sP 1048576 (plusW wkM))) wcO)));
    let wkQ := sumW (mulW 99 (testEq (minusW wkG) (aP (plusW (step wkK)) (plusW wkH)) wcY)) (mulW 99 (testRev (aM (minusW (step wkK)) (minusW (step wkG))) (plusW (step wkF)) wdy));
    let wkR := mulW 26214399 (testLT (sM kQ8 (minusW wkM)) (plusW (step wkI)) weE);
    let wkS := aP (plusW wkk) (sP 1 wkx);
    let wkT := stack whE (stack (rab) (stack waH (stack waK (stack waG (stack (rad) (stack wdm (stack (rab + 1) (stack (rad + 1) (stack waM (stack waO (stack wbA (stack waL (stack waN (stack (raa) (stack wdp (stack weV (stack wdH (stack wdG (stack waF (stack
       (rac ^ 53) (stack wbX (stack wdj (stack waJ (stack waI (stack (rai) (stack (rah * raa) (stack (raf * raa) (stack (ram * rai) (stack waP (stack (ral) (stack (raj) (stack 1 (@Pack.Slots.nil kQ39)))))))))))))))))))))))))))))))));
    let wkU := step (start wkT);
    let wkV := step (step wkU);
    let wkW := step (step wkV);
    let wkX := step (step wkW);
    let wkY := plusW (step wkX);
    let wkZ := step (step wkX);
    let wla := step (step wkZ);
    let wlb := step (step wla);
    let wlc := step (step wlb);
    let wld := step (step wlc);
    let wle := step (step wld);
    let wlf := step (step wle);
    let wlg := step (step wlf);
    let wlh := step (step wlg);
    let wli := sM 2 (minusW (step wlh));
    let wlj := step (step wlh);
    let wlk := step (step wlj);
    let wll := step (step wlk);
    let wlm := plusW (step wll);
    let wln := sP 1048576 wlm;
    let wlo := minusW (step wll);
    let wlp := minusW (step wlg);
    let wlq := plusW (step wlg);
    let wlr := sumW (sumW (sumW (sumW (mulW 29 (testLT (sM 65536 (minusW wlb)) (aP (plusW (step wlb)) wln) wkt)) (mulW 19493343279814106261410544875514659837431672110504129986549 (testLT (Pack.zeroM (Pack.Env.mk kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39
       (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39
       (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 (Pack.up kQ39 1))))))))))))))))))))))))))))))))) wkT)) wlm wag))) (sumW (mulW 3865509887 (testLT
       (sM 100 (minusW wlk)) (sP 70 wlm) wbi.2)) (mulW kQ40 (testLT (minusW wlf) (plusW wld) web)))) (sumW (sumW (mulW 1966079 (testRev (minusW wla) (plusW wlb) wfN)) (mulW 9 (testEq (minusW (step wkX)) (aP (plusW wkW) wlm) war))) (sumW (mulW kQ41 (testRev (aM
       (minusW wkU) wlo) (plusW wkX) waC)) (mulW 9 (testEq (minusW wkW) (aP (plusW wll) (plusW (step wlk))) wdE))))) (sumW (sumW (sumW (mulW kQ41 (testRev (minusW (step wlj)) (plusW wkU) wed)) (mulW 9 (testEq (minusW wll) (plusW wlj) wdf))) (sumW (mulW 9
       (testEq (minusW (step wlk)) (plusW (step wlh)) wdD)) (mulW kQ41 (testRev (sM 8 (minusW wlh)) (plusW (step wlj)) wef)))) (sumW (sumW (mulW kQ42 (testRev (minusW (step wle)) (plusW wlh) weg)) (mulW 304236144054775056359208769290239 (testRev (sM 53 wlp)
       (plusW (step wlc)) wfY.2.1))) (sumW (mulW 1966079 (testEq (minusW wlc) (sP 44 wlq) wdv.2.1)) (mulW kQ43 (testRev (minusW (step wkZ)) (plusW (step wla)) wei)))));
    let wls := minusW (step wla);
    let wlt := aP (plusW wkV) (sP 3 (plusW wlk));
    let wlu := minusW (step wkV);
    let wlv := sP 1 (plusW wlk);
    let wlw := aP (plusW (start wkT)) wlv;
    let wlx := stack (rab) (stack waH (stack waK (stack waG (stack (rad) (stack wdm (stack (rab + 1) (stack (rad + 1) (stack waM (stack waO (stack wbA (stack waL (stack waN (stack (raa) (stack wdp (stack weV (stack wdH (stack wdG (stack waF (stack (rac ^ 53)
       (stack wbX (stack wdj (stack waJ (stack waI (stack (rai) (stack (raf * raa) (stack waP (stack (ram * rai) (stack 1 (@Pack.Slots.nil kQ44)))))))))))))))))))))))))))));
    let wly := step (start wlx);
    let wlz := step (step wly);
    let wlA := step (step wlz);
    let wlB := step (step wlA);
    let wlC := sM 2 (minusW (step wlz));
    let wlD := step (step wlB);
    let wlE := step (step wlD);
    let wlF := minusW (step wlE);
    let wlG := step (step wlE);
    let wlH := step (step wlG);
    let wlI := step (step wlH);
    let wlJ := step (step wlI);
    let wlK := step (step wlJ);
    let wlL := step (step wlK);
    let wlM := step (step wlL);
    let wlN := step (step wlM);
    let wlO := plusW (step wlN);
    let wlP := sP 1048576 wlO;
    let wlQ := plusW (step wlE);
    let wlR := minusW (step wlN);
    let wlS := sumW (sumW (sumW (mulW 19 (testLT (sM 65536 wlF) (aP (plusW wlG) wlP) wkt)) (sumW (mulW 12995562186542737507607029917009773224954448073669419991029 (testLT (Pack.zeroM (Pack.Env.mk kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44
       (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44
       (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 (Pack.up kQ44 1))))))))))))))))))))))))))))) wlx)) wlO wag)) (mulW 2577006591 (testLT (sM 100 (minusW (step wlM))) (sP 70 wlO) wbi.2)))) (sumW (sumW (mulW kQ45 (testLT
       (minusW (step wlJ)) (plusW (step wlH)) web)) (mulW 1310719 (testRev (minusW (step wlD)) wlQ wfN))) (sumW (mulW 9 (testEq (minusW wlB) (aP (plusW (step wlz)) wlO) war)) (mulW kQ46 (testRev (aM (minusW (start wlx)) wlR) (plusW (step wlA)) waC))))) (sumW
       (sumW (mulW kQ46 (testRev (minusW wlN) (plusW (start wlx)) wed)) (sumW (mulW kQ46 (testRev (sM 8 (minusW (step wlL))) (plusW wlN) wef)) (mulW kQ47 (testRev (minusW wlJ) (plusW (step wlL)) weg)))) (sumW (sumW (mulW 202824096036516704239472512860159
       (testRev (sM 53 (minusW wlL)) (plusW wlH) wfY.2.1)) (mulW 1310719 (testEq (minusW (step wlG)) (sP 44 (plusW wlL)) wdv.2.1))) (sumW (mulW kQ48 (testRev (minusW wlD) (plusW wlE) wei)) (mulW 1310719 (testEq (minusW wlK) (plusW wlA) wdB)))));
    let wlT := plusW (step wlM);
    let wlU := aP (plusW (step wly)) (sP 3 wlT);
    let wlV := minusW (start wkT);
    let wlW := aP (plusW (step wlf)) wlv;
    let wlX := stack whE (stack (rab) (stack waH (stack waK (stack waG (stack (rad) (stack wdm (stack (rab + 1) (stack (rad + 1) (stack waM (stack waO (stack wbA (stack waL (stack waN (stack (raa) (stack wdp (stack weV (stack wdH (stack wdG (stack waF (stack
       (rac ^ 53) (stack wbX (stack wdj (stack waJ (stack waI (stack (rai) (stack (rah * raa) (stack (raf * raa) (stack (ram * rai) (stack waP (stack (ral) (stack (raj) (stack 1 (@Pack.Slots.nil kQ49)))))))))))))))))))))))))))))))));
    let wlY := step (start wlX);
    let wlZ := step (step wlY);
    let wma := step (step wlZ);
    let wmb := step (step wma);
    let wmc := step (step wmb);
    let wmd := step (step wmc);
    let wme := step (step wmd);
    let wmf := step (step wme);
    let wmg := step (step wmf);
    let wmh := step (step wmg);
    let wmi := step (step wmh);
    let wmj := step (step wmi);
    let wmk := step (step wmj);
    let wml := step (step wmk);
    let wmm := step (step wml);
    let wmn := step (step wmm);
    let wmo := plusW (step wmn);
    let wmp := sP 1048576 wmo;
    let wmq := minusW (step wmn);
    let wmr := minusW (step wmj);
    let wms := plusW (step wmj);
    let wmt := sP 1 (plusW wmm);
    let wmu := start (stack (rad) (stack (rah * raa) (stack (raf * raa) (stack (ral) (stack (raj) (@Pack.Slots.nil 40))))));
    let wmv := step (step wmu);
    let wmw := step (step wmv);
    let wmx := sM 8 (minusW wlj);
    let wmy := @RealTerm.scale 256 (rac);
    let wmz := @RealTerm.scale 8 waP;
    let wmA := stack waJ (stack waI (stack waP (stack wbB (stack 1 (@Pack.Slots.nil kQ50)))));
    let wmB := step (start wmA);
    let wmC := step (step wmB);
    let wmD := plusW (step wmC);
    let wmE := mulW 9876440375923674505679575449599 (testLT (sM 256 (minusW (step wdV))) (plusW wdR) (@RealTerm.notLe (rac ^ 40) wmy (@revLe (@RealTerm.le (rac ^ 40) wmy) wbB (@RealTerm.add waI wmz) (@Rules.compareLe false false false 0 8 (rac ^ 40) (rac) wcX)
       (endLT (aP (plusW wmB) (sP 8 (plusW (step wmB)))) (minusW wmC) 24 (sumW (sumW (mulW 1178702674124263444316159859 (testLT (Pack.zeroM (Pack.Env.mk kQ50 (Pack.up kQ50 (Pack.up kQ50 (Pack.up kQ50 (Pack.up kQ50 (Pack.up kQ50 1))))) wmA)) wmD wag)) (mulW 1
       (testLT (sM 100 (minusW (step wmB))) (sP 70 wmD) wbi.2))) (sumW (mulW 24 (testRev (sM 40 (minusW wmB)) (plusW wmC) wcQ.2.1)) (sumW (mulW 974 (testLT (sM 65536 (minusW (start wmA))) (aP (plusW wmB) (sP 1048576 wmD)) wcO)) (mulW 63897599 (testLT (sM kQ8
       (minusW (step wmC))) (plusW (start wmA)) weE))))) rfl))));
    let wmF := @RealTerm.scale 256 (rac ^ 40);
    let wmG := stack waJ (stack waI (stack waP (stack wdp (stack wbB (stack 1 (@Pack.Slots.nil kQ51))))));
    let wmH := step (start wmG);
    let wmI := step (step wmH);
    let wmJ := step (step wmI);
    let wmK := @RealTerm.scale 256 (rac ^ 44);
    let wmL := stack waJ (stack waI (stack waP (stack wdp (stack 1 (stack weV (@Pack.Slots.nil kQ52))))));
    let wmM := step (start wmL);
    let wmN := step (step wmM);
    let wmO := step (step wmN);
    let wmP := plusW (step wmN);
    let wmQ := sumW (mulW 38579845218451853537810841599 (testLT (sM 256 (minusW wdR)) (plusW wdQ) (@RealTerm.notLe (rac ^ 44) wmF (@revLe (@RealTerm.le (rac ^ 44) wmF) wdp (@RealTerm.add wbB wmz) (@Rules.compareLe false false false 0 8 (rac ^ 44) (rac ^ 40)
       wdx) (endLT (aP (plusW (step wmI)) (sP 8 (plusW (step wmH)))) (minusW wmI) 24 (sumW (sumW (mulW 120892581961462917365759859 (testLT (Pack.zeroM (Pack.Env.mk kQ51 (Pack.up kQ51 (Pack.up kQ51 (Pack.up kQ51 (Pack.up kQ51 (Pack.up kQ51 (Pack.up kQ51 1))))))
       wmG)) (plusW wmJ) wag)) (sumW (mulW 1 (testLT (sM 100 (minusW (step wmH))) (sP 70 (plusW wmJ)) wbi.2)) (mulW 24 (testEq (minusW (step wmI)) (sP 40 (plusW wmH)) wcQ.2.1)))) (sumW (mulW 24 (testRev (sM 44 (minusW wmH)) (plusW wmI) wdv.2.1)) (sumW (mulW 99
       (testLT (sM 65536 (minusW (start wmG))) (aP (plusW wmH) (sP 1048576 (plusW wmJ))) wcO)) (mulW 6553599 (testLT (sM kQ8 (minusW wmJ)) (plusW (start wmG)) weE))))) rfl))))) (mulW kQ16 (testLT (sM 256 (minusW wdQ)) (plusW (step wdR)) (@RealTerm.notLe (rac ^
       53) wmK (@revLe (@RealTerm.le (rac ^ 53) wmK) weV (@RealTerm.add wdp wmz) (@Rules.compareLe false false false 0 8 (rac ^ 53) (rac ^ 44) wgo) (endLT (aP (plusW wmN) (sP 8 (plusW (step wmM)))) (minusW wmO) 24 (sumW (sumW (mulW 272008309413291564072959859
       (testLT (Pack.zeroM (Pack.Env.mk kQ52 (Pack.up kQ52 (Pack.up kQ52 (Pack.up kQ52 (Pack.up kQ52 (Pack.up kQ52 (Pack.up kQ52 1)))))) wmL)) wmP wag)) (sumW (mulW 1 (testLT (sM 100 (minusW (step wmM))) (sP 70 wmP) wbi.2)) (mulW 24 (testRev (sM 53 (minusW
       wmM)) (plusW wmO) wfY.2.1)))) (sumW (mulW 24 (testEq (minusW wmN) (sP 44 (plusW wmM)) wdv.2.1)) (sumW (mulW 224 (testLT (sM 65536 (minusW (start wmL))) (aP (plusW wmM) (sP 1048576 wmP)) wcO)) (mulW 14745599 (testLT (sM kQ8 (minusW (step wmN))) (plusW
       (start wmL)) weE))))) rfl)))));
    let wmR := plusW (step waV);
    let wmS := mulW 120892581961462917365759229 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))) waQ)) wmR wag);
    let wmT := sumW (mulW 10 (testLT (sM 100 (minusW waV)) (sP 70 wmR) wbi.2)) (sumW (mulW 99 (testRev (minusW (step waU)) (plusW (step waS)) wei)) (mulW 99 (testLT (sM 65536 (minusW (step waR))) (aP (plusW waT) (sP 1048576 wmR)) wcO)));
    let wmU := mulW 6553599 (testLT (sM kQ8 (minusW (step waV))) (plusW (step waR)) weE);
    let wmV := minusW (step waS);
    let wmW := aP (plusW waS) (sP 3 (plusW waV));
    let wmX := stack wdm (stack wbx (stack weT (stack weU (stack waO (stack (Rules.L false (rab + 1) * (rah * raa)) (stack (Rules.L false (rab + 1) * ral) (stack (Rules.L false (rab + 1) * raj) (stack wdp (stack wbB (stack weV (stack (rac ^ 53) (stack wdj
       (stack wbu (stack (rai) (stack (ram * rai) (stack wbU (stack wbT (stack (rab) (stack waH (stack waK (stack waG (stack (rad * Rules.L false (rab + 1)) (stack (rab + 1) (stack (raa * Rules.L false (rad + 1)) (stack weW (stack weX (stack (raa * Rules.L
       false 2) (stack waM (stack (raa * Rules.L false A) (stack weY (stack weZ (stack wbA (stack wfa (stack wfb (stack waL (stack wfc (stack waN (stack wfd (stack (rac * rak) (stack wfe (stack wdH (stack wdG (stack waF (stack wbX (stack waJ (stack waI (stack
       wcz (stack wbN (stack waP (stack wff (stack wfg (stack 1 (@Pack.Slots.nil kQ53)))))))))))))))))))))))))))))))))))))))))))))))))))));
    let wmY := step (start wmX);
    let wmZ := step (step wmY);
    let wna := step (step wmZ);
    let wnb := step (step wna);
    let wnc := step (step wnb);
    let wnd := step (step wnc);
    let wne := step (step wnd);
    let wnf := step (step wne);
    let wng := step (step wnf);
    let wnh := step (step wng);
    let wni := step (step wnh);
    let wnj := step (step wni);
    let wnk := step (step wnj);
    let wnl := step (step wnk);
    let wnm := step (step wnl);
    let wnn := step (step wnm);
    let wno := step (step wnn);
    let wnp := step (step wno);
    let wnq := step (step wnp);
    let wnr := step (step wnq);
    let wns := step (step wnr);
    let wnt := step (step wns);
    let wnu := step (step wnt);
    let wnv := step (step wnu);
    let wnw := step (step wnv);
    let wnx := step (step wnw);
    let wny := plusW (step wnx);
    let wnz := plusW (step wnn);
    let wnA := plusW (step wni);
    let wnB := minusW (step wnx);
    let wnC := plusW (step wnc);
    let wnD := minusW (step wnu);
    let wnE := plusW (step wnu);
    let wnF := sP 1048576 wny;
    let wnG := @RealTerm.scale 8 (raa * Rules.L false A);
    let wnH := @Rules.L false (raa * Rules.L false A);
    let wnI := stack (rab) (stack waL (stack (rab + 1) (stack waN (stack wbL (stack wnH (stack weV (stack wdH (stack wdG (stack waF (stack (rac ^ 53) (stack wbX wjJ)))))))))));
    let wnJ := step (start wnI);
    let wnK := step (step wnJ);
    let wnL := step (step wnK);
    let wnM := step (step wnL);
    let wnN := step (step wnM);
    let wnO := step (step wnN);
    let wnP := step (step wnO);
    let wnQ := step (step wnP);
    let wnR := step (step wnQ);
    let wnS := step (step wnR);
    let wnT := plusW (step wnS);
    let wnU := minusW (step wnS);
    let wnV := minusW wnP;
    let wnW := sP 1048576 wnT;
    let wnX := stack wbx (stack weT (stack weU (stack (Rules.L false (rab + 1) * (rah * raa)) (stack (Rules.L false (rab + 1) * ral) (stack (Rules.L false (rab + 1) * raj) (stack wbB (stack weV (stack (rac ^ 53) (stack wbu (stack (rai) (stack (ram * rai)
       (stack wbU (stack wbT (stack (rab) (stack (rad * Rules.L false (rab + 1)) (stack (rab + 1) (stack (raa * Rules.L false (rad + 1)) (stack weW (stack weX (stack (raa * Rules.L false 2) (stack wbH (stack wgV (stack (raa * Rules.L false A) (stack weY (stack
       weZ (stack (rae * Rules.L false rag) (stack wbA (stack wfa (stack wfb (stack wfc (stack waN (stack wfd (stack (rac * rak) (stack wfe (stack wdH (stack wdG (stack waF (stack wbX (stack waJ (stack waI (stack wcz (stack wbN (stack wff (stack waP (stack wfg
       (stack waX (stack wfh (stack 1 (@Pack.Slots.nil kQ54)))))))))))))))))))))))))))))))))))))))))))))))));
    let wnY := step (start wnX);
    let wnZ := step (step wnY);
    let woa := step (step wnZ);
    let wob := step (step woa);
    let woc := step (step wob);
    let wod := step (step woc);
    let woe := step (step wod);
    let wof := step (step woe);
    let wog := step (step wof);
    let woh := step (step wog);
    let woi := step (step woh);
    let woj := step (step woi);
    let wok := step (step woj);
    let wol := step (step wok);
    let wom := step (step wol);
    let won := step (step wom);
    let woo := step (step won);
    let wop := step (step woo);
    let woq := step (step wop);
    let wor := step (step woq);
    let wos := step (step wor);
    let wot := step (step wos);
    let wou := minusW (step wot);
    let wov := step (step wot);
    let wow := step (step wov);
    let wox := plusW (step wow);
    let woy := Pack.zeroM (Pack.Env.mk kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54
       (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54
       (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54 (Pack.up kQ54
       1))))))))))))))))))))))))))))))))))))))))))))))))) wnX);
    let woz := minusW (step wow);
    let woA := minusW (step wor);
    let woB := plusW (step wot);
    let woC := sP 1048576 wox;
    let woD := minusW wor;
    let woE := sP 1 (plusW wnw);
    let woF := stack (rac ^ 53) (stack (rab) (stack waJ (stack waI (stack (rab + 1) (stack (rai) (stack (ram * rai) (stack 1 (stack weV (@Pack.Slots.nil kQ55)))))))));
    let woG := step (start woF);
    let woH := step (step woG);
    let woI := step (step woH);
    let woJ := step (step woI);
    let woK := plusW (step woI);
    let woL := sP 1048576 (plusW woJ);
    And.intro (Classical.byContradiction (fun hB215 => endW (sumW (testLE (minusW (start wab)) (Pack.zeroP wac) (@RealTerm.notLt wad ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0) (@revLt (@RealTerm.lt wad ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) wad (2 ^ 2 ^ m *
       ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) ((@Rules.mul_rules true (2 ^ 2 ^ m) ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)).1 ((@Rules.npowTwo 2 (2 ^ m) (Eq.refl 2)).1)) (@RealTerm.notLt wad (2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) (@revLt wae
       wad ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m)) (@skipGuard wae (@RealTerm.lt wad (A ^ 2 ^ m)) waf ((@Rules.mul_rules true (2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) (A ^ 2 ^ m)).1) (((@Rules.pow_rules true A (2 ^
       m)).2).1 wah)) (@RealTerm.notLt wad ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m)) (@revLt waf wad ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) ((@Rules.mul_rules true (raa) ((2 ^ 2 ^ m * ((rad
       + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))).1 (@chainSW wad (rag ^ m) (raa) ((@Rules.npowTwo (rag) m (Eq.refl rag)).1) (@RealTerm.eqGe (raa) (rag ^ m) wai))) (@Asym.realNLt 0 ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A
       ^ 2 ^ m))) hB215)))))))) (testLT (Pack.zeroM wac) (plusW (start wab)) ((@Rules.mul_rules true ((rad + 1) ^ 2 ^ m) ((rab + 1) ^ count0)).1 (((@Rules.pow_rules true (rad + 1) (2 ^ m)).2).1 wat) (((@Rules.pow_rules true (rab + 1) count0).2).1 waE)))) rfl))
       (Classical.byContradiction (fun hB11482 =>
    let woM := @Asym.realNLe ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) (Real.exp (rac * rak)) hB11482;
    let woN := @chainWS wad (Real.exp (rac * rak)) ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) (@RealTerm.weaken wad (Real.exp (rac * rak)) wev.1) woM;
    let woO := @RealTerm.notLe ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m)) wad (@revLe wet ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) wad (wes.1 weu) woN);
    let woP := @RealTerm.notLe (raa) wad (@revLe wer ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) wad (@skipGuard wer (@RealTerm.le wad ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) (@RealTerm.le
       ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) wad) wes.2.1 (@RealTerm.weaken wad ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m)) woO)) woN);
    let woQ := weq.1 wck woP;
    let woR := weq.2.2.2.2.2.2.2.2.2.2.1 woQ;
    let woS := wew.1 wcW woQ;
    let woT := wew.2.2.2.2.2.2.2.2.2.2.1 woS;
    let woU := sumW (sumW (mulW kQ17 (testLT (sM 65536 (minusW (step wdP))) (aP (plusW (step wdQ)) wel) weo)) (sumW (mulW 274126287667199 (testLT (sM 65536 (minusW wdP)) (aP (plusW (step wdP)) wel) wep)) (mulW kQ17 (testRev (aM (minusW (step wdQ)) (minusW
       wdO)) (plusW (step wdL)) woR)))) (sumW (sumW (mulW kQ17 (testRev (aM (minusW wdV) (minusW (step wdL))) (plusW wdM) woT)) (mulW 63999 (testEq (minusW (step wdK)) (aP (plusW wdN) (plusW (step wdO))) wdy))) (sumW (mulW
       10859261034364448715274942159940244786380799 (testLT (sM kQ8 wec) (plusW (step wdU)) weE)) (mulW 63824 (testLT (sM 65536 (minusW wdJ)) (aP (plusW wdK) wel) weF))));
    let woV := weG.2.2.2.2.2.2.2.2.2.2.1 (weG.1 woP wdF);
    let woW := mulW kQ17 (testEq (minusW (step wdJ)) (aP (plusW wdO) (plusW wdJ)) woV);
    let woX := @chainSW wad (rac * (rae * raa)) (rac * rak) woS (@RealTerm.eqGe (rac * rak) (rac * (rae * raa)) weh);
    let woY := @liftLt false (Real.exp (rac * rak)) ((raa) * ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m))) woM wev.1;
    let woZ := wes.2.2.2.2.2.1 woN;
    let wpa := wgl.2.2.2.2.1 woO;
    let wpb := @RealTerm.notLe (2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) wad (@revLe wgn ((2 ^ 2 ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) * (A ^ 2 ^ m)) wad (@skipGuard wgn (@RealTerm.le wad (A ^ 2 ^ m)) wet wgl.1 (wfO.1 (@RealTerm.weaken
       wad A wah))) woO);
    let wpc := wgm.2.2.2.2.2.1 wpb;
    let wpd := (((((((((((@Rules.mul_rules false ((rad + 1) ^ 2 ^ m) ((rab + 1) ^ count0)).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0) wad (@revLe (@RealTerm.le ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0) wad) (2 ^ 2
       ^ m * ((rad + 1) ^ 2 ^ m * (rab + 1) ^ count0)) wad (wgm.1 (wfP.1 (@RealTerm.weaken wad 2 wcV))) wpb));
    let wpe := @chainSW wad (raf * raa) (raj) ((@Rules.mul_rules false (raf) (raa)).1 wgT woP) (@RealTerm.eqGe (raj) (raf * raa) wdf);
    let wpf := wgy.1 wgS wpe;
    let wpg := wgy.2.2.2.2.2.2.2.2.2.2.1 wpf;
    let wph := ((@Rules.log_rules false (Rules.L false (rab + 1) * raj)).2).1 (@RealTerm.weaken wad (Rules.L false (rab + 1) * raj) wpf);
    let wpi := whv.2.2.2.2.2.2.1 (whu.1 woP wbj);
    let wpj := @Project.posLt (raa) weH weI (@RealTerm.scale 10 (raa * Rules.L false 2)) (@RealTerm.scale 7 (raa)) (@Monomial.Proof.scale (raa) 10 waP (raa * Rules.L false 2) (@Monomial.Proof.join (raa * Rules.L false 2) (raa * Rules.L false 2) (Rules.L false
       2 * (raa * 1)) whB whB)) (@Monomial.Proof.scale (raa) 7 1 (raa) whC) woP weD;
    let wpk := @Project.posLe (raa) 1 (raf) (raa) (raf * raa) whC (@Monomial.Proof.join (raa * raf) (raf * raa) (raa * (raf * 1)) (@Monomial.Proof.merge (raa) (raf) (raa * 1) (raf * 1) (raa * (raf * 1)) whz wda (@Monomial.Proof.takeL (raa) 1 (raf * 1) (raf *
       1) wdb)) (@Monomial.Proof.merge (raf) (raa) (raf * 1) (raa * 1) (raa * (raf * 1)) wda whz (@Monomial.Proof.takeR (raa) (raf * 1) 1 (raf * 1) wdc))) woP ((@Rules.nat_rules (z ^ 40)).2 wgT);
    let wpl := endLT whH whI 0 (sumW (testLT whJ whL wpe) (sumW (testLE whJ (plusW whK) wdC) whM)) rfl;
    let wpm := @chainSW wad (rah * raa) (ral) ((@Rules.mul_rules false (rah) (raa)).1 (@chainSW wad (rac ^ 44) (rah) wdx (@RealTerm.eqGe (rah) (rac ^ 44) wdA)) woP) (@RealTerm.eqGe (ral) (rah * raa) wdD);
    let wpn := @Rules.compareLe false false false 0 0 (ral) (rad) wpm (endLE (plusW whK) whI 0 (sumW whM (testLE (nM whL) whH (endLE (minusW (start whU)) whV 4 (sumW (testLT (sM kQ5 (minusW whW)) (sP 5 (plusW (start whU))) wdg) (mulW 122190332010582695215103
       (testLT whV (plusW whW) wag))) rfl))) rfl);
    let wpo := @RealTerm.notLe (rad) whD (@revLe (@RealTerm.le (rad) whD) whE (@RealTerm.add wbu (@RealTerm.scale 1 waP)) (@Rules.compareLe false false false 0 1 (rad) (raf * raa) wpl) (endLT (aP (plusW whT) (sP 1 (plusW (step whT)))) (minusW (start whO)) 99
       (sumW (sumW (sumW (mulW 99 (testLE (minusW whR) (plusW (start whO)) wpn)) (sumW (mulW 483570327845851669463039929 (testLT (Pack.zeroM (Pack.Env.mk kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26
       (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 (Pack.up kQ26 1))))))))))))) whO)) whY wag)) (testLT (sM 100 (minusW (step whT))) (sP 70 whY) wbi.2))) (sumW (mulW 99 (testRev (minusW (step whR)) (plusW whR) whZ)) (sumW (mulW 99
       (testEq (minusW (step whQ)) (sP 40 wia) wcQ.2.1)) (mulW 99 (testRev (sM 44 (minusW (step whS))) (plusW whQ) wdv.2.1))))) (sumW (sumW (mulW 99 (testEq (minusW whT) (plusW (step whP)) wde)) (sumW (mulW 99 (testRev (minusW whP) (plusW (step whR)) wdB))
       (mulW 399 (testLT (sM 65536 (minusW whS)) (aP wia (sP 1048576 whY)) wcO)))) (sumW (mulW 99 (testEq (minusW (step whP)) (aP (plusW whX) (plusW (step whQ))) wcY)) (sumW (mulW 99 (testRev (aM (minusW whX) (minusW whQ)) (plusW whP) wdy)) (mulW 26214399
       (testLT (sM kQ8 (minusW (step whX))) (plusW whS) weE)))))) rfl));
    let wpp := @Rules.compareLe false false false 0 2 (rad + 1) (rah * raa) wat (endLE (plusW wgY) (sM 4 (minusW whh)) 34 (sumW (sumW (sumW (sumW (mulW 64977810932713687538034630703966927704772922788505898844124 (testLT whi whm wag)) (sumW (mulW kQ56 (testRev
       whi (plusW (step whk)) wbd)) (mulW 4295032831 (testLT (sM 100 (minusW (step whj))) (sP 70 whm) wbi.2)))) (sumW (sumW (mulW kQ57 (testLT (minusW whf) (plusW whd) web)) (mulW 6553599 (testRev (minusW whb) (plusW (step whb)) wfN))) (sumW (mulW 6553599
       (testRev (minusW (step wha)) (plusW whb) wcm.2.1)) (mulW 34 (testEq (minusW wgY) (aP (plusW wgX) whm) war))))) (sumW (sumW (mulW kQ58 (testRev (aM (minusW (start wgW)) whn) (plusW (step wgX)) waC)) (sumW (mulW 139 (testEq (minusW wgX) (aP (plusW whl)
       (plusW whk)) wdE)) (mulW kQ58 (testRev (minusW whj) (plusW (start wgW)) wed)))) (sumW (sumW (mulW 139 (testEq (minusW whl) who wdf)) (mulW 139 (testEq (minusW whk) (plusW whh) wdD))) (sumW (mulW kQ58 (testRev (sM 8 (minusW (step whg))) (plusW whj) wef))
       (mulW kQ59 (testRev (minusW (step whe)) (plusW (step whg)) weg)))))) (sumW (sumW (sumW (mulW 1014120480182583521197362564300799 (testRev (sM 53 (minusW whg)) (plusW (step whc)) wfY.2.1)) (sumW (mulW kQ57 (testLE (sM 1048576 (minusW (step wgX))) (plusW
       whf) wek)) (mulW kQ59 (testLT (sM 65536 (minusW (step whc))) (aP (plusW (step whe)) whp) wgk)))) (sumW (sumW (mulW 53748385449676926623460215907942399 (testLT (sM 65536 (minusW (step whf))) (aP (plusW whg) whp) wcO)) (mulW kQ60 (testLT (sM 65536 (minusW
       (step whd))) (aP (plusW whe) whp) weo))) (sumW (mulW 28147497671065599 (testLT (sM 65536 (minusW whd)) (aP (plusW (step whd)) whp) wep)) (mulW kQ60 (testRev (aM (minusW whe) whq) (plusW wha) whr))))) (sumW (sumW (sumW (mulW 6553599 (testLT (sM 65536
       (minusW wha)) (aP (plusW (step wha)) whp) wht)) (mulW 6553599 (testRev (aM (minusW (step whb)) whq) (plusW (step wgY)) wpi))) (sumW (mulW 99 (testLT (sM 65536 (minusW (step wgY))) (aP (plusW wgZ) whp) (((@Rules.log_rules false (raa * Rules.L false
       2)).2).1 (whv.1 weu wbk)))) (mulW kQ56 (testLT (minusW (step whk)) (aP (plusW (step wgZ)) (sP 1 (plusW (step whj)))) why)))) (sumW (sumW (mulW 3522454188830027063195088709742913126399 (testLT (sM kQ8 whn) (plusW (step whf)) weE)) (mulW 9 (testLT (sM 10
       (minusW wgZ)) (sP 7 (plusW whc)) wpj))) (sumW (mulW 69 (testLE (minusW whc) who wpk)) (mulW 104 (testLT (sM 2 (minusW (step whh))) (plusW wgX) wpo))))))) rfl);
    let wpq := @Rules.compareLe false false false 0 0 (rad) (rad + 1) wpl (endLE wap (minusW wan) 0 (sumW was (testLE (nM waq) wam wip)) rfl);
    let wpr := @RealTerm.notLe (rad + 1) wie (@revLe (@RealTerm.le (rad + 1) wie) waG (@RealTerm.add wbu (@RealTerm.scale 2 waP)) (@Rules.compareLe false false false 0 2 (rad + 1) (raf * raa) wat) (endLT (aP (plusW (step wik)) (sP 2 (plusW wil))) (minusW wig)
       49 (sumW (sumW (sumW (mulW 49 (testLE (minusW (step wii)) (plusW (start wif)) wpn)) (sumW (mulW 241785163922925834731519929 (testLT (Pack.zeroM (Pack.Env.mk kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28
       (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 1)))))))))))))) wif)) (plusW wim) wag)) (testLT (sM 100 (minusW wil)) (sP 70 (plusW wim)) wbi.2))) (sumW (mulW 49 (testRev (minusW wij)
       (plusW (step wii)) whZ)) (sumW (mulW 49 (testEq (minusW wii) (sP 40 (plusW wik)) wcQ.2.1)) (mulW 49 (testRev (sM 44 (minusW wik)) (plusW (step wih)) wdv.2.1))))) (sumW (sumW (mulW 49 (testEq (minusW (step wik)) (plusW wih) wde)) (sumW (mulW 49 (testRev
       (minusW (step wig)) (plusW wij) wdB)) (mulW 199 (testLT (sM 65536 (minusW (step wij))) (aP (plusW wik) (sP 1048576 (plusW wim))) wcO)))) (sumW (sumW (mulW 49 (testEq (minusW wih) (aP (plusW (step wil)) (plusW wii)) wcY)) (mulW 49 (testRev (aM (minusW
       (step wil)) (minusW (step wih))) (plusW (step wig)) wdy))) (sumW (mulW 13107199 (testLT (sM kQ8 (minusW wim)) (plusW (step wij)) weE)) (mulW 49 (testLE (minusW (start wif)) (plusW wig) wpq)))))) rfl));
    let wps := @Project.posLt wbT (@RealTerm.scale 4 (raj)) (@RealTerm.add (rad) 1) (@RealTerm.scale 4 (Rules.L false (rab + 1) * raj)) (@RealTerm.add (rad * Rules.L false (rab + 1)) wbT) (@Monomial.Proof.scale wbT 4 (raj) (Rules.L false (rab + 1) * raj) wge)
       (@Monomial.Proof.add wbT (rad) 1 (rad * Rules.L false (rab + 1)) wbT wgd (@Monomial.Proof.join (Rules.L false (rab + 1) * 1) wbT (Rules.L false (rab + 1) * 1) (@Monomial.Proof.merge wbT 1 (Rules.L false (rab + 1) * 1) 1 (Rules.L false (rab + 1) * 1) wga
       weN wgc) wga)) wgS (endLT (sP 4 (plusW (step wic))) (aM (minusW wib) (minusW wid)) 0 (sumW (testEq (minusW (step wib)) (aP (plusW wib) (plusW wid)) war) (sumW (mulW 3 (testEq (minusW (step wic)) (plusW wic) wdf)) (testLT (sM 4 (minusW wic)) (plusW (step
       wib)) wpr))) rfl);
    let wpt := @RealTerm.notLe (rac * rak) wiy (@revLe (@RealTerm.le (rac * rak) wiy) waL (@RealTerm.add wiz wiA) (@Rules.compareLe false false false 0 3 (rac * rak) (Rules.L false (rab + 1) * (rah * raa)) woX) (endLT (aP (plusW wiD) (sP 3 (plusW (step wiM))))
       (minusW wiG) 26214399 (sumW (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW (step wiN))) (plusW wiK) ((@Asym.costSpecs wbX 1048576 wbU (@Asym.envelopeRight wbX wbS wbV wej)).1))) (sumW (mulW 3965930843061137274782711571025658545726381501209640959
       (testLT (Pack.zeroM (Pack.Env.mk kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30
       (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 1)))))))))))))))))))))))))) wiB)) (plusW wiO) wag)) (mulW 786431 (testLT (sM 100 (minusW (step
       wiM))) (sP 70 (plusW wiO)) wbi.2)))) (sumW (mulW kQ61 (testLT (minusW wiK) (plusW wiI) web)) (sumW (mulW 26214399 (testRev (minusW (step wiF)) (plusW (step wiG)) wfN)) (mulW kQ62 (testRev (aM (minusW (start wiB)) (minusW wiO)) (plusW (step wiC))
       waC))))) (sumW (sumW (mulW kQ62 (testRev (minusW wiN) (plusW (start wiB)) wed)) (sumW (mulW 26214399 (testEq (minusW (step wiD)) (plusW (step wiK)) whZ)) (mulW kQ62 (testRev (sM 8 (minusW wiM)) (plusW wiN) wef)))) (sumW (mulW kQ63 (testRev (minusW (step
       wiJ)) (plusW wiM) weg)) (sumW (mulW 61897001964269000001060863999 (testRev (sM 53 wiP) (plusW (step wiH)) wfY.2.1)) (mulW 26214399 (testEq (minusW wiH) (sP 44 wiQ) wdv.2.1)))))) (sumW (sumW (sumW (mulW 26214399 (testRev (minusW wiF) (plusW wiG) wei))
       (sumW (mulW 26214399 (testRev (minusW wiD) (plusW wiE) (@Rules.compareEq false (Rules.L false (rab + 1) * ral) (Rules.L false (rab + 1) * (rah * raa)) wgh))) (mulW 26214399 (testEq (minusW (step wiK)) (plusW wiC) wdB)))) (sumW (mulW 112589990684262374
       (testLE (sM 1048576 (minusW (step wiC))) (plusW wiK) wek)) (sumW (mulW kQ63 (testLT (sM 65536 (minusW (step wiH))) (aP (plusW (step wiJ)) wiR) wgk)) (mulW 3280541104106257000055098572799 (testLT (sM 65536 (minusW wiL)) (aP wiQ wiR) wcO))))) (sumW (sumW
       (mulW 26214399 (testLT (sM 65536 (minusW (step wiI))) (aP (plusW wiJ) wiR) weo)) (sumW (mulW kQ64 (testLT (sM 65536 (minusW wiI)) (aP (plusW (step wiI)) wiR) wep)) (mulW 26214399 (testRev (aM (minusW wiJ) (minusW (step wiG))) (plusW (step wiE)) woR))))
       (sumW (sumW (mulW 26214399 (testRev (aM wiP (minusW (step wiE))) (plusW wiF) woT)) (mulW 26214399 (testEq (minusW wiC) (aP (plusW (step wiF)) (plusW wiH)) wdy))) (sumW (mulW 214993541798707658755610940067020799 (testLT (sM kQ8 (minusW wiO)) (plusW wiL)
       weE)) (mulW 26214399 (testEq (minusW wiE) (aP (plusW (step wiN)) (plusW (step wiD))) (wiS.2.2.2.2.2.2.2.2.2.2.1 (wiS.1 wgS wpm))))))))) rfl));
    let wpu := @RealTerm.notLe (rac * rak) wjI (@revLe (@RealTerm.le (rac * rak) wjI) waL (@RealTerm.add wgU wiA) (@Rules.compareLe false false false 0 3 (rac * rak) (raa * Rules.L false 2) woX) (endLT (aP (plusW (step wjM)) (sP 3 (plusW wjU))) (minusW wjL)
       26214399 (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW wjS) (plusW wjR) wcM)) (mulW kQ65 (testLT (Pack.zeroM (Pack.Env.mk kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up
       kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 1))))))))))))))))))))) wjK)) wjV wag))) (sumW (mulW 786431 (testLT (sM 100
       (minusW wjU)) (sP 70 wjV) wbi.2)) (sumW (mulW kQ61 (testLT (minusW (step wjP)) (plusW (step wjN)) web)) (mulW kQ66 (testRev (aM (minusW (start wjK)) wjW) (plusW (step wjL)) waC))))) (sumW (sumW (mulW kQ66 (testRev (minusW (step wjT)) (plusW (start wjK))
       wed)) (mulW kQ66 (testRev (sM 8 (minusW (step wjS))) (plusW (step wjT)) wef))) (sumW (mulW kQ67 (testRev (minusW wjP) (plusW (step wjS)) weg)) (sumW (mulW kQ68 (testRev (sM 53 (minusW wjR)) (plusW wjN) wfY.2.1)) (mulW 26214399 (testRev (minusW wjT)
       (plusW wjL) wei)))))) (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW wjQ)) (plusW wjS) ((@Asym.costSpecs wbQ 1048576 wbH (@Asym.envelopeRight wbQ wbG wbI wcg)).1))) (mulW kQ61 (testLE (sM 1048576 (minusW (step wjL))) (plusW (step wjP)) wek)))
       (sumW (mulW kQ67 (testLT (sM 65536 (minusW wjN)) (aP (plusW wjP) wjX) wgk)) (sumW (mulW kQ69 (testLT (sM 65536 (minusW (step wjQ))) (aP (plusW wjR) wjX) wcO)) (mulW 26214399 (testLT (sM 65536 (minusW wjO)) (aP (plusW (step wjO)) wjX) weo))))) (sumW
       (sumW (mulW kQ64 (testLT (sM 65536 (minusW (step wjN))) (aP (plusW wjO) wjX) wep)) (mulW 26214399 (testRev (aM (minusW (step wjO)) (minusW wjM)) (plusW (step wjR)) woR))) (sumW (mulW 26214399 (testEq (minusW (step wjM)) (aP (plusW wjM) (plusW wjQ))
       wpi)) (sumW (mulW 26214399 (testRev (aM (minusW wjR) (minusW (step wjR))) (plusW wjT) woT)) (mulW kQ70 (testLT (sM kQ8 wjW) (plusW (step wjQ)) weE))))))) rfl));
    let wpv := sumW (sumW (sumW (mulW 9830399 (testEq (minusW wkk) (plusW wkc) wdB)) (mulW kQ34 (testLE (sM 1048576 (minusW (step wkc))) (plusW (step wkj)) wek))) (sumW (mulW kQ36 (testLT (sM 65536 (minusW wkh)) (aP (plusW wkj) wks) wgk)) (mulW
       80622578174515389935190967674470399 (testLT (sM 65536 (minusW (step wkk))) (aP (plusW wkl) wks) wcO)))) (sumW (sumW (mulW kQ37 (testLT (sM 65536 (minusW wki)) (aP (plusW (step wki)) wks) weo)) (mulW 42221246506598399 (testLT (sM 65536 (minusW (step
       wkh))) (aP (plusW wki) wks) wep))) (sumW (mulW kQ37 (testRev (aM (minusW (step wki)) wko) (plusW (step wkd)) woR)) (mulW kQ37 (testRev (aM (minusW wkl) (minusW (step wkd))) (plusW wke) woT))));
    let wpw := sumW (sumW (mulW 9830399 (testEq (minusW wkc) (aP (plusW (step wke)) (plusW (step wkg))) wdy)) (mulW 5283681283245040594792675257514092134399 (testLT (sM kQ8 (minusW wkr)) (plusW (step wkk)) weE))) (sumW (mulW 9830399 (testLT (sM 65536 (minusW
       wka)) (aP (plusW wkb) wks) weF)) (mulW kQ37 (testEq (minusW (step wka)) (aP wku (plusW wka)) woV)));
    let wpx := mulW 149 (testLE (minusW wkg) wkv wpk);
    let wpy := mulW 99 (testLE (minusW (step wkH)) (plusW (start wkE)) wpn);
    let wpz := mulW 99 (testLE (minusW (start wkE)) (plusW wkF) wpq);
    let wpA := @RealTerm.notLe (rad + 1) wkA (@revLe wkB waG wkC wkD (endLT wkL (minusW wkF) 99 (sumW (sumW (sumW wpy wkN) wkO) (sumW wkP (sumW wkQ (sumW wkR wpz)))) rfl));
    let wpB := sumW (sumW (sumW (mulW 1966079 (testEq (minusW (step wlf)) (plusW (step wkW)) wdB)) (mulW kQ40 (testLE (sM 1048576 (minusW wkX)) (plusW wlf) wek))) (sumW (mulW kQ42 (testLT (sM 65536 (minusW (step wlc))) (aP (plusW (step wle)) wln) wgk)) (mulW
       16124515634903077987038193534894079 (testLT (sM 65536 (minusW wlg)) (aP wlq wln) wcO)))) (sumW (sumW (mulW kQ43 (testLT (sM 65536 (minusW (step wld))) (aP (plusW wle) wln) weo)) (mulW 8444249301319679 (testLT (sM 65536 (minusW wld)) (aP (plusW (step
       wld)) wln) wep))) (sumW (mulW kQ43 (testRev (aM (minusW wle) (minusW wlb)) (plusW wkZ) woR)) (mulW kQ43 (testRev (aM wlp (minusW wkZ)) (plusW (step wkZ)) woT))));
    let wpC := sumW (sumW (mulW 1966079 (testEq (minusW (step wkW)) (aP (plusW wla) (plusW wlc)) wdy)) (mulW 1056736256649008118958535051502818426879 (testLT (sM kQ8 wlo) (plusW wlg) weE))) (sumW (mulW 1966079 (testLT (sM 65536 (minusW (step wkU))) (aP (plusW
       (step wkV)) wln) weF)) (mulW kQ43 (testEq (minusW wkV) (aP (plusW wlb) (plusW (step wkU))) woV)));
    let wpD := mulW 29 (testLE (minusW (step wlb)) (plusW wlj) wpk);
    let wpE := sumW (sumW (mulW kQ45 (testLE (sM 1048576 (minusW (step wlA))) (plusW (step wlJ)) wek)) (sumW (mulW kQ47 (testLT (sM 65536 (minusW wlH)) (aP (plusW wlJ) wlP) wgk)) (mulW 10749677089935385324692129023262719 (testLT (sM 65536 (minusW (step wlK)))
       (aP (plusW wlL) wlP) wcO)))) (sumW (sumW (mulW kQ48 (testLT (sM 65536 (minusW wlI)) (aP (plusW (step wlI)) wlP) weo)) (mulW 5629499534213119 (testLT (sM 65536 (minusW (step wlH))) (aP (plusW wlI) wlP) wep))) (sumW (mulW kQ48 (testRev (aM (minusW (step
       wlI)) wlF) (plusW (step wlB)) woR)) (mulW kQ48 (testRev (aM (minusW wlL) (minusW (step wlB))) (plusW wlD) woT))));
    let wpF := sumW (sumW (mulW 1310719 (testEq (minusW wlA) (aP (plusW (step wlD)) (plusW (step wlG))) wdy)) (mulW 704490837766005412639023367668545617919 (testLT (sM kQ8 wlR) (plusW (step wlK)) weE))) (sumW (mulW 1310719 (testLT (sM 65536 (minusW wly)) (aP
       (plusW wlz) wlP) weF)) (mulW kQ48 (testEq (minusW (step wly)) (aP wlQ (plusW wly)) woV)));
    let wpG := sumW (mulW 19 (testLE (minusW wlG) (plusW wlM) wpk)) (mulW 1310719 (testLE (minusW wlz) (aP (plusW wlK) (sP 2 wlT)) wpp));
    let wpH := mulW 4 (testLT (sM 4 (minusW wlM)) (plusW wlB) wpr);
    let wpI := @Rules.compareLe false false false 0 1 (rad) (rah * raa) wpl (endLE (plusW wmu) (sM 2 (minusW (step wmu))) 0 (sumW (sumW (mulW 1 (testEq (minusW wmu) (aP (plusW wmw) (plusW (step wmv))) wdE)) (mulW 1 (testEq (minusW wmw) (plusW wmv) wdf))) (sumW
       (mulW 1 (testEq (minusW (step wmv)) (plusW (step wmu)) wdD)) (testLT (sM 2 (minusW wmv)) (plusW wmu) wpo))) rfl);
    let wpJ := sumW (mulW 99 (testRev (aM (minusW (start waQ)) (minusW waU)) (plusW (step waT)) woR)) (mulW 99 (testRev (aM (minusW waT) (minusW (step waT))) (plusW (step waU)) woT));
    let wpK := mulW 99 (testEq (minusW waS) (aP (plusW waU) (plusW waR)) woV);
    let wpL := @RealTerm.notLe (rad + 1) wkA (@revLe wkB waG wkC wkD (endLT wkL (minusW wkF) 99 (sumW (sumW (sumW wpz wkN) wkO) (sumW wkP (sumW wkQ (sumW wkR wpy)))) rfl));
    @splitGuard (raa * Rules.L false A) wad (fun hB9464 =>
    let wpM := @Rules.compareLt false false false 0 3 (rac * rak) (raa * Rules.L false (rad + 1)) woX (endLT (plusW wfC) (sM 8 (minusW (step wfu))) 4 (sumW (sumW (sumW (sumW (sumW (mulW 363875344630112344099181299685655061444995994661340507274759 (testLT
       (Pack.zeroM wfD) (plusW wfK) wag)) (sumW (mulW 72154270931 (testLT (sM 100 wfL) (sP 70 (plusW wfK)) wbi.2)) (mulW kQ71 (testLT (minusW (step wfF)) (plusW wfE) web)))) (sumW (mulW 39 (testRev (minusW wfC) (plusW (step wfC)) wev.2)) (sumW (mulW 39 (testEq
       (minusW wfB) wfM wfN)) (mulW 39 (testEq (minusW wfz) (plusW wfx) wfO.2.2.1))))) (sumW (sumW (mulW 39 (testEq (minusW wfy) (plusW wfw) wfP.2.2.1)) (sumW (mulW 39 (testEq (minusW (step wfv)) (plusW (step wfu)) wfQ)) (mulW 39 (testEq (minusW wfv) wfR
       wfS)))) (sumW (sumW (mulW kQ72 (testRev (aM (minusW (step wfr)) (minusW wfK)) (plusW wfu) waC)) (mulW kQ72 (testRev (minusW wfq) (plusW (step wfr)) wed))) (sumW (mulW 199 (testEq (minusW (step wfJ)) (plusW wfJ) wfT)) (mulW 36700159 (testRev (minusW wfp)
       (plusW (step wfj)) wfU)))))) (sumW (sumW (sumW (mulW kQ72 (testRev (sM 8 (minusW (step wfp))) (plusW wfq) wef)) (sumW (mulW kQ73 (testRev (minusW wfo) (plusW (step wfp)) weg)) (mulW 199 (testEq (minusW wfI) wfV wfW)))) (sumW (sumW (mulW
       5679068499322271291803855864463159 (testRev (sM 53 wfX) wfV wfY.2.1)) (mulW 36700159 (testRev (sM 40 wfX) (plusW wfn) wcQ.2.1))) (sumW (mulW 36700119 (testEq (minusW (step wfm)) (sP 44 wfZ) wdv.2.1)) (mulW kQ74 (testRev (minusW (step wfk)) (plusW wfA)
       wei))))) (sumW (sumW (mulW 239 (testEq (minusW (step wft)) (aP (plusW wfm) (plusW (step wfl))) wgg)) (sumW (mulW 239 (testEq (minusW (step wfl)) (plusW wfl) wgh)) (mulW 36700159 (testRev (minusW wfj) (plusW wfp) wde)))) (sumW (sumW (mulW 36700119
       (testEq (minusW (step wfo)) (plusW (start wfi)) wdB)) (mulW 199 (testEq (minusW (step wfH)) (sP 3 (plusW wfH)) wcF))) (sumW (mulW 599 (testEq (minusW wfH) wgi wcE)) (mulW kQ71 (testLE (sM 1048576 (minusW wfu)) (plusW (step wfF)) wek))))))) (sumW (sumW
       (sumW (sumW (mulW 39 (testLT (minusW (step wfC)) (plusW (step wfB)) woY)) (sumW (mulW kQ73 (testLT (sM 65536 (minusW (step wfn))) (aP (plusW wfo) wgj) wgk)) (mulW 39 (testEq (minusW (step wfB)) (aP (plusW wfB) (plusW (step wfA))) woZ)))) (sumW (mulW
       300990630464080378465606765848812919 (testLT (sM 65536 (minusW wfG)) (aP wfZ wgj) wcO)) (sumW (mulW kQ74 (testLT (sM 65536 (minusW (step wfE))) (aP (plusW wfF) wgj) weo)) (mulW 157625815159275519 (testLT (sM 65536 (minusW wfE)) (aP (plusW (step wfE))
       wgj) wep))))) (sumW (sumW (mulW kQ74 (testRev (aM (minusW wfF) (minusW wfB)) (plusW (step wfw)) woR)) (sumW (mulW kQ74 (testRev (aM wfX (minusW (step wfw))) (plusW (step wfk)) woT)) (mulW 39 (testEq (minusW (step wfA)) (aP (plusW (step wfz)) (plusW
       wfz)) wpa)))) (sumW (sumW (mulW 39 (testEq (minusW (step wfz)) (aP (plusW wfy) (plusW (step wfx))) wpc)) (mulW 39 (testEq (minusW (step wfx)) (aP (plusW (step wfv)) (plusW wfv)) wpd))) (sumW (mulW 36700159 (testRev (aM (minusW (step wfy)) (minusW wfn))
       (plusW wfj) wcY)) (mulW 36700119 (testEq (minusW (start wfi)) (aP wfM (plusW (step wfm))) wdy)))))) (sumW (sumW (sumW (mulW 199 (testEq (minusW wfJ) (aP (plusW wfI) (plusW (step wfH))) wgq)) (sumW (mulW 19725721958093971683122005006667840225279 (testLT
       (sM kQ8 (minusW wfK)) (plusW wfG) weE)) (mulW 199 (testLE (minusW wfr) (aP (plusW (step wfJ)) (sP 1 wgi)) wgx)))) (sumW (sumW (mulW 36700119 (testLT (sM 65536 (minusW wfs)) (aP (plusW wft) wgj) weF)) (mulW kQ74 (testEq (minusW (step wfs)) (aP (plusW
       wfB) (plusW wfs)) woV))) (sumW (mulW 36700159 (testRev (aM (minusW (step wfq)) (minusW (step wfj))) (plusW wfk) wpg)) (mulW 559 (testLT (sM 65536 (minusW wfk)) (aP (plusW wfm) wgj) wph))))) (sumW (sumW (mulW 36700119 (testLE (minusW wft) (aP (plusW
       (step wfo)) (sP 2 wgi)) wpp)) (sumW (mulW 199 (testLT (sM 4 (minusW wfm)) (aP wfR (plusW wfr)) wps)) (mulW 39 (testLE (minusW wfx) (Pack.zeroP wfD) hB9464)))) (sumW (sumW (mulW 36700159 (testLT (aM (minusW wfG) (sM 5 wfL)) (plusW (step wfq)) wix)) (mulW
       29 (testLT (sM 8 (minusW wfl)) (plusW wfC) wpt))) (sumW (mulW kQ74 (testLE (minusW wfA) (aP (plusW (step wfs)) (sP 3 wgi)) (@Rules.compareLe false false false 0 3 (rac * rak) (raa * Rules.L false (rad + 1)) woX (endLE wjm (sM 8 (minusW (step wjc))) 124
       (sumW (sumW (sumW (sumW (sumW (mulW 129945707038319722230680767987976448909130405389928127527839 (testLT wjo (plusW wjw) wag)) (sumW (mulW kQ75 (testRev wjo (plusW wjv) wbd)) (mulW 8588623887 (testLT (sM 100 (minusW wju)) (sP 70 (plusW wjw)) wbi.2))))
       (sumW (mulW kQ76 (testLT (minusW wjr) (plusW (step wjp)) web)) (sumW (mulW 999 (testRev (minusW (step wjl)) (plusW wjp) wev.2)) (mulW 999 (testEq (minusW wjk) wjx wfN))))) (sumW (sumW (mulW 13106199 (testRev (minusW wjh) wjx wcm.2.1)) (sumW (mulW 999
       (testEq (minusW (step wji)) (plusW (step wjf)) wfO.2.2.1)) (mulW 999 (testEq (minusW (step wjg)) (plusW wje) wfP.2.2.1)))) (sumW (sumW (mulW 999 (testEq (minusW (step wjd)) (plusW (step wjc)) wfQ)) (mulW 999 (testEq (minusW wjd) wjy wfS))) (sumW (mulW
       kQ77 (testRev (aM (minusW wjb) (minusW wjw)) (plusW wjc) waC)) (mulW kQ77 (testRev (minusW (step wiZ)) (plusW wjb) wed)))))) (sumW (sumW (sumW (mulW 399 (testEq (minusW (step wjv)) (plusW (step wju)) wfT)) (sumW (mulW 13107199 (testRev (minusW (step
       wiY)) (plusW wiU) wfU)) (mulW kQ77 (testRev (sM 8 (minusW wiZ)) (plusW (step wiZ)) wef)))) (sumW (mulW kQ78 (testRev (minusW wiY) (plusW wiZ) weg)) (sumW (mulW 399 (testEq (minusW (step wjt)) wjz wfW)) (mulW 2028086217860256369860362738073199 (testRev
       (sM 53 (minusW wjs)) wjz wfY.2.1))))) (sumW (sumW (mulW 13107199 (testRev (sM 40 (minusW wjs)) (plusW wiX) wcQ.2.1)) (sumW (mulW 699 (testRev (minusW (step wiW)) wjm weh)) (mulW 1399 (testEq (minusW (step wjb)) (aP (plusW wiW) (plusW (step wiV)))
       wgg)))) (sumW (sumW (mulW 1399 (testEq (minusW (step wiV)) (plusW wiV) wgh)) (mulW 13107199 (testRev (minusW (start wiT)) (plusW (step wiY)) wde))) (sumW (mulW 399 (testEq (minusW wjt) (sP 3 (plusW (step wjs))) wcF)) (mulW 1199 (testEq (minusW (step
       wjs)) (plusW wju) wcE))))))) (sumW (sumW (sumW (sumW (mulW kQ76 (testLE (sM 1048576 (minusW wjc)) (plusW wjr) wek)) (sumW (mulW 999 (testLT (minusW wjp) (plusW (step wjk)) woY)) (mulW kQ78 (testLT (sM 65536 (minusW (step wiX))) (aP (plusW wiY) wjA)
       wgk)))) (sumW (mulW 999 (testEq (minusW (step wjk)) (aP (plusW wjk) (plusW (step wjj))) woZ)) (sumW (mulW 107488569546593587602599225642167599 (testLT (sM 65536 wjB) (aP (plusW wjs) wjA) wcO)) (mulW kQ75 (testLT (sM 65536 (minusW wjq)) (aP (plusW (step
       wjq)) wjA) weo))))) (sumW (sumW (mulW 56290700374835199 (testLT (sM 65536 (minusW (step wjp))) (aP (plusW wjq) wjA) wep)) (sumW (mulW kQ75 (testRev (aM (minusW (step wjq)) (minusW (step wje))) (plusW wjf) whr)) (mulW 13106199 (testLT (sM 65536 (minusW
       wjf)) (aP (plusW wjh) wjA) wht)))) (sumW (sumW (mulW 999 (testEq (minusW (step wjj)) (aP (plusW wjj) (plusW (step wji))) wpa)) (mulW 999 (testEq (minusW wjj) (aP (plusW (step wjg)) (plusW wjg)) wpc))) (sumW (mulW 999 (testEq (minusW wjg) (aP (plusW
       (step wjd)) (plusW wjd)) wpd)) (mulW 13107199 (testRev (aM (minusW (step wjh)) (minusW wiX)) (plusW (start wiT)) wcY)))))) (sumW (sumW (sumW (mulW 399 (testEq (minusW (step wju)) (aP (plusW (step wjt)) (plusW wjt)) wgq)) (sumW (mulW kQ75 (testLT (minusW
       wjv) (aP (plusW (step wje)) wjC) why)) (mulW 7044370893805557357123942851685108940799 (testLT (sM kQ8 (minusW wjw)) (plusW (step wjr)) weE)))) (sumW (mulW 399 (testLE (minusW (step wja)) (aP (plusW (step wjv)) wjC) wgx)) (sumW (mulW 13107199 (testRev
       (aM (minusW wja) (minusW wiU)) (plusW (step wiU)) wpg)) (mulW 199 (testLT (sM 65536 (minusW (step wiU))) (aP (plusW wiW) wjA) wph))))) (sumW (sumW (mulW 99 (testLT (sM 10 (minusW wje)) (sP 7 (plusW wjl)) wpj)) (sumW (mulW 699 (testLE (minusW wjl) (plusW
       wji) (@Project.posLe (raa) 1 (rae) (raa) (rae * raa) whC wjF woP (whs.2 wck)))) (mulW 699 (testLE (minusW wji) (plusW (step wiW)) (@Project.posLe (raa) (rae) (rac * rae) (rae * raa) (rac * (rae * raa)) wjF (@Monomial.Proof.join (raa * (rac * rae)) (rac
       * (rae * raa)) (rac * (rae * (raa * 1))) (@Monomial.Proof.merge (raa) (rac * rae) (raa * 1) (rac * (rae * 1)) (rac * (rae * (raa * 1))) whz wjH (@Monomial.Proof.takeR (rac) (raa * 1) (rae * 1) (rae * (raa * 1)) wjD)) (@Monomial.Proof.merge (rac) (rae *
       raa) (rac * 1) (rae * (raa * 1)) (rac * (rae * (raa * 1))) wjG wjE (@Monomial.Proof.takeL (rac) 1 (rae * (raa * 1)) (rae * (raa * 1)) (@Monomial.Proof.left (rae * (raa * 1)))))) woP (@Project.posLe (rae) 1 (rac) (rae) (rac * rae) weO
       (@Monomial.Proof.join (rae * rac) (rac * rae) (rac * (rae * 1)) (@Monomial.Proof.merge (rae) (rac) (rae * 1) (rac * 1) (rac * (rae * 1)) weJ wjG (@Monomial.Proof.takeR (rac) (rae * 1) 1 (rae * 1) weL)) wjH) wck (wem.2 wcW))))))) (sumW (sumW (mulW 399
       (testLT (sM 4 (minusW wiW)) (aP wjy (plusW (step wja))) wps)) (mulW 999 (testLE (minusW (step wjf)) (Pack.zeroP wjn) hB9464))) (sumW (mulW 13107199 (testLT (aM wjB (sM 5 (minusW wju))) (plusW wja) wix)) (mulW 174 (testLT (sM 8 (minusW wiV)) wjm
       wpt)))))))) rfl)))) (mulW 4 (testLT (sM 8 (minusW wfw)) (plusW wfC) wpu)))))))) rfl);
    let wpN := @Rules.compareLt false false false 0 1 (rad + 1) (rad) wat (endLT (plusW wlB) wlC 4 (sumW wlS (sumW wpE (sumW wpF (sumW wpG (sumW wpH (mulW kQ48 (testLT (minusW wlE) wlU wpM))))))) rfl);
    endW (sumW (sumW (sumW (mulW 99 (testLE (minusW waR) waW (@Rules.compareLe false false false 0 8 waG (rae) wdF (endLE (plusW wdK) wdT 174 (sumW wen (sumW woU (sumW (sumW woW (sumW weP (mulW kQ17 (testLT weQ weS wpM)))) (sumW (sumW (mulW 63999 (testLT
       (minusW wdK) wjY (@Rules.compareLt false false false 0 1 (rad + 1) (rah * raa) wat (endLT (plusW wkd) wkn 24 (sumW wkw (sumW wpv (sumW wpw (sumW (sumW wpx (mulW kQ37 (testLT (minusW wkf) wky wpM))) (sumW (mulW 24 (testLT wkz (plusW wkd) wpA)) (mulW
       9830399 (testLE (minusW wkb) wkS (@Rules.compareLe false false false 0 1 (rad + 1) (rah * raa) wat (endLE wkY wli 4 (sumW wlr (sumW wpB (sumW wpC (sumW (sumW wpD (mulW kQ43 (testLT wls wlt wpM))) (sumW (mulW 1966079 (testLT wlu wlw wpN)) (sumW (mulW
       1966079 (testLT wlV wlW (@Rules.compareLt false false false 0 1 (rad) (rah * raa) wpl (endLT (plusW wma) (sM 2 (minusW (step wmk))) 4 (sumW (sumW (sumW (sumW (sumW (mulW 9 (testLT (sM 65536 (minusW wme)) (aP (plusW (step wme)) wmp) wkt)) (mulW
       6497781093271368753803514958504886612477224036834709995514 (testLT (Pack.zeroM (Pack.Env.mk kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49
       (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49
       (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 (Pack.up kQ49 1))))))))))))))))))))))))))))))))) wlX)) wmo wag))) (sumW (mulW 1288503295 (testLT (sM 100 (minusW wmm)) (sP 70 wmo) wbi.2)) (mulW kQ79 (testLT (minusW wmi) (plusW wmg) web)))) (sumW (sumW (mulW
       655359 (testRev (minusW wmd) (plusW wme) wfN)) (mulW 4 (testEq (minusW (step wmb)) (aP (plusW wma) wmo) war))) (sumW (mulW kQ80 (testRev (aM (minusW wlY) wmq) (plusW wmb) waC)) (mulW 9 (testEq (minusW wma) (aP (plusW wmn) (plusW (step wmm))) wdE)))))
       (sumW (sumW (sumW (mulW kQ80 (testRev (minusW (step wml)) (plusW wlY) wed)) (mulW 9 (testEq (minusW wmn) (plusW wml) wdf))) (sumW (mulW 9 (testEq (minusW (step wmm)) (plusW (step wmk)) wdD)) (mulW kQ80 (testRev (sM 8 (minusW wmk)) (plusW (step wml))
       wef)))) (sumW (sumW (mulW kQ81 (testRev (minusW (step wmh)) (plusW wmk) weg)) (mulW 101412048018258352119736256430079 (testRev (sM 53 wmr) (plusW (step wmf)) wfY.2.1))) (sumW (mulW 655359 (testEq (minusW wmf) (sP 44 wms) wdv.2.1)) (mulW kQ82 (testRev
       (minusW (step wmc)) (plusW (step wmd)) wei)))))) (sumW (sumW (sumW (sumW (mulW 655359 (testEq (minusW (step wmi)) (plusW (step wma)) wdB)) (mulW kQ79 (testLE (sM 1048576 (minusW wmb)) (plusW wmi) wek))) (sumW (mulW kQ81 (testLT (sM 65536 (minusW (step
       wmf))) (aP (plusW (step wmh)) wmp) wgk)) (mulW 5374838544967692662346064511631359 (testLT (sM 65536 (minusW wmj)) (aP wms wmp) wcO)))) (sumW (sumW (mulW kQ82 (testLT (sM 65536 (minusW (step wmg))) (aP (plusW wmh) wmp) weo)) (mulW 2814749767106559
       (testLT (sM 65536 (minusW wmg)) (aP (plusW (step wmg)) wmp) wep))) (sumW (mulW kQ82 (testRev (aM (minusW wmh) (minusW wme)) (plusW wmc) woR)) (mulW kQ82 (testRev (aM wmr (minusW wmc)) (plusW (step wmc)) woT))))) (sumW (sumW (sumW (mulW 655359 (testEq
       (minusW (step wma)) (aP (plusW wmd) (plusW wmf)) wdy)) (mulW 352245418883002706319511683834272808959 (testLT (sM kQ8 wmq) (plusW wmj) weE))) (sumW (mulW 655359 (testLT (sM 65536 (minusW (step wlY))) (aP (plusW (step wlZ)) wmp) weF)) (mulW kQ82 (testEq
       (minusW wlZ) (aP (plusW wme) (plusW (step wlY))) woV)))) (sumW (sumW (mulW 9 (testLE (minusW (step wme)) (plusW wml) wpk)) (mulW 655359 (testLE (minusW (start wlX)) (aP (plusW (step wmi)) wmt) wpI))) (sumW (mulW 4 (testLT (sM 4 (minusW wml)) (plusW
       (step wmb)) wpr)) (sumW (mulW kQ82 (testLT (minusW (step wmd)) (aP (plusW wlZ) (sP 3 (plusW wmm))) wpM)) (mulW 655359 (testLT (minusW (step wlZ)) (aP (plusW (start wlX)) wmt) wpN)))))))) rfl)))) (mulW 4 (testLT wmx wkY wpA)))))))) rfl))))))))) rfl))))
       wmE) wmQ)))) rfl)))) wmS) wmT) (sumW wpJ (sumW wmU (sumW wpK (mulW 99 (testLT wmV wmW wpM)))))) rfl) (fun hB11480 =>
    let wpO := @RealTerm.notLe (rac * rak) wnG (@revLe (@RealTerm.le (rac * rak) wnG) waL (@RealTerm.add wnH wiA) (@Rules.compareLe false false false 0 3 (rac * rak) (raa * Rules.L false A) woX) (endLT (aP (plusW wnL) (sP 3 (plusW wnS))) (minusW wnJ) 26214399
       (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW wnQ) (plusW wnP) wcM)) (mulW kQ65 (testLT (Pack.zeroM (Pack.Env.mk kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32
       (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 (Pack.up kQ32 1))))))))))))))))))))) wnI)) wnT wag))) (sumW (mulW 786431 (testLT (sM 100 (minusW
       wnS)) (sP 70 wnT) wbi.2)) (sumW (mulW kQ61 (testLT (minusW wnO) (plusW wnM) web)) (mulW kQ66 (testRev (aM (minusW (start wnI)) wnU) (plusW (step wnJ)) waC))))) (sumW (sumW (mulW kQ66 (testRev (minusW (step wnR)) (plusW (start wnI)) wed)) (mulW kQ66
       (testRev (sM 8 (minusW (step wnQ))) (plusW (step wnR)) wef))) (sumW (mulW kQ67 (testRev (minusW (step wnN)) (plusW (step wnQ)) weg)) (sumW (mulW kQ68 (testRev (sM 53 wnV) (plusW (step wnL)) wfY.2.1)) (mulW 26214399 (testRev (minusW wnR) (plusW wnJ)
       wei)))))) (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW (step wnK))) (plusW wnQ) ((@Asym.costSpecs wbQ 1048576 wbL (@Asym.envelopeLeft wbQ wbM wbO wcG)).1))) (mulW kQ61 (testLE (sM 1048576 (minusW (step wnJ))) (plusW wnO) wek))) (sumW (mulW
       kQ67 (testLT (sM 65536 (minusW (step wnL))) (aP (plusW (step wnN)) wnW) wgk)) (sumW (mulW kQ69 (testLT (sM 65536 (minusW (step wnO))) (aP (plusW wnP) wnW) wcO)) (mulW 26214399 (testLT (sM 65536 (minusW (step wnM))) (aP (plusW wnN) wnW) weo))))) (sumW
       (sumW (mulW kQ64 (testLT (sM 65536 (minusW wnM)) (aP (plusW (step wnM)) wnW) wep)) (mulW 26214399 (testRev (aM (minusW wnN) (minusW wnK)) (plusW (step wnP)) woR))) (sumW (mulW 26214399 (testRev (aM wnV (minusW (step wnP))) (plusW wnR) woT)) (sumW (mulW
       kQ70 (testLT (sM kQ8 wnU) (plusW (step wnO)) weE)) (mulW 26214399 (testEq (minusW wnL) (aP (plusW wnK) (plusW (step wnK))) ((((((((((((@Rules.mul_rules false (raa) wbK).2).2).2).2).2).2).2).2).2).2).1 hB11480)))))))) rfl));
    let wpP := @Rules.compareLe false false false 0 3 (rac * rak) (raa * Rules.L false (rad + 1)) woX (endLE (plusW woo) (sM 8 (minusW wog)) 24 (sumW (sumW (sumW (sumW (sumW (mulW 94481940511 (testLT (sM 100 wou) (sP 70 wox) wbi.2)) (sumW (mulW
       1429509857554279595267684183648550648107853848804298745444159 (testLT woy wox wag)) (mulW kQ83 (testRev woy (plusW (step wov)) wbd)))) (sumW (mulW kQ84 (testLT (minusW (step woq)) (plusW wop) web)) (sumW (mulW 199 (testRev (minusW woo) (plusW (step
       woo)) wev.2)) (mulW 199 (testEq (minusW won) (plusW wol) wfN))))) (sumW (sumW (mulW 144178999 (testRev (minusW (step wok)) (plusW wol) wcm.2.1)) (sumW (mulW 199 (testEq (minusW (step wol)) (plusW woj) wfO.2.2.1)) (mulW 199 (testEq (minusW wok) (plusW
       (step woh)) wfP.2.2.1)))) (sumW (mulW 199 (testEq (minusW woh) (plusW wog) wfQ)) (sumW (mulW 199 (testEq (minusW (step wog)) (plusW wof) wfS)) (mulW kQ85 (testRev (aM (minusW (step woe)) woz) (plusW (step wof)) waC)))))) (sumW (sumW (sumW (mulW kQ85
       (testRev (minusW wod) (plusW (step woe)) wed)) (sumW (mulW 799 (testEq (minusW wow) (plusW wov) wfT)) (mulW 144179199 (testRev (minusW woc) (plusW wnY) wfU)))) (sumW (mulW kQ85 (testRev (sM 8 (minusW (step woc))) (plusW wod) wef)) (sumW (mulW kQ86
       (testRev (minusW (step wob)) (plusW (step woc)) weg)) (mulW 799 (testEq (minusW wot) (plusW wob) wfW))))) (sumW (sumW (mulW kQ87 (testRev (sM 53 woA) (plusW wob) wfY.2.1)) (sumW (mulW 144179199 (testRev (sM 40 woA) (plusW (step woa)) wcQ.2.1)) (mulW 999
       (testEq (minusW wof) (aP (plusW woa) (plusW (step wnZ))) wgg)))) (sumW (mulW 999 (testEq (minusW (step wnZ)) (plusW wnZ) wgh)) (sumW (mulW 144179199 (testRev (minusW (start wnX)) (plusW woc) wde)) (mulW 799 (testEq (minusW (step wos)) (sP 3 (plusW wos))
       wcF))))))) (sumW (sumW (sumW (sumW (mulW 2399 (testEq (minusW wos) woB wcE)) (sumW (mulW kQ84 (testLE (sM 1048576 (minusW (step wof))) (plusW (step woq)) wek)) (mulW 199 (testLT (minusW (step woo)) (plusW (step won)) woY)))) (sumW (mulW kQ86 (testLT (sM
       65536 (minusW wob)) (aP (plusW (step wob)) woC) wgk)) (sumW (mulW 199 (testEq (minusW (step won)) (aP (plusW won) (plusW (step wom))) woZ)) (mulW 1182462839622340332587260514402261599 (testLT (sM 65536 woD) (aP (plusW (step wor)) woC) wcO))))) (sumW
       (sumW (mulW kQ83 (testLT (sM 65536 (minusW (step wop))) (aP (plusW woq) woC) weo)) (sumW (mulW kQ88 (testLT (sM 65536 (minusW wop)) (aP (plusW (step wop)) woC) wep)) (mulW kQ83 (testRev (aM (minusW woq) (minusW woi)) (plusW (step woi)) whr)))) (sumW
       (mulW 144178999 (testLT (sM 65536 (minusW (step woi))) (aP (plusW (step wok)) woC) wht)) (sumW (mulW 199 (testEq (minusW (step wom)) (aP (plusW wom) (plusW (step wol))) wpa)) (mulW 199 (testEq (minusW wom) (aP (plusW wok) (plusW (step woj))) wpc))))))
       (sumW (sumW (sumW (mulW 199 (testEq (minusW (step woj)) (aP (plusW woh) (plusW (step wog))) wpd)) (sumW (mulW 144179199 (testRev (aM (minusW wol) (minusW (step woa))) (plusW (start wnX)) wcY)) (mulW 799 (testEq (minusW wov) (aP (plusW wot) (plusW (step
       wos))) wgq)))) (sumW (mulW kQ83 (testLT (minusW (step wov)) (aP (plusW woi) (sP 1 woB)) why)) (sumW (mulW 77493884657489696036438705071866760396799 (testLT (sM kQ8 woz) (plusW wor) weE)) (mulW 799 (testLE (minusW woe) (aP (plusW wow) (sP 1 woB))
       wgx))))) (sumW (sumW (mulW 144179199 (testRev (aM (minusW (step wod)) (minusW wnY)) (plusW (step wnY)) wpg)) (sumW (mulW 2199 (testLT (sM 65536 (minusW (step wnY))) (aP (plusW woa) woC) wph)) (mulW 799 (testLT (sM 4 (minusW woa)) (aP (plusW wof) (plusW
       woe)) wps)))) (sumW (sumW (mulW 144179199 (testLT (aM woD (sM 5 wou)) (plusW (step wod)) wix)) (mulW 124 (testLT (sM 8 (minusW wnZ)) (plusW woo) wpt))) (sumW (mulW 24 (testLT (sM 8 (minusW (step woh))) (plusW woo) wpu)) (mulW 24 (testLT (sM 8 (minusW
       woj)) (plusW woo) wpO)))))))) rfl);
    let wpQ := @Rules.compareLe false false false 0 1 (rad + 1) (rah * raa) wat (endLE wkY wli 4 (sumW wlr (sumW wpB (sumW wpC (sumW (sumW wpD (mulW 1966079 (testLE wlV wlW wpI))) (sumW (mulW kQ43 (testLE wls wlt wpP)) (sumW (mulW 1966079 (testLT wlu wlw
       (@Rules.compareLt false false false 0 1 (rad + 1) (rad) wat (endLT (plusW wlB) wlC 4 (sumW wlS (sumW wpE (sumW wpF (sumW wpG (sumW wpH (mulW kQ48 (testLE (minusW wlE) wlU wpP))))))) rfl)))) (mulW 4 (testLT wmx wkY wpL)))))))) rfl);
    let wpR := @Rules.compareLt false false false 0 3 (rac * rak) (raa * Rules.L false (rad + 1)) woX (endLT (plusW wnr) (sM 8 (minusW (step wnj))) 24 (sumW (sumW (sumW (sumW (sumW (mulW 283461681181 (testLT (sM 100 (minusW wnw)) (sP 70 wny) wbi.2)) (sumW
       (mulW 1429509857554279595267695599016518299392198576792568480397259 (testLT (Pack.zeroM (Pack.Env.mk kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53
       (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53
       (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53
       (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 (Pack.up kQ53 1))))))))))))))))))))))))))))))))))))))))))))))))))))) wmX)) wny wag)) (mulW kQ84 (testLT (minusW (step wnt)) (plusW wns) web)))) (sumW (mulW 199 (testRev
       (minusW wnr) (plusW (step wnr)) wev.2)) (sumW (mulW 199 (testEq (minusW wnq) wnz wfN)) (mulW 199 (testEq (minusW wno) (plusW wnm) wfO.2.2.1))))) (sumW (sumW (mulW 199 (testEq (minusW wnn) (plusW wnl) wfP.2.2.1)) (sumW (mulW 199 (testEq (minusW (step
       wnk)) (plusW (step wnj)) wfQ)) (mulW 199 (testEq (minusW wnk) wnA wfS)))) (sumW (sumW (mulW kQ85 (testRev (aM (minusW (step wng)) wnB) (plusW wnj) waC)) (mulW kQ85 (testRev (minusW wnf) (plusW (step wng)) wed))) (sumW (mulW 144179199 (testRev (minusW
       wne) (plusW (step wmY)) wfU)) (mulW kQ85 (testRev (sM 8 (minusW (step wne))) (plusW wnf) wef)))))) (sumW (sumW (sumW (mulW kQ86 (testRev (minusW wnd) (plusW (step wne)) weg)) (sumW (mulW 799 (testEq (minusW (step wnw)) wnC wfW)) (mulW kQ87 (testRev (sM
       53 wnD) wnC wfY.2.1)))) (sumW (mulW 144179199 (testRev (sM 40 wnD) (plusW wnc) wcQ.2.1)) (sumW (mulW 144178999 (testEq (minusW (step wnb)) (sP 44 wnE) wdv.2.1)) (mulW kQ83 (testRev (minusW (step wmZ)) (plusW wnp) wei))))) (sumW (sumW (mulW 999 (testEq
       (minusW (step wni)) (aP (plusW wnb) (plusW (step wna))) wgg)) (sumW (mulW 999 (testEq (minusW (step wna)) (plusW wna) wgh)) (mulW 144179199 (testRev (minusW wmY) (plusW wne) wde)))) (sumW (sumW (mulW 144178999 (testEq (minusW (step wnd)) (plusW (start
       wmX)) wdB)) (mulW 799 (testEq (minusW (step wnv)) (sP 3 (plusW wnv)) wcF))) (sumW (mulW 2399 (testEq (minusW wnv) (plusW wnw) wcE)) (mulW kQ84 (testLE (sM 1048576 (minusW wnj)) (plusW (step wnt)) wek))))))) (sumW (sumW (sumW (sumW (mulW 199 (testLT
       (minusW (step wnr)) (plusW (step wnq)) woY)) (sumW (mulW kQ86 (testLT (sM 65536 (minusW (step wnc))) (aP (plusW wnd) wnF) wgk)) (mulW 199 (testEq (minusW (step wnq)) (aP (plusW wnq) (plusW (step wnp))) woZ)))) (sumW (mulW
       1182462839622340332587269956973329599 (testLT (sM 65536 (minusW wnu)) (aP wnE wnF) wcO)) (sumW (mulW kQ83 (testLT (sM 65536 (minusW (step wns))) (aP (plusW wnt) wnF) weo)) (mulW kQ88 (testLT (sM 65536 (minusW wns)) (aP (plusW (step wns)) wnF) wep)))))
       (sumW (sumW (mulW kQ83 (testRev (aM (minusW wnt) (minusW wnq)) (plusW (step wnl)) woR)) (sumW (mulW kQ83 (testRev (aM wnD (minusW (step wnl))) (plusW (step wmZ)) woT)) (mulW 199 (testEq (minusW (step wnp)) (aP (plusW (step wno)) (plusW wno)) wpa))))
       (sumW (sumW (mulW 199 (testEq (minusW (step wno)) (aP (plusW wnn) (plusW (step wnm))) wpc)) (mulW 199 (testEq (minusW (step wnm)) (aP (plusW (step wnk)) (plusW wnk)) wpd))) (sumW (mulW 144179199 (testRev (aM (minusW (step wnn)) (minusW wnc)) (plusW wmY)
       wcY)) (mulW 144178999 (testEq (minusW (start wmX)) (aP wnz (plusW (step wnb))) wdy)))))) (sumW (sumW (sumW (mulW 799 (testEq (minusW wnx) (aP (plusW (step wnw)) (plusW (step wnv))) wgq)) (sumW (mulW 77493884657489696036439323900204272844799 (testLT (sM
       kQ8 wnB) (plusW wnu) weE)) (mulW 144178999 (testLT (sM 65536 (minusW wnh)) (aP (plusW wni) wnF) weF)))) (sumW (sumW (mulW kQ83 (testEq (minusW (step wnh)) (aP (plusW wnq) (plusW wnh)) woV)) (mulW 144179199 (testRev (aM (minusW (step wnf)) (minusW (step
       wmY))) (plusW wmZ) wpg))) (sumW (mulW 2199 (testLT (sM 65536 (minusW wmZ)) (aP (plusW wnb) wnF) wph)) (mulW 799 (testLT (sM 4 (minusW wnb)) (aP wnA (plusW wng)) wps))))) (sumW (sumW (mulW 144179199 (testLT (aM (minusW wnu) (sM 5 (minusW wnw))) (plusW
       (step wnf)) wix)) (sumW (mulW 124 (testLT (sM 8 (minusW wna)) (plusW wnr) wpt)) (mulW 24 (testLT (sM 8 (minusW wnl)) (plusW wnr) wpu)))) (sumW (sumW (mulW 24 (testLT (sM 8 (minusW wnm)) (plusW wnr) wpO)) (mulW kQ83 (testLE (minusW wnp) (aP (plusW (step
       wnh)) (sP 3 (plusW wnw))) wpP))) (sumW (mulW 799 (testLT (minusW wng) (aP (plusW wnx) woE) (@Rules.compareLt false false false 0 1 (rab + 1) (ram * rai) waE (endLT (plusW (step woH)) (sM 2 (minusW (step woI))) 0 (sumW (sumW (sumW (mulW
       33592740906048079110525568417790 (testLT (Pack.zeroM (Pack.Env.mk kQ55 (Pack.up kQ55 (Pack.up kQ55 (Pack.up kQ55 (Pack.up kQ55 (Pack.up kQ55 (Pack.up kQ55 (Pack.up kQ55 (Pack.up kQ55 (Pack.up kQ55 1))))))))) woF)) (plusW woJ) wag)) (testEq (minusW (step
       woH)) (aP (plusW woG) (plusW woJ)) waC)) (sumW (testEq (minusW woG) woK wed) (testRev (sM 8 (minusW woI)) woK wef))) (sumW (sumW (mulW 7 (testRev (minusW (start woF)) (plusW woI) weg)) (mulW 524287 (testRev (sM 53 (minusW woH)) (plusW (step woJ))
       wfY.2.1))) (sumW (mulW 7 (testLT (sM 65536 (minusW (step woJ))) (aP (plusW (start woF)) woL) wgk)) (sumW (mulW 27787263 (testLT (sM 65536 (minusW (step woG))) (aP (plusW woH) woL) wcO)) (mulW 1821066133503 (testLT (sM kQ8 (minusW woJ)) (plusW (step
       woG)) weE)))))) rfl)))) (mulW 144178999 (testLE (minusW wni) (aP (plusW (step wnd)) woE) wpQ)))))))) rfl);
    endW (sumW (sumW (sumW (mulW 99 (testLE (minusW waR) waW (@Rules.compareLe false false false 0 8 waG (rae) wdF (endLE (plusW wdK) wdT 174 (sumW wen (sumW woU (sumW (sumW woW (sumW weP (mulW kQ17 (testLT weQ weS wpR)))) (sumW (sumW (mulW 63999 (testLT
       (minusW wdK) wjY (@Rules.compareLt false false false 0 1 (rad + 1) (rah * raa) wat (endLT (plusW wkd) wkn 24 (sumW wkw (sumW wpv (sumW wpw (sumW (sumW wpx (mulW 24 (testLT wkz (plusW wkd) wpL))) (sumW (mulW 9830399 (testLE (minusW wkb) wkS wpQ)) (mulW
       kQ37 (testLT (minusW wkf) wky wpR))))))) rfl)))) wmE) wmQ)))) rfl)))) wmS) wmT) (sumW wpJ (sumW wmU (sumW wpK (mulW 99 (testLT wmV wmW wpR)))))) rfl))))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

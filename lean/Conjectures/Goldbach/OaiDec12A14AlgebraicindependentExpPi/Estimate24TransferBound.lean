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
-- Arithmetic certificate for transferBound. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 5070602280020335644798777969878500
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 348922348893540414811490497320307916800
private abbrev kQ3 : ℕ := 5070602280020335644798777969886500
private abbrev kQ4 : ℕ := 1048575974
private abbrev kQ5 : ℕ := 68719475097599
private abbrev kQ6 : ℕ := 1717986918399
private abbrev kQ7 : ℕ := 2817984856428400406154103330637300891668
private abbrev kQ8 : ℕ := 704496214107100101538525832659325222912
private abbrev kQ9 : ℕ := 10749759126390077232948697397755897
private abbrev kQ10 : ℕ := 24178516392292583473151993
private abbrev kQ11 : ℕ := 1208925819614629173657600
private abbrev kQ12 : ℕ := 4835703278458516694630400
private abbrev kQ13 : ℕ := 32805160755638985124909940736
private abbrev kQ14 : ℕ := 500567028131698381422592
private abbrev kQ15 : ℕ := 7638046693904089088
private abbrev kQ16 : ℕ := 7284208959488
private abbrev kQ17 : ℕ := 137437904896
private abbrev kQ18 : ℕ := 10749759102211560840656113924603904
private abbrev kQ19 : ℕ := 10749595076407782645730489374900224
private abbrev kQ20 : ℕ := 328051607556389851249099407353
private abbrev kQ21 : ℕ := 526158104339377675214286983432180447505677883701902448167647990272
private abbrev kQ22 : ℕ := 8307674973655722361425165907355238400
private abbrev kQ23 : ℕ := 120892581961462917477172300
private abbrev kQ24 : ℕ := 241785163922925834954343800
private abbrev kQ25 : ℕ := 4352132950612665029178168200
private abbrev kQ26 : ℕ := 8453972567412253592813589606905629638676
private abbrev kQ27 : ℕ := 64073068439575346203852800
private abbrev kQ28 : ℕ := 131220643022555940499639762956
private abbrev kQ29 : ℕ := 2149998243444070793483622699499520
private abbrev kQ30 : ℕ := 526158104339377675214286983432180447505677883701902448167647990208
private abbrev kQ31 : ℕ := 316311906097726581956107476861505894380534252221491209838800
private abbrev kQ32 : ℕ := 131539526084844418682346772181733689612759210238912241021479786899
private abbrev kQ33 : ℕ := 21973052424191
private abbrev kQ34 : ℕ := 219730524241
private abbrev kQ35 : ℕ := 94374981581161831071743
private abbrev kQ36 : ℕ := 98959340686448348177885036543
private abbrev kQ37 : ℕ := 1660262233914132210223583681266581503
private abbrev kQ38 : ℕ := 108806945761796568529212780135487020727895
private abbrev kQ39 : ℕ := 21973387706363
private abbrev kQ40 : ℕ := 1440047936724271103
private abbrev kQ41 : ℕ := 7130771997445099915130488758959277390423392255
private abbrev kQ42 : ℕ := 6485399351227078946185873754947583
private abbrev kQ43 : ℕ := 25333591215730777133538569355263
private abbrev kQ44 : ℕ := 2113493141853063398203397401726407409664
private abbrev kQ45 : ℕ := 32249346036576284762625082423803904
private abbrev kQ46 : ℕ := 10749759742942245236409575963131904
private abbrev kQ47 : ℕ := 128146136879150692407705600
private abbrev kQ48 : ℕ := 4299917258726807905243101292134400
private abbrev kQ49 : ℕ := 2149919015282737111759478592634880
private abbrev kQ50 : ℕ := 32805160755656999385978372096
private abbrev kQ51 : ℕ := 18014261068431360
private abbrev kQ52 : ℕ := 9007130534215680
private abbrev kQ53 : ℕ := 32806369681458599754083598336
private abbrev kQ54 : ℕ := 1288490188799
private abbrev kQ55 : ℕ := 5534107664605878681599

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_transferBound
    (c : ℝ)
    (hc : 0 < c)
    (V : ℕ → ℝ)
    (z : ℕ)
    (m : ℕ)
    (ho : 0 < outer (z, m) (V z) ∧ outer (z, m) (V z) ≤ Real.exp ((rc z) * (rc (m * 2 ^ m))))
    (evt291 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (-c))))) 3 (rc z))
    (evt808 : Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (-c)))))) (@Asym.costOf 1048576 ((Nat.cast (z ^ 40) : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast z : ℝ) ^ 53))) (@Asym.costOf 1048576 (Rules.L false (Real.exp (-c * (Nat.cast (z ^ 40) : ℝ)) * (1 / 2)⁻¹) * (Nat.cast (z ^ 4) : ℝ))))) 3 (rc m)) :
    ((rc (z ^ 53 * (z ^ 53 * (m * 2 ^ m)))) * (Real.exp ((rc z) ^ 2 * (rc (m * 2 ^ m))) * outer (z, m) (V z)) + 1) * (Real.exp (-c * (rc (z ^ 40))) / (1 / 2)) ^ (z ^ 4 * (m * 2 ^ m)) ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) / 2 := by
  exact (
    let count2 : ℕ := z ^ 53 * (z ^ 53 * (m * 2 ^ m));
    let count5 : ℕ := z ^ 4 * (m * 2 ^ m);
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc count9);
    let rac := (rc (z ^ 40));
    let rad := (rc m);
    let rae := (rc (z ^ 53));
    let raf := (rc (z ^ 4));
    let rag := (rc (2 ^ m));
    let rah := (rc 2);
    let rai := (rc (z ^ 53 * count9));
    let raj := (rc count5);
    let waa := @RealTerm.zero;
    let wab := @Rules.Scale.K false 2 1;
    let wac := @Rules.L false (raa ^ 40);
    let wad := @Rules.L false (rac * c);
    let wae := @Rules.L false (Real.exp (-c * rac));
    let waf := @Rules.L false c;
    let wag := @Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹);
    let wah := @Rules.L false (c * raa ^ 40);
    let wai := @Rules.L false (-c);
    let waj := @Rules.L false (raa);
    let wak := @Rules.L false waj;
    let wal := @Asym.costOf 1048576 1;
    let wam := @Asym.costOf 1048576 2;
    let wan := @Asym.costOf 1048576 wai;
    let wao := @Asym.envelope wam wan;
    let wap := @Asym.envelope wal wao;
    let waq := @Rules.L false 2;
    let war := stack wab (stack wac (stack (-c * rac) (stack wad (stack wae (stack waf (stack wag (stack wah (stack wai (stack wak (stack waj (stack wap (stack (rac * c) (stack waq (stack 1 (@Pack.Slots.nil kQ0)))))))))))))));
    let was := step (start war);
    let wat := step (step was);
    let wau := step (step wat);
    let wav := step (step wau);
    let waw := step (step wav);
    let wax := step (step waw);
    let way := plusW (step waw);
    let waz := @Asym.wideTail false wap 2 (raa) (id evt291);
    let waA := @Asym.wideHead false wap 2 waj waz;
    let waB := Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))) war);
    let waC := step (step wax);
    let waD := plusW (step waC);
    let waE := @Rules.one_rule;
    let waF := @Rules.log_two_false;
    let waG := @Rules.exp_false (-c * rac);
    let waH := @Rules.Scale.K2 false;
    let waI := @Rules.L_neg false c;
    let waJ := (@Rules.npowLit false (raa) 40 rfl).2;
    let waK := @Monomial.Proof.single (rac);
    let waL := @Monomial.Proof.single (-c);
    let waM := @Monomial.Proof.right (rac * 1);
    let waN := @Monomial.Proof.left (rac * 1);
    let waO := @Rules.neg_rule c;
    let waP := @Monomial.Proof.dist (rac) (-c) (@RealTerm.neg c) (-c * rac) (@RealTerm.neg (rac * c)) (@Monomial.Proof.join (rac * -c) (-c * rac) (-c * (rac * 1)) (@Monomial.Proof.merge (rac) (-c) (rac * 1) (-c * 1) (-c * (rac * 1)) waK waL
       (@Monomial.Proof.takeR (-c) (rac * 1) 1 (rac * 1) waM)) (@Monomial.Proof.merge (-c) (rac) (-c * 1) (rac * 1) (-c * (rac * 1)) waL waK (@Monomial.Proof.takeL (-c) 1 (rac * 1) (rac * 1) waN))) (@Monomial.Proof.neg (rac) c (rac * c) (@Monomial.Proof.rfl'
       (rac * c))) waO;
    let waQ := @Monomial.Proof.single c;
    let waR := @Rules.nat_pow z 40;
    let waS := @Rules.compareEq false (rac * c) (c * raa ^ 40) (@Monomial.Proof.dist c (rac) (raa ^ 40) (rac * c) (c * raa ^ 40) (@Monomial.Proof.join (c * rac) (rac * c) (c * (rac * 1)) (@Monomial.Proof.merge c (rac) (c * 1) (rac * 1) (c * (rac * 1)) waQ waK
       (@Monomial.Proof.takeL c 1 (rac * 1) (rac * 1) waN)) (@Monomial.Proof.merge (rac) c (rac * 1) (c * 1) (c * (rac * 1)) waK waQ (@Monomial.Proof.takeR c (rac * 1) 1 (rac * 1) waM))) (@Monomial.Proof.rfl' (c * raa ^ 40)) waR);
    let waT := @RealTerm.reflex wap;
    let waU := @Asym.envelopeRight wap wal wao waT;
    let waV := (@Asym.costSpecs wap 1048576 wai (@Asym.envelopeRight wap wam wan waU)).2;
    let waW := @Rules.Scale.nat 2;
    let waX := @Rules.Scale.right (Real.exp (-c * rac)) ((1 / 2)⁻¹) false 2 1 (@Rules.Scale.inv (1 / 2) false 1 2 (@Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one waW));
    let waY := (@Rules.Scale.lift false (Real.exp (-c * rac) * (1 / 2)⁻¹) (Real.exp (-c * rac)) false 2 1 waX rfl).1 waG.1;
    let waZ := sP 1048576 waD;
    let wba := @Pack.Slots.nil 4194308;
    let wbb := stack wap (stack 1 wba);
    let wbc := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbb;
    let wbd := step (start wbb);
    let wbe := endLT (Pack.zeroP wbc) (minusW (start wbb)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbc) (plusW wbd) waE)) (testLE (sM 1048576 (minusW wbd)) (plusW (start wbb)) ((@Asym.costSpecs wap 1048576 1 (@Asym.envelopeLeft wap wal wao waT)).1))) rfl;
    let wbf := @RealTerm.weaken waa wap wbe;
    let wbg := @chainWS waa wap waj wbf waA;
    let wbh := ((@Rules.log_rules false waj).2).1 (@RealTerm.weaken waa waj wbg);
    let wbi := @Rules.mul_rules false c (raa ^ 40);
    let wbj := @chainWS waa wap (raa) wbf (@Asym.wideHead false wap 3 (raa) (id evt291));
    let wbk := wbi.2.2.2.2.2.2.2.2.2.2.1 (wbi.1 hc (waJ.1 wbj));
    let wbl := ((@Rules.log_rules false (rac * c)).2).1 ((((((@Rules.mul_rules false (rac) c).2).2).2).2).1 ((@Rules.nat_rules (z ^ 40)).1) (@RealTerm.weaken waa c hc));
    let wbm := @RealTerm.scale kQ1 1;
    let wbn := @Rules.L false wak;
    let wbo := @Rules.L false 1;
    let wbp := @Asym.wideTail false wap 1 waj waz;
    let wbq := @Asym.wideHead false wap 1 wak wbp;
    let wbr := @chainWS waa wap wak wbf wbq;
    let wbs := stack wbn (stack waq (stack wbo (stack 1 (@Pack.Slots.nil 83888720))));
    let wbt := step (start wbs);
    let wbu := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wbs;
    let wbv := @Rules.log_one_rule false;
    let wbw := step (step wbt);
    let wbx := start (stack waq (stack 1 (@Pack.Slots.nil 680)));
    let wby := endLT (sP 10 (plusW wbx)) (sM 7 (minusW (step wbx))) 9 (testLT (sM 100 (minusW wbx)) (sP 70 (plusW (step wbx))) waF.2) rfl;
    let wbz := @RealTerm.scale 2097152 1;
    let wbA := start (stack wap (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wbB := step (step wbA);
    let wbC := @Rules.Scale.linear 2 1 false 2 0 waW;
    let wbD := endLE (sP 2097152 (plusW wbB)) (minusW wbA) 0 (sumW (mulW 1048575 (testLE (sM 2 (minusW wbB)) (plusW (step wbA)) (@RealTerm.eqGe 2 (@RealTerm.scale 2 1) wbC))) (testLE (sM 1048576 (minusW (step wbA))) (plusW wbA) ((@Asym.costSpecs wap 1048576 2
       (@Asym.envelopeLeft wap wam wan waU)).1))) rfl;
    let wbE := @Asym.wideHead false wap 0 wbn (@Asym.wideTail false wap 0 wak wbp);
    let wbF := @chainWS wbz wap wbn wbD wbE;
    let wbG := @RealTerm.notLe wak wbm (@revLe (@RealTerm.le wak wbm) wbn (@RealTerm.add wbo (@RealTerm.scale 64 waq)) (@Rules.compareLe false false false 0 64 wak 1 wbr) (endLT (aP (plusW (step wbt)) (sP 64 (plusW wbt))) (minusW (start wbs)) 9 (sumW (sumW
       (mulW 9 (testLE (minusW (step wbt)) (Pack.zeroP wbu) (@RealTerm.eqLe wbo waa wbv))) (mulW 63 (testLT (sM 10 (minusW wbt)) (sP 7 (plusW wbw)) wby))) (sumW (mulW 9 (testLT (sM 2097152 (minusW wbw)) (plusW (start wbs)) wbF)) (mulW 20971071 (testLT
       (Pack.zeroM wbu) (plusW wbw) waE)))) rfl));
    let wbH := (@Rules.mul_rules false (raj) (@Rules.L false (Real.exp (-c * rac) / (1 / 2)))).2;
    let wbI := @RealTerm.le (raj) waa;
    let wbJ := @Rules.L false (raj);
    let wbK := (@Rules.nat_rules count5).1;
    let wbL := @Rules.L false (raf * rab);
    let wbM := @Rules.L false (rad * rah ^ m * raa ^ 4);
    let wbN := @Rules.L false (rad * rah ^ m);
    let wbO := @Rules.L false (raa ^ 4);
    let wbP := @Pack.Slots.nil 12;
    let wbQ := stack wbN (stack wbO (stack wbM wbP));
    let wbR := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wbQ;
    let wbS := step (start wbQ);
    let wbT := Pack.zeroM wbR;
    let wbU := @Rules.L false (rah ^ m);
    let wbV := @Rules.L false (rad);
    let wbW := stack wbU (stack wbN (stack wbV wbP));
    let wbX := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wbW;
    let wbY := step (start wbW);
    let wbZ := Pack.zeroM wbX;
    let wca := @Asym.costOf 1048576 wap;
    let wcb := @Asym.costOf 1048576 (rac);
    let wcc := @Asym.envelope wca wcb;
    let wcd := @Rules.L false (raa ^ 53);
    let wce := @Asym.costOf 1048576 wcd;
    let wcf := @Asym.costOf 1048576 (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf);
    let wcg := @Asym.envelope wce wcf;
    let wch := @Asym.envelope wcc wcg;
    let wci := stack wch (stack wap wba);
    let wcj := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wci;
    let wck := step (start wci);
    let wcl := @RealTerm.reflex wch;
    let wcm := @Asym.envelopeLeft wch wcc wcg wcl;
    let wcn := @RealTerm.weaken waa wch (endLT (Pack.zeroP wcj) (minusW (start wci)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wcj) (plusW wck) wbe)) (testLE (sM 1048576 (minusW wck)) (plusW (start wci)) ((@Asym.costSpecs wch 1048576 wap (@Asym.envelopeLeft
       wch wca wcb wcm)).1))) rfl);
    let wco := @Asym.wideTail false wch 2 (rad) (id evt808);
    let wcp := @chainWS waa wch wbV wcn (@Asym.wideHead false wch 2 wbV wco);
    let wcq := @Rules.mul_rules false (rad) (@Rules.L false (rah));
    let wcr := stack waq (stack 1 (@Pack.Slots.nil 676));
    let wcs := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wcr;
    let wct := step (start wcr);
    let wcu := endLT (Pack.zeroP wcs) (minusW (start wcr)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wcs) (plusW wct) (@RealTerm.weaken waa 1 waE))) (testLT (sM 69 (minusW wct)) (sP 100 (plusW (start wcr))) waF.1)) rfl;
    let wcv := wcq.2.2.2.2.1 ((@Rules.nat_rules m).1) (@RealTerm.weaken waa waq wcu);
    let wcw := (@Rules.pow_rules false (rah) m).2;
    let wcx := @RealTerm.eqGe wbU (rad * Rules.L false rah) wcw.2.1;
    let wcy := @Rules.mul_rules false (rad) (rah ^ m);
    let wcz := @chainWS waa wch (rad) wcn (@Asym.wideHead false wch 3 (rad) (id evt808));
    let wcA := stack 2 (stack 1 wbP);
    let wcB := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wcA;
    let wcC := step (start wcA);
    let wcD := wcw.1 (endLT (Pack.zeroP wcB) (minusW (start wcA)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wcB) (plusW wcC) waE)) (testRev (sM 2 (minusW wcC)) (plusW (start wcA)) wbC)) rfl);
    let wcE := wcy.1 wcz wcD;
    let wcF := wcy.2.2.2.2.2.2.2.2.2.2.1 wcE;
    let wcG := endLT (Pack.zeroP wbX) (minusW wbY) 0 (sumW (testLT wbZ (plusW (step wbY)) wcp) (sumW (testLE wbZ (plusW (start wbW)) (@chainWW waa (rad * Rules.L false rah) wbU wcv wcx)) (testRev (aM (minusW (step wbY)) (minusW (start wbW))) (plusW wbY) wcF)))
       rfl;
    let wcH := stack waj (stack wbO (@Pack.Slots.nil 20));
    let wcI := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) wcH;
    let wcJ := step (start wcH);
    let wcK := (@Rules.npowLit false (raa) 4 rfl).2;
    let wcL := @Rules.mul_rules false (rad * rah ^ m) (raa ^ 4);
    let wcM := wcL.2.2.2.2.2.2.2.2.2.2.1 (wcL.1 wcE (wcK.1 wbj));
    let wcN := @Rules.nat_mul m (2 ^ m);
    let wcO := @Monomial.Proof.single (rad);
    let wcP := @Monomial.Proof.single (raf);
    let wcQ := @Monomial.Proof.left (raf * 1);
    let wcR := @Monomial.Proof.merge (rad) (raf) (rad * 1) (raf * 1) (rad * (raf * 1)) wcO wcP (@Monomial.Proof.takeL (rad) 1 (raf * 1) (raf * 1) wcQ);
    let wcS := @Monomial.Proof.single (rag);
    let wcT := @Monomial.Proof.right (raf * 1);
    let wcU := @Monomial.Proof.takeR (rag) (raf * 1) 1 (raf * 1) wcT;
    let wcV := @Monomial.Proof.takeL (rad) 1 (rag * 1) (rag * 1) (@Monomial.Proof.left (rag * 1));
    let wcW := @Monomial.Proof.merge (rad) (rag) (rad * 1) (rag * 1) (rad * (rag * 1)) wcO wcS wcV;
    let wcX := @Rules.nat_pow 2 m;
    let wcY := @Monomial.Proof.single (rah ^ m);
    let wcZ := @Monomial.Proof.left (rah ^ m * 1);
    let wda := @Monomial.Proof.merge (rad) (rah ^ m) (rad * 1) (rah ^ m * 1) (rad * (rah ^ m * 1)) wcO wcY (@Monomial.Proof.takeL (rad) 1 (rah ^ m * 1) (rah ^ m * 1) wcZ);
    let wdb := @Rules.nat_pow z 4;
    let wdc := @Rules.compareEq false (raf * rab) (rad * rah ^ m * raa ^ 4) (@eqComp (raf * rab) (rad * raf * rah ^ m) (rad * rah ^ m * raa ^ 4) (@eqFlip (rad * raf * rah ^ m) (raf * rab) (@eqFlip (raf * rab) (rad * raf * rah ^ m) (@eqComp (raf * rab) (raf *
       (rad * rag)) (rad * raf * rah ^ m) (@eqFlip (raf * (rad * rag)) (raf * rab) (@eqFlip (raf * rab) (raf * (rad * rag)) (@Monomial.Proof.dist (raf) (rab) (rad * rag) (raf * rab) (raf * (rad * rag)) (@Monomial.Proof.rfl' (raf * rab)) (@Monomial.Proof.rfl'
       (raf * (rad * rag))) wcN))) (@Monomial.Proof.dist (rad * raf) (rag) (rah ^ m) (raf * (rad * rag)) (rad * raf * rah ^ m) (@Monomial.Proof.join (rad * raf * rag) (raf * (rad * rag)) (rad * (rag * (raf * 1))) (@Monomial.Proof.merge (rad * raf) (rag) (rad *
       (raf * 1)) (rag * 1) (rad * (rag * (raf * 1))) wcR wcS (@Monomial.Proof.takeL (rad) (raf * 1) (rag * 1) (rag * (raf * 1)) wcU)) (@Monomial.Proof.merge (raf) (rad * rag) (raf * 1) (rad * (rag * 1)) (rad * (rag * (raf * 1))) wcP wcW (@Monomial.Proof.takeR
       (rad) (raf * 1) (rag * 1) (rag * (raf * 1)) wcU))) (@Monomial.Proof.rfl' (rad * raf * rah ^ m)) wcX)))) (@Monomial.Proof.dist (rad * rah ^ m) (raf) (raa ^ 4) (rad * raf * rah ^ m) (rad * rah ^ m * raa ^ 4) (@Monomial.Proof.join (rad * rah ^ m * raf)
       (rad * raf * rah ^ m) (rad * (raf * (rah ^ m * 1))) (@Monomial.Proof.merge (rad * rah ^ m) (raf) (rad * (rah ^ m * 1)) (raf * 1) (rad * (raf * (rah ^ m * 1))) wda wcP (@Monomial.Proof.takeL (rad) (rah ^ m * 1) (raf * 1) (raf * (rah ^ m * 1))
       (@Monomial.Proof.takeR (raf) (rah ^ m * 1) 1 (rah ^ m * 1) (@Monomial.Proof.right (rah ^ m * 1))))) (@Monomial.Proof.merge (rad * raf) (rah ^ m) (rad * (raf * 1)) (rah ^ m * 1) (rad * (raf * (rah ^ m * 1))) wcR wcY (@Monomial.Proof.takeL (rad) (raf * 1)
       (rah ^ m * 1) (raf * (rah ^ m * 1)) (@Monomial.Proof.takeL (raf) 1 (rah ^ m * 1) (rah ^ m * 1) wcZ)))) (@Monomial.Proof.rfl' (rad * rah ^ m * raa ^ 4)) wdb));
    let wdd := @Rules.nat_mul (z ^ 4) count9;
    let wde := @Rules.compareEq false (raj) (raf * rab) wdd;
    let wdf := @Rules.L false (raa ^ 2 * (rad * rag));
    let wdg := @Rules.L false (raa ^ 2);
    let wdh := @Rules.L false (rad * rag);
    let wdi := @Rules.L false (raa ^ 2 * rab);
    let wdj := @Rules.L false wag;
    let wdk := @Rules.L false (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2)));
    let wdl := @Rules.L false (rac);
    let wdm := @Rules.L false (-c * rac);
    let wdn := stack wac (stack wdf (stack wbO (stack wbN (stack wdg (stack wdh (stack wdi (stack wbM (stack wdj (stack wbJ (stack wdk (stack wdl (stack wbn (stack wai (stack wak (stack waj (stack wdm (stack wap (stack waq (stack wbL (stack 1 (@Pack.Slots.nil
       kQ2)))))))))))))))))))));
    let wdo := step (start wdn);
    let wdp := step (step wdo);
    let wdq := step (step wdp);
    let wdr := step (step wdq);
    let wds := step (step wdr);
    let wdt := step (step wds);
    let wdu := step (step wdt);
    let wdv := step (step wdu);
    let wdw := step (step wdv);
    let wdx := plusW (step wdw);
    let wdy := stack (-c * rac) (@Pack.Slots.nil 4);
    let wdz := Pack.zeroP (Pack.Env.mk 4 (Pack.up 4 1) wdy);
    let wdA := ((@Rules.mul_rules false (-c) (rac)).2).2;
    let wdB := stack (-c) (stack c (@Pack.Slots.nil 8));
    let wdC := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wdB);
    let wdD := step (start wdB);
    let wdE := wdA.1 (endLT (plusW (start wdB)) wdC 0 (sumW (testLT wdC (plusW wdD) hc) (testEq (minusW (start wdB)) (minusW wdD) waO)) rfl) (@chainSW waa (raa ^ 40) (rac) (waJ.1 wbj) (@RealTerm.eqGe (rac) (raa ^ 40) waR));
    let wdF := stack wab (stack wac (stack (-c * rac) (stack wad (stack wae (stack waf (stack wag (stack wah (stack wai (stack wak (stack waj (stack wap (stack (rac * c) (stack waq (stack 1 (@Pack.Slots.nil kQ3)))))))))))))));
    let wdG := step (start wdF);
    let wdH := minusW (step wdG);
    let wdI := step (step wdG);
    let wdJ := step (step wdI);
    let wdK := step (step wdJ);
    let wdL := step (step wdK);
    let wdM := step (step wdL);
    let wdN := plusW (step wdL);
    let wdO := step (step wdM);
    let wdP := plusW (step wdO);
    let wdQ := sP 1048576 wdP;
    let wdR := @Rules.compareLe false true true 0 1 (-c * rac) wag (endLT wdz (nM (plusW (start wdy))) 0 (testLT (minusW (start wdy)) wdz wdE) rfl) (endLE wdH (sM 2 (nM (plusW (step wdJ)))) 399 (sumW (sumW (sumW (mulW 24 (testLT (minusW wdM) wdN waA)) (sumW
       (mulW 1267650570005083910031461816729039 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3
       (Pack.up kQ3 (Pack.up kQ3 1))))))))))))))) wdF)) wdP waE)) (mulW 7 (testLT (sM 100 (minusW wdO)) (sP 70 wdP) waF.2)))) (sumW (sumW (mulW 799 (testEq (minusW (step wdI)) (plusW (step wdG)) waG.2)) (mulW 799 (testEq (minusW (start wdF)) (plusW wdO) waH)))
       (sumW (mulW 26214399 (testEq (minusW (step wdK)) (plusW wdJ) waI)) (mulW 26214399 (testRev (sM 40 (minusW (step wdL))) (plusW wdG) waJ.2.1))))) (sumW (sumW (sumW (mulW 399 (testEq wdH (minusW (step wdM)) waP)) (mulW 26214399 (testRev (minusW wdK) (plusW
       wdI) waS))) (sumW (mulW 24 (testLE (sM 1048576 (nM (plusW (step wdK)))) (plusW wdM) waV)) (mulW 799 (testEq (minusW (step wdJ)) (aP (plusW (step wdI)) (plusW (start wdF))) waY)))) (sumW (sumW (mulW kQ4 (testLT (sM 65536 (minusW wdL)) (aP wdN wdQ) wbh))
       (mulW 26214399 (testRev (aM (minusW wdJ) (minusW wdG)) (plusW wdK) wbk))) (sumW (mulW 399 (testLT (sM 65536 (minusW wdI)) (aP (plusW (step wdM)) wdQ) wbl)) (mulW kQ5 (testLT (sM kQ1 (minusW (step wdO))) (plusW wdL) wbG)))))) rfl);
    let wdS := step (step wdw);
    let wdT := plusW (step wdS);
    let wdU := @Rules.compareEq false (rac) (raa ^ 40) waR;
    let wdV := (@Rules.npowLit false (raa) 2 rfl).2;
    let wdW := @Rules.compareEq false (rad * rag) (rad * rah ^ m) (@Monomial.Proof.dist (rad) (rag) (rah ^ m) (rad * rag) (rad * rah ^ m) (@Monomial.Proof.rfl' (rad * rag)) (@Monomial.Proof.rfl' (rad * rah ^ m)) wcX);
    let wdX := sumW (sumW (sumW (mulW kQ6 (testLE (minusW (step wdv)) (aP (plusW (step wdr)) (sP 1 wdx)) wdR)) (mulW 87230587223385103622483257937944903679 (testLT (Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2
       (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 1))))))))))))))))))))) wdn)) wdT waE))) (sumW
       (mulW 68719476735 (testLT (sM 100 (minusW (step wdw))) (sP 70 wdT) waF.2)) (sumW (mulW 1638399 (testLT (minusW wdw) (plusW (step wdt)) wbE)) (mulW kQ6 (testRev (minusW wdS) (plusW wds) wde))))) (sumW (sumW (mulW kQ6 (testRev (minusW (start wdn)) (plusW
       wdt) wdU)) (mulW kQ6 (testRev (sM 4 (minusW wdv)) (plusW (step wdo)) wcK.2.1))) (sumW (mulW kQ6 (testEq (minusW (step wdp)) (sP 2 (plusW wdv)) wdV.2.1)) (sumW (mulW kQ6 (testRev (sM 40 (minusW wdv)) (plusW (start wdn)) waJ.2.1)) (mulW kQ6 (testEq
       (minusW wdq) (plusW wdp) wdW)))));
    let wdY := @Rules.compareEq false (raa ^ 2 * rab) (raa ^ 2 * (rad * rag)) (@Monomial.Proof.dist (raa ^ 2) (rab) (rad * rag) (raa ^ 2 * rab) (raa ^ 2 * (rad * rag)) (@Monomial.Proof.rfl' (raa ^ 2 * rab)) (@Monomial.Proof.rfl' (raa ^ 2 * (rad * rag))) wcN);
    let wdZ := sP 1048576 wdT;
    let wea := plusW (step wdu);
    let web := ((@Rules.log_rules false wak).2).1 (@RealTerm.weaken waa wak wbr);
    let wec := sumW (sumW (mulW kQ6 (testEq (minusW (step wdq)) (plusW wdo) wdY)) (mulW kQ6 (testRev (minusW wdr) (plusW wdS) wdc))) (sumW (mulW 1638399 (testLE (sM 1048576 (nM (plusW wdu))) (plusW wdw) waV)) (sumW (mulW 72155450572799 (testLT (sM 65536
       (minusW (step wdu))) (aP (plusW wdv) wdZ) wbh)) (mulW 24 (testLT (sM 65536 (minusW (step wdt))) (aP wea wdZ) web))));
    let wed := @Rules.mul_rules false (raa ^ 2) (rad * rag);
    let wee := @Rules.mul_rules false (rad) (rag);
    let wef := wee.1 wcz (@chainSW waa (rah ^ m) (rag) wcD (@RealTerm.eqGe (rag) (rah ^ m) wcX));
    let weg := wed.2.2.2.2.2.2.2.2.2.2.1 (wed.1 (wdV.1 wbj) wef);
    let weh := wdA.2.2.2.2.2.2.2.2.2 wdE;
    let wei := sumW (mulW kQ6 (testEq (minusW wdo) (aP (plusW (step wdp)) (plusW wdq)) weg)) (sumW (mulW kQ6 (testRev (aM (minusW wdp) (minusW (step wdo))) (plusW wdr) wcM)) (mulW kQ6 (testRev (aM (minusW wdu) (minusW wdt)) (plusW (step wdv)) weh)));
    let wej := mulW 4728779608739020774 (testLT (sM kQ1 (minusW (step wdS))) wea wbG);
    let wek := aM (minusW wds) (minusW (step wdr));
    let wel := plusW (step wds);
    let wem := wbH.2.2.2.2.2.2.2.2.2;
    let wen := minusW (step wds);
    let weo := aP (plusW (step wdq)) (sP 3 wdx);
    let wep := stack (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (stack 1 (@Pack.Slots.nil kQ7));
    let weq := Pack.Env.mk kQ7 (Pack.up kQ7 (Pack.up kQ7 1)) wep;
    let wer := Pack.zeroP weq;
    let wes := nM (plusW (start wep));
    let wet := sM 5 (minusW (start wep));
    let weu := step (start wep);
    let wev := sM kQ8 (minusW weu);
    let wew := start (stack wdk (stack (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (stack 1 (@Pack.Slots.nil 2817984856428400406154103330637323173908))));
    let wex := sP 5 (plusW (step wew));
    let wey := step (step wew);
    let wez := nM (sP kQ8 (plusW wey));
    let weA := sM kQ9 (minusW wey);
    let weB := sP 5 (plusW wew);
    let weC := @Rules.L false (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag));
    let weD := start (stack wdk (stack weC (stack 1 (@Pack.Slots.nil 42999036505560308931794789591023628))));
    let weE := step (step weD);
    let weF := sP kQ9 (plusW weE);
    let weG := sM 5 (minusW weD);
    let weH := sM kQ9 (minusW weE);
    let weI := sP 5 (plusW (step weD));
    let weJ := @Rules.L false (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf);
    let weK := start (stack weJ (stack wdh (stack weC (stack 1 (@Pack.Slots.nil 214995182527801544658973947955118240)))));
    let weL := step (step weK);
    let weM := sP kQ9 (plusW (step weL));
    let weN := sM 5 (minusW weL);
    let weO := minusW (step weL);
    let weP := sM kQ10 weO;
    let weQ := sP 5 (plusW weK);
    let weR := @Rules.L false (raf);
    let weS := start (stack weJ (stack wdj (stack weR (stack 1 (@Pack.Slots.nil 96714065569170333892608060)))));
    let weT := step (step weS);
    let weU := plusW (step weT);
    let weV := sP kQ10 weU;
    let weW := sM 5 (minusW weS);
    let weX := nM (sP 7 weU);
    let weY := sP 5 (plusW (step weS));
    let weZ := start (stack wdm (stack waq (stack wdj (stack 1 (@Pack.Slots.nil 1760)))));
    let wfa := step (step weZ);
    let wfb := sM 7 (minusW (step wfa));
    let wfc := sM 5 (minusW wfa);
    let wfd := sP 7 (plusW (step wfa));
    let wfe := mulW 9 (testLT (sM 10 (minusW (step weZ))) wfd wby);
    let wff := sP 10 (plusW weZ);
    let wfg := stack waq (stack wbo (stack 1 (@Pack.Slots.nil 148)));
    let wfh := stack wdm wfg;
    let wfi := step (start wfh);
    let wfj := step (step wfi);
    let wfk := sM 7 (minusW wfj);
    let wfl := sM 10 (minusW (start wfh));
    let wfm := testLT (sM 10 (minusW wfi)) (sP 7 (plusW wfj)) wby;
    let wfn := @RealTerm.eqGe wbo waa wbv;
    let wfo := mulW 9 (testLE (Pack.zeroM (Pack.Env.mk 148 (Pack.up 148 (Pack.up 148 (Pack.up 148 (Pack.up 148 1)))) wfh)) (plusW (step wfi)) wfn);
    let wfp := minusW (step wfi);
    let wfq := aP (plusW (start wfh)) (sP 1 (plusW wfi));
    let wfr := stack 1 (@Pack.Slots.nil 1352);
    let wfs := stack (-c * rac) wfr;
    let wft := step (start wfs);
    let wfu := sM 2 (nM (plusW (start wfs)));
    let wfv := sM 100 (minusW (start wfs));
    let wfw := sM 69 (minusW wft);
    let wfx := stack 1 (@Pack.Slots.nil 1076);
    let wfy := start (stack (-c * rac) (stack wae wfx));
    let wfz := sP 100 (plusW wfy);
    let wfA := step (step wfy);
    let wfB := nM (sP 69 (plusW wfA));
    let wfC := sM 100 (minusW (step wfy));
    let wfD := sM 69 (minusW wfA);
    let wfE := stack wab (stack wag (stack wae (stack 1 (@Pack.Slots.nil 1476))));
    let wfF := step (start wfE);
    let wfG := sP 100 (plusW (step wfF));
    let wfH := step (step wfF);
    let wfI := nM (sP 69 (plusW wfH));
    let wfJ := start (stack wab (stack waq wfx));
    let wfK := step (step wfJ);
    let wfL := testLT (sM 69 (minusW wfH)) (sP 100 (plusW (start wfE))) (endLT (sP 69 (plusW wfK)) (sM 100 (minusW wfJ)) 0 (sumW (testLT (sM 69 (minusW wfK)) (sP 100 (plusW (step wfJ))) waF.1) (mulW 99 (testRev (minusW (step wfJ)) (plusW wfJ) waH))) rfl);
    let wfM := Pack.zeroP (Pack.Env.mk 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 1)))) wfE);
    let wfN := @RealTerm.le waa wag;
    let wfO := wbH.2.2.2.1 wbK;
    let wfP := mulW 99 (testRev (aM (minusW (step wfF)) (minusW (start wfE))) (plusW wfF) waY);
    let wfQ := mulW 99 (testRev (minusW wfy) (plusW (step wfy)) waG.2);
    let wfR := mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wfs)) (plusW wft) waE);
    let wfS := mulW 99 (testLE (minusW weZ) (aP (plusW wfa) (sP 1 (plusW (step weZ)))) wdR);
    let wfT := start (stack waj (stack wbO (stack 1 (@Pack.Slots.nil 19342813113834066778521620))));
    let wfU := step (step wfT);
    let wfV := start (stack wak (stack waj (stack 1 (@Pack.Slots.nil 4835703278458516699086852))));
    let wfW := step (step wfV);
    let wfX := endLT (sP kQ11 (plusW wfW)) (minusW (step wfV)) 0 (sumW (mulW 65535 (testLT (sM kQ1 (minusW wfW)) (plusW wfV) wbG)) (testLT (sM 65536 (minusW wfV)) (aP (plusW (step wfV)) (sP 1048576 (plusW wfW))) wbh)) rfl;
    let wfY := mulW 4 (testLT (sM kQ12 (minusW (step weT))) (plusW weT) (@chainSW (@RealTerm.scale kQ12 1) wbO weR (endLT (sP kQ12 (plusW wfU)) (minusW (step wfT)) 0 (sumW (mulW 3 (testLT (sM kQ11 (minusW wfU)) (plusW wfT) wfX)) (testRev (sM 4 (minusW wfT))
       (plusW (step wfT)) wcK.2.1)) rfl) (@RealTerm.eqGe weR wbO (@Rules.compareEq false (raf) (raa ^ 4) wdb))));
    let wfZ := aM (minusW (step weS)) (minusW weT);
    let wga := ((@Rules.mul_rules false wag (raf)).2).2;
    let wgb := wga.2.2.2.2.2.2.2.2;
    let wgc := @chainSW waa (raa ^ 4) (raf) (wcK.1 wbj) (@RealTerm.eqGe (raf) (raa ^ 4) wdb);
    let wgd := start (stack wbN (stack wdh (stack 1 (@Pack.Slots.nil 42999036408846243362624455698415656))));
    let wge := step (step wgd);
    let wgf := start (stack wbU (stack wbN (stack wbV (stack 1 (@Pack.Slots.nil 42999036408846243362624455698415676)))));
    let wgg := step (step wgf);
    let wgh := minusW (step wgg);
    let wgi := @Rules.L false wbV;
    let wgj := start (stack wgi (stack 1 (stack wbV (@Pack.Slots.nil 131220643022555940499644219396))));
    let wgk := plusW (step wgj);
    let wgl := step (step wgj);
    let wgm := @Rules.L false wgi;
    let wgn := start (stack wgm (stack wgi (stack 1 (@Pack.Slots.nil 2002268112526793530146820))));
    let wgo := step (step wgn);
    let wgp := start (stack wch (stack wcd (stack 1 (@Pack.Slots.nil 30552186775620550660))));
    let wgq := step (step wgp);
    let wgr := start (stack waj (stack wcd (stack 1 (@Pack.Slots.nil 29136835838168))));
    let wgs := step (step wgr);
    let wgt := stack 1 (@Pack.Slots.nil 549756076036);
    let wgu := start (stack wak (stack waj wgt));
    let wgv := step (step wgu);
    let wgw := (@Rules.npowLit false (raa) 53 rfl).2;
    let wgx := @Asym.envelopeRight wch wcc wcg wcl;
    let wgy := @Asym.wideTail false wch 1 wbV wco;
    let wgz := @Asym.wideHead false wch 0 wgm (@Asym.wideTail false wch 0 wgi wgy);
    let wgA := ((@Rules.log_rules false wgi).2).1 (@RealTerm.weaken waa wgi (@chainWS waa wch wgi wcn (@Asym.wideHead false wch 1 wgi wgy)));
    let wgB := ((@Rules.log_rules false wbV).2).1 (@RealTerm.weaken waa wbV wcp);
    let wgC := endLT (sP kQ13 wgk) (minusW wgl) 0 (sumW (mulW 65535 (testLT (sM kQ14 (minusW (step wgj))) (plusW wgj) (endLT (sP kQ14 (plusW wgo)) (minusW (step wgn)) 0 (sumW (mulW 65535 (testLT (sM kQ15 (minusW wgo)) (plusW wgn) (@chainSW (@RealTerm.scale
       kQ15 1) wch wgm (endLT (sP kQ15 (plusW wgq)) (minusW wgp) 0 (sumW (mulW 1048575 (testLT (sM kQ16 (minusW wgq)) (plusW (step wgp)) (endLT (sP kQ16 (plusW wgs)) (minusW (step wgr)) 0 (sumW (mulW 52 (testLT (sM kQ17 (minusW wgs)) (plusW wgr) (endLT (sP
       kQ17 (plusW wgv)) (minusW (step wgu)) 0 (sumW (mulW 65535 (testLT (sM 2097152 (minusW wgv)) (plusW wgu) (@chainWS wbz wap wak wbD wbq))) (testLT (sM 65536 (minusW wgu)) (aP (plusW (step wgu)) (sP 1048576 (plusW wgv))) wbh)) rfl))) (testRev (sM 53
       (minusW wgr)) (plusW (step wgr)) wgw.2.1)) rfl))) (testLE (sM 1048576 (minusW (step wgp))) (plusW wgp) ((@Asym.costSpecs wch 1048576 wcd (@Asym.envelopeLeft wch wce wcf wgx)).1))) rfl) (@RealTerm.weaken wch wgm wgz)))) (testLT (sM 65536 (minusW wgn))
       (aP (plusW (step wgn)) (sP 1048576 (plusW wgo))) wgA)) rfl))) (testLT (sM 65536 (minusW wgj)) (aP (plusW wgl) (sP 1048576 wgk)) wgB)) rfl;
    let wgD := start (stack wbU (stack (rad * Rules.L false rah) (stack 1 (@Pack.Slots.nil 42998380305631130582921957499600936))));
    let wgE := step (step wgD);
    let wgF := @Rules.L false (rad * Rules.L false rah);
    let wgG := start (stack wgF (stack 1 (stack (rad * Rules.L false rah) (@Pack.Slots.nil 85996760611262261165843915043766312))));
    let wgH := plusW (step wgG);
    let wgI := step (step wgG);
    let wgJ := @Rules.L false waq;
    let wgK := start (stack wgJ (stack wgF (stack wbV (stack 1 (@Pack.Slots.nil 1312206430225559404996397629560)))));
    let wgL := step (step wgK);
    let wgM := plusW (step wgL);
    let wgN := stack wgJ wfg;
    let wgO := step (start wgN);
    let wgP := step (step wgO);
    let wgQ := stack waq wfr;
    let wgR := step (start wgQ);
    let wgS := @Rules.compareLt false false false 0 1 1 waq waE (endLT (plusW wgR) (sM 2 (minusW (start wgQ))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wgR)) (sP 100 (plusW (start wgQ))) waF.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352
       (Pack.up 1352 1)) wgQ)) (plusW wgR) waE))) rfl);
    let wgT := wcq.1 wcz wcu;
    let wgU := wcq.2.2.2.2.2.2.2.2.2.2.1 wgT;
    let wgV := ((@Rules.log_rules false (rad * Rules.L false rah)).2).1 wcv;
    let wgW := endLT (sP kQ18 (plusW wge)) (sM 5 (minusW (step wgd))) 0 (sumW (testLT (sM kQ18 (minusW wge)) (sP 5 (plusW wgd)) (endLT (sP kQ18 (plusW (step wgg))) (sM 5 (minusW (step wgf))) 0 (sumW (mulW 4 (testLT (sM kQ13 wgh) (plusW wgg) wgC)) (sumW (testLT
       (sM kQ19 wgh) (sP 5 (plusW wgf)) (endLT (sP kQ19 (plusW wgE)) (sM 5 (minusW wgD)) 0 (sumW (testLT (sM kQ19 (minusW wgE)) (sP 5 (plusW (step wgD))) (endLT (sP kQ19 wgH) (sM 5 (minusW wgI)) 1 (sumW (mulW 65535 (testLT (sM kQ20 (minusW (step wgG))) (sP 10
       (plusW wgG)) (endLT (sP kQ20 wgM) (sM 10 (minusW (step wgK))) 0 (sumW (mulW 9 (testLT (sM kQ13 (minusW (step wgL))) (plusW wgL) wgC)) (sumW (testLT (nM (sP 7 wgM)) (sP 10 (plusW wgK)) (endLT (sM 7 (minusW wgP)) (sM 10 (minusW (start wgN))) 0 (sumW
       (testLT (sM 10 (minusW wgO)) (sP 7 (plusW wgP)) wby) (sumW (mulW 9 (testLE (Pack.zeroM (Pack.Env.mk 148 (Pack.up 148 (Pack.up 148 (Pack.up 148 (Pack.up 148 1)))) wgN)) (plusW (step wgO)) wfn)) (mulW 9 (testLT (minusW (step wgO)) (aP (plusW (start wgN))
       (sP 1 (plusW wgO))) wgS)))) rfl)) (mulW 9 (testRev (aM (minusW wgL) (minusW wgK)) (plusW (step wgK)) wgU)))) rfl))) (mulW 9 (testLT (sM 65536 (minusW wgG)) (aP (plusW wgI) (sP 1048576 wgH)) wgV))) rfl)) (mulW 4 (testRev (minusW (step wgD)) (plusW wgD)
       wcw.2.1))) rfl)) (mulW 4 (testRev (aM (minusW wgg) (minusW wgf)) (plusW (step wgf)) wcF)))) rfl)) (mulW 4 (testRev (minusW wgd) (plusW (step wgd)) wdW))) rfl;
    let wgX := mulW 4 (testLT (sM kQ18 weO) (sP 5 (plusW (step weK))) wgW);
    let wgY := aM (minusW weK) (minusW (step weK));
    let wgZ := ((((((((((@Rules.mul_rules false (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf) (rad * rag)).2).2).2).2).2).2).2).2).2).2;
    let wha := @Monomial.Proof.single wag;
    let whb := @Monomial.Proof.takeL wag 1 (raf * 1) (raf * 1) wcQ;
    let whc := @Monomial.Proof.merge wag (raf) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) (raf * 1) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) wha wcP whb;
    let whd := @Monomial.Proof.single (rab);
    let whe := @Monomial.Proof.merge wag (raf * rab) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) (rab * (raf * 1)) (rab * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1))) wha (@Monomial.Proof.merge (raf) (rab) (raf * 1) (rab * 1) (rab *
       (raf * 1)) wcP whd (@Monomial.Proof.takeR (rab) (raf * 1) 1 (raf * 1) wcT)) (@Monomial.Proof.takeR (rab) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) (raf * 1) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) whb);
    let whf := @Monomial.Proof.dist (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf) (rab) (rad * rag) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag))
       (@Monomial.Proof.join (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * rab) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (rab * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1))) (@Monomial.Proof.merge (Rules.L
       false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf) (rab) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) (rab * 1) (rab * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1))) whc whd (@Monomial.Proof.takeR (rab) (Rules.L false
       (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) 1 (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) (@Monomial.Proof.right (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1))))) whe) (@Monomial.Proof.rfl' (Rules.L false (Real.exp
       (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag))) wcN;
    let whg := @RealTerm.eqGe (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag)) whf;
    let whh := @Monomial.Proof.single (raj);
    let whi := @Monomial.Proof.dist wag (raj) (raf * rab) (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (@Monomial.Proof.join (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raj) (raj *
       Rules.L false (Real.exp (-c * rac) / (1 / 2))) (raj * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1)) (@Monomial.Proof.merge wag (raj) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) (raj * 1) (raj * (Rules.L false (Real.exp (-c * rac) * (1
       / 2)⁻¹) * 1)) wha whh (@Monomial.Proof.takeR (raj) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) 1 (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) (@Monomial.Proof.right (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1))))
       (@Monomial.Proof.merge (raj) wag (raj * 1) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) (raj * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1)) whh wha (@Monomial.Proof.takeL (raj) 1 (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1)
       (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1) (@Monomial.Proof.left (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * 1))))) (@Monomial.Proof.rfl' (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab))) wdd;
    let whj := @RealTerm.eqGe (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) whi;
    let whk := mulW 4 (testRev (minusW (step weD)) (plusW weD) (@Rules.compareEq false (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag)) (@eqComp (raj * Rules.L false (Real.exp (-c *
       rac) / (1 / 2))) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag)) (@eqFlip (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (raj * Rules.L false
       (Real.exp (-c * rac) / (1 / 2))) (@eqFlip (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) whi)) whf)));
    let whl := sM 65536 (minusW wew);
    let whm := aP (minusW (step wew)) (sP 1048576 (plusW wey));
    let whn := (@Rules.log_rules false (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2)))).2;
    let who := mulW 704496214107100101538525832659325222911 (testLT (Pack.zeroM weq) (plusW weu) waE);
    let whp := @Rules.L false (outer (z, m) (V z));
    let whq := @Rules.L false (Real.exp (raa ^ 2 * rab));
    let whr := @Rules.L false (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z) * (rae * rai));
    let whs := @Rules.L false (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z));
    let wht := @Rules.L false ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)));
    let whu := @Rules.L false (Real.exp (-(raa ^ 43 * rab)));
    let whv := @Rules.L false (raa * rab);
    let whw := @Rules.L false ((Real.exp (-c * rac) / (1 / 2)) ^ count5);
    let whx := @Rules.Scale.K false 1 2;
    let why := @Rules.L false (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹);
    let whz := @Rules.L false (rae * raa ^ 53);
    let whA := @Rules.L false (rae * raa ^ 53 * (rad * rag));
    let whB := @Rules.L false (Real.exp (raa * rab));
    let whC := @Rules.L false (rae);
    let whD := @Rules.L false (rae * rai);
    let whE := @Rules.L false (raa * rad);
    let whF := @Rules.L false (raa * rad * rah ^ m);
    let whG := stack wab (stack whp (stack whq (stack wbN (stack whr (stack wdh (stack whs (stack wht (stack (raa ^ 43 * rab) (stack (raa ^ 43 * (rad * rag)) (stack (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (stack (-(raa ^ 43 * rab)) (stack whu
       (stack whv (stack wcd (stack whw (stack whx (stack wgJ (stack wgF (stack (@Rules.L false ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1)) (stack why (stack (@Rules.L false (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V
       z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5)) (stack (raa ^ 40) (stack whz (stack whA (stack (raa * rab) (stack whB (stack (raa ^ 2) (stack wgm (stack wgi (stack (rad * Rules.L false rah) (stack wbV (stack wbU (stack wch (stack (raa ^ 4) (stack
       wak (stack waj (stack (rac) (stack (raa) (stack (raa ^ 2 * rab) (stack whC (stack whD (stack waq (stack wbo (stack whE (stack 1 (stack whF (@Pack.Slots.nil kQ21)))))))))))))))))))))))))))))))))))))))))))))));
    let whH := step (start whG);
    let whI := step (step whH);
    let whJ := step (step whI);
    let whK := step (step whJ);
    let whL := step (step whK);
    let whM := minusW (step whL);
    let whN := step (step whL);
    let whO := step (step whN);
    let whP := step (step whO);
    let whQ := step (step whP);
    let whR := step (step whQ);
    let whS := step (step whR);
    let whT := step (step whS);
    let whU := step (step whT);
    let whV := step (step whU);
    let whW := step (step whV);
    let whX := step (step whW);
    let whY := step (step whX);
    let whZ := step (step whY);
    let wia := step (step whZ);
    let wib := step (step wia);
    let wic := Pack.zeroM (Pack.Env.mk kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21
       (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21
       (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 (Pack.up kQ21 1))))))))))))))))))))))))))))))))))))))))))))))) whG);
    let wid := step (step wib);
    let wie := step (step wid);
    let wif := step (step wie);
    let wig := @Rules.exp_false (raa * rab);
    let wih := @Rules.exp_false (-(raa ^ 43 * rab));
    let wii := @Rules.pow_rules false (Real.exp (-c * rac) / (1 / 2)) count5;
    let wij := @Rules.neg_rule (raa ^ 43 * rab);
    let wik := @Rules.exp_false (raa ^ 2 * rab);
    let wil := plusW (step wid);
    let wim := plusW (step whX);
    let win := plusW (step whO);
    let wio := @Rules.nat_pow z 53;
    let wip := @Rules.compareEq false (rae) (raa ^ 53) wio;
    let wiq := plusW (step whZ);
    let wir := @Monomial.Proof.right (Real.exp (raa ^ 2 * rab) * 1);
    let wis := @Monomial.Proof.merge (Real.exp (raa ^ 2 * rab)) (outer (z, m) (V z)) (Real.exp (raa ^ 2 * rab) * 1) (outer (z, m) (V z) * 1) (outer (z, m) (V z) * (Real.exp (raa ^ 2 * rab) * 1)) (@Monomial.Proof.single (Real.exp (raa ^ 2 * rab)))
       (@Monomial.Proof.single (outer (z, m) (V z))) (@Monomial.Proof.takeR (outer (z, m) (V z)) (Real.exp (raa ^ 2 * rab) * 1) 1 (Real.exp (raa ^ 2 * rab) * 1) wir);
    let wit := @Monomial.Proof.single ((rc count2));
    let wiu := @Rules.nat_mul (z ^ 53) (z ^ 53 * count9);
    let wiv := @Rules.compareEq false ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z) * (rae * rai)) (@Monomial.Proof.dist (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) ((rc count2)) (rae * rai)
       ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z) * (rae * rai)) (@Monomial.Proof.join (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z) * (rc count2)) ((rc count2) * (Real.exp (raa ^ 2 * rab) *
       outer (z, m) (V z))) (outer (z, m) (V z) * ((rc count2) * (Real.exp (raa ^ 2 * rab) * 1))) (@Monomial.Proof.merge (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) ((rc count2)) (outer (z, m) (V z) * (Real.exp (raa ^ 2 * rab) * 1)) ((rc count2) * 1)
       (outer (z, m) (V z) * ((rc count2) * (Real.exp (raa ^ 2 * rab) * 1))) wis wit (@Monomial.Proof.takeL (outer (z, m) (V z)) (Real.exp (raa ^ 2 * rab) * 1) ((rc count2) * 1) ((rc count2) * (Real.exp (raa ^ 2 * rab) * 1)) (@Monomial.Proof.takeR ((rc
       count2)) (Real.exp (raa ^ 2 * rab) * 1) 1 (Real.exp (raa ^ 2 * rab) * 1) wir))) (@Monomial.Proof.merge ((rc count2)) (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) ((rc count2) * 1) (outer (z, m) (V z) * (Real.exp (raa ^ 2 * rab) * 1)) (outer (z, m) (V
       z) * ((rc count2) * (Real.exp (raa ^ 2 * rab) * 1))) wit wis (@Monomial.Proof.takeR (outer (z, m) (V z)) ((rc count2) * 1) (Real.exp (raa ^ 2 * rab) * 1) ((rc count2) * (Real.exp (raa ^ 2 * rab) * 1)) (@Monomial.Proof.takeL ((rc count2)) 1 (Real.exp
       (raa ^ 2 * rab) * 1) (Real.exp (raa ^ 2 * rab) * 1) (@Monomial.Proof.left (Real.exp (raa ^ 2 * rab) * 1)))))) (@Monomial.Proof.rfl' (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z) * (rae * rai))) wiu);
    let wiw := @Monomial.Proof.dist (raa ^ 43) (rab) (rad * rag) (raa ^ 43 * rab) (raa ^ 43 * (rad * rag)) (@Monomial.Proof.rfl' (raa ^ 43 * rab)) (@Monomial.Proof.rfl' (raa ^ 43 * (rad * rag))) wcN;
    let wix := @Monomial.Proof.single (raa);
    let wiy := @Rules.compareEq false (raa * rab) (raa * rad * rah ^ m) (@eqComp (raa * rab) (raa * (rad * rag)) (raa * rad * rah ^ m) (@eqFlip (raa * (rad * rag)) (raa * rab) (@eqFlip (raa * rab) (raa * (rad * rag)) (@Monomial.Proof.dist (raa) (rab) (rad *
       rag) (raa * rab) (raa * (rad * rag)) (@Monomial.Proof.rfl' (raa * rab)) (@Monomial.Proof.rfl' (raa * (rad * rag))) wcN))) (@Monomial.Proof.dist (raa * rad) (rag) (rah ^ m) (raa * (rad * rag)) (raa * rad * rah ^ m) (@Monomial.Proof.join (raa * rad * rag)
       (raa * (rad * rag)) (raa * (rad * (rag * 1))) (@Monomial.Proof.merge (raa * rad) (rag) (raa * (rad * 1)) (rag * 1) (raa * (rad * (rag * 1))) (@Monomial.Proof.merge (raa) (rad) (raa * 1) (rad * 1) (raa * (rad * 1)) wix wcO (@Monomial.Proof.takeL (raa) 1
       (rad * 1) (rad * 1) (@Monomial.Proof.left (rad * 1)))) wcS (@Monomial.Proof.takeL (raa) (rad * 1) (rag * 1) (rad * (rag * 1)) wcV)) (@Monomial.Proof.merge (raa) (rad * rag) (raa * 1) (rad * (rag * 1)) (raa * (rad * (rag * 1))) wix wcW
       (@Monomial.Proof.takeL (raa) 1 (rad * (rag * 1)) (rad * (rag * 1)) (@Monomial.Proof.left (rad * (rag * 1)))))) (@Monomial.Proof.rfl' (raa * rad * rah ^ m)) wcX));
    let wiz := @Monomial.Proof.single (rai);
    let wiA := @Monomial.Proof.single (rae);
    let wiB := @Monomial.Proof.single (raa ^ 53);
    let wiC := @Monomial.Proof.right (raa ^ 53 * 1);
    let wiD := @Monomial.Proof.left (raa ^ 53 * 1);
    let wiE := @Rules.nat_mul (z ^ 53) count9;
    let wiF := @Monomial.Proof.right (rae * 1);
    let wiG := @Rules.compareEq false (rae * rai) (rae * raa ^ 53 * (rad * rag)) (@eqComp (rae * rai) (raa ^ 53 * (rae * rab)) (rae * raa ^ 53 * (rad * rag)) (@eqFlip (raa ^ 53 * (rae * rab)) (rae * rai) (@eqFlip (rae * rai) (raa ^ 53 * (rae * rab)) (@eqComp
       (rae * rai) (rai * raa ^ 53) (raa ^ 53 * (rae * rab)) (@eqFlip (rai * raa ^ 53) (rae * rai) (@eqFlip (rae * rai) (rai * raa ^ 53) (@Monomial.Proof.dist (rai) (rae) (raa ^ 53) (rae * rai) (rai * raa ^ 53) (@Monomial.Proof.join (rai * rae) (rae * rai)
       (rae * (rai * 1)) (@Monomial.Proof.merge (rai) (rae) (rai * 1) (rae * 1) (rae * (rai * 1)) wiz wiA (@Monomial.Proof.takeR (rae) (rai * 1) 1 (rai * 1) (@Monomial.Proof.right (rai * 1)))) (@Monomial.Proof.merge (rae) (rai) (rae * 1) (rai * 1) (rae * (rai
       * 1)) wiA wiz (@Monomial.Proof.takeL (rae) 1 (rai * 1) (rai * 1) (@Monomial.Proof.left (rai * 1))))) (@Monomial.Proof.rfl' (rai * raa ^ 53)) wio))) (@Monomial.Proof.dist (raa ^ 53) (rai) (rae * rab) (rai * raa ^ 53) (raa ^ 53 * (rae * rab))
       (@Monomial.Proof.join (raa ^ 53 * rai) (rai * raa ^ 53) (rai * (raa ^ 53 * 1)) (@Monomial.Proof.merge (raa ^ 53) (rai) (raa ^ 53 * 1) (rai * 1) (rai * (raa ^ 53 * 1)) wiB wiz (@Monomial.Proof.takeR (rai) (raa ^ 53 * 1) 1 (raa ^ 53 * 1) wiC))
       (@Monomial.Proof.merge (rai) (raa ^ 53) (rai * 1) (raa ^ 53 * 1) (rai * (raa ^ 53 * 1)) wiz wiB (@Monomial.Proof.takeL (rai) 1 (raa ^ 53 * 1) (raa ^ 53 * 1) wiD))) (@Monomial.Proof.rfl' (raa ^ 53 * (rae * rab))) wiE)))) (@Monomial.Proof.dist (rae * raa
       ^ 53) (rab) (rad * rag) (raa ^ 53 * (rae * rab)) (rae * raa ^ 53 * (rad * rag)) (@Monomial.Proof.join (rae * raa ^ 53 * rab) (raa ^ 53 * (rae * rab)) (rab * (rae * (raa ^ 53 * 1))) (@Monomial.Proof.merge (rae * raa ^ 53) (rab) (rae * (raa ^ 53 * 1))
       (rab * 1) (rab * (rae * (raa ^ 53 * 1))) (@Monomial.Proof.merge (rae) (raa ^ 53) (rae * 1) (raa ^ 53 * 1) (rae * (raa ^ 53 * 1)) wiA wiB (@Monomial.Proof.takeL (rae) 1 (raa ^ 53 * 1) (raa ^ 53 * 1) wiD)) whd (@Monomial.Proof.takeR (rab) (rae * (raa ^ 53
       * 1)) 1 (rae * (raa ^ 53 * 1)) (@Monomial.Proof.right (rae * (raa ^ 53 * 1))))) (@Monomial.Proof.merge (raa ^ 53) (rae * rab) (raa ^ 53 * 1) (rab * (rae * 1)) (rab * (rae * (raa ^ 53 * 1))) wiB (@Monomial.Proof.merge (rae) (rab) (rae * 1) (rab * 1) (rab
       * (rae * 1)) wiA whd (@Monomial.Proof.takeR (rab) (rae * 1) 1 (rae * 1) wiF)) (@Monomial.Proof.takeR (rab) (raa ^ 53 * 1) (rae * 1) (rae * (raa ^ 53 * 1)) (@Monomial.Proof.takeR (rae) (raa ^ 53 * 1) 1 (raa ^ 53 * 1) wiC)))) (@Monomial.Proof.rfl' (rae *
       raa ^ 53 * (rad * rag))) wcN));
    let wiH := @Rules.Scale.Kinv false 2;
    let wiI := (@Asym.costSpecs wch 1048576 (rac) (@Asym.envelopeRight wch wca wcb wcm)).1;
    let wiJ := minusW (step whZ);
    let wiK := sP 1048576 (plusW wif);
    let wiL := (@Rules.nat_rules z).1;
    let wiM := ((@Rules.log_rules false (raa)).2).1 wiL;
    let wiN := @Rules.Scale.right (Real.exp (-(raa ^ 43 * rab))) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1 waW);
    let wiO := (@Rules.Scale.lift false (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (Real.exp (-(raa ^ 43 * rab))) false 1 2 wiN rfl).1 wih.1;
    let wiP := stack (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (stack (Real.exp (-(raa ^ 43 * rab))) wbP);
    let wiQ := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wiP;
    let wiR := step (start wiP);
    let wiS := @Rules.Scale.linear (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (Real.exp (-(raa ^ 43 * rab))) false 1 1 wiN;
    let wiT := endLT (Pack.zeroP wiQ) (minusW (start wiP)) 1 (sumW (testLT (Pack.zeroM wiQ) (plusW wiR) wih.1) (testRev (minusW wiR) (sP 2 (plusW (start wiP))) wiS)) rfl;
    let wiU := @Rules.mul_rules false (raa) (rab);
    let wiV := wiU.2.2.2.2;
    let wiW := (@Rules.nat_rules count9).1;
    let wiX := ((@Rules.log_rules false (raa * rab)).2).1 (wiV.1 wiL wiW);
    let wiY := @Rules.mul_rules false (Real.exp (raa ^ 2 * rab)) (outer (z, m) (V z));
    let wiZ := wiY.1 wik.1 ho.1;
    let wja := wiY.2.2.2.2.2.2.2.2.2.2.1 wiZ;
    let wjb := @Rules.mul_rules false (raa) (rad);
    let wjc := wjb.1 wbj wcz;
    let wjd := wjb.2.2.2.2.2.2.2.2.2.2.1 wjc;
    let wje := ((((((@Rules.mul_rules false ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) ((Real.exp (-c * rac) / (1 / 2)) ^ count5)).2).2).2).2).2).2;
    let wjf := @Rules.mul_rules false (raa * rad) (rah ^ m);
    let wjg := wjf.2.2.2.2.2.2.2.2.2.2.1 (wjf.1 wjc wcD);
    let wjh := @Rules.mul_rules false (rae) (raa ^ 53);
    let wji := @chainSW waa (raa ^ 53) (rae) (wgw.1 wbj) (@RealTerm.eqGe (rae) (raa ^ 53) wio);
    let wjj := wjh.1 wji (wgw.1 wbj);
    let wjk := wjh.2.2.2.2.2.2.2.2.2.2.1 wjj;
    let wjl := @Rules.mul_rules false (rae * raa ^ 53) (rad * rag);
    let wjm := wjl.2.2.2.2.2.2.2.2.2.2.1 (wjl.1 wjj wef);
    let wjn := @Rules.mul_rules false (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) (rae * rai);
    let wjo := @RealTerm.le (rai) waa;
    let wjp := @Rules.L false (rai);
    let wjq := @Rules.L false (rae * rab);
    let wjr := @Rules.L false (rad * rah ^ m * raa ^ 53);
    let wjs := stack wcd (stack wbN (stack wjr wbP));
    let wjt := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wjs;
    let wju := step (start wjs);
    let wjv := Pack.zeroM wjt;
    let wjw := stack waj (stack wcd (@Pack.Slots.nil 216));
    let wjx := Pack.Env.mk 216 (Pack.up 216 (Pack.up 216 1)) wjw;
    let wjy := step (start wjw);
    let wjz := endLT (Pack.zeroP wjx) (minusW wjy) 0 (sumW (mulW 52 (testLT (Pack.zeroM wjx) (plusW (start wjw)) wbg)) (testRev (sM 53 (minusW (start wjw))) (plusW wjy) wgw.2.1)) rfl;
    let wjA := @RealTerm.weaken waa wcd wjz;
    let wjB := @Rules.mul_rules false (rad * rah ^ m) (raa ^ 53);
    let wjC := @Monomial.Proof.left (rae * 1);
    let wjD := @Monomial.Proof.merge (rad) (rae) (rad * 1) (rae * 1) (rad * (rae * 1)) wcO wiA (@Monomial.Proof.takeL (rad) 1 (rae * 1) (rae * 1) wjC);
    let wjE := @Monomial.Proof.takeR (rag) (rae * 1) 1 (rae * 1) wiF;
    let wjF := wjn.2.2.2.2.2.2.2.2.2.2.1 (wjn.1 wiZ ((@Rules.mul_rules false (rae) (rai)).1 wji (@RealTerm.notLe (rai) waa (@revEq wjo wjp waa (@skipGuard wjo (@RealTerm.le waa (rai)) (@RealTerm.eq wjp waa) ((@Rules.log_rules false (rai)).1) ((@Rules.nat_rules
       (z ^ 53 * count9)).1)) (@chainSW waa wjq wjp (@chainSW waa wjr wjq (endLT (Pack.zeroP wjt) (minusW (step wju)) 0 (sumW (testLT wjv (plusW wju) wcG) (sumW (testLE wjv (plusW (start wjs)) wjA) (testRev (aM (minusW wju) (minusW (start wjs))) (plusW (step
       wju)) (wjB.2.2.2.2.2.2.2.2.2.2.1 (wjB.1 wcE (wgw.1 wbj)))))) rfl) (@RealTerm.eqGe wjq wjr (@Rules.compareEq false (rae * rab) (rad * rah ^ m * raa ^ 53) (@eqComp (rae * rab) (rad * rae * rah ^ m) (rad * rah ^ m * raa ^ 53) (@eqFlip (rad * rae * rah ^ m)
       (rae * rab) (@eqFlip (rae * rab) (rad * rae * rah ^ m) (@eqComp (rae * rab) (rae * (rad * rag)) (rad * rae * rah ^ m) (@eqFlip (rae * (rad * rag)) (rae * rab) (@eqFlip (rae * rab) (rae * (rad * rag)) (@Monomial.Proof.dist (rae) (rab) (rad * rag) (rae *
       rab) (rae * (rad * rag)) (@Monomial.Proof.rfl' (rae * rab)) (@Monomial.Proof.rfl' (rae * (rad * rag))) wcN))) (@Monomial.Proof.dist (rad * rae) (rag) (rah ^ m) (rae * (rad * rag)) (rad * rae * rah ^ m) (@Monomial.Proof.join (rad * rae * rag) (rae * (rad
       * rag)) (rad * (rag * (rae * 1))) (@Monomial.Proof.merge (rad * rae) (rag) (rad * (rae * 1)) (rag * 1) (rad * (rag * (rae * 1))) wjD wcS (@Monomial.Proof.takeL (rad) (rae * 1) (rag * 1) (rag * (rae * 1)) wjE)) (@Monomial.Proof.merge (rae) (rad * rag)
       (rae * 1) (rad * (rag * 1)) (rad * (rag * (rae * 1))) wiA wcW (@Monomial.Proof.takeR (rad) (rae * 1) (rag * 1) (rag * (rae * 1)) wjE))) (@Monomial.Proof.rfl' (rad * rae * rah ^ m)) wcX)))) (@Monomial.Proof.dist (rad * rah ^ m) (rae) (raa ^ 53) (rad *
       rae * rah ^ m) (rad * rah ^ m * raa ^ 53) (@Monomial.Proof.join (rad * rah ^ m * rae) (rad * rae * rah ^ m) (rad * (rah ^ m * (rae * 1))) (@Monomial.Proof.merge (rad * rah ^ m) (rae) (rad * (rah ^ m * 1)) (rae * 1) (rad * (rah ^ m * (rae * 1))) wda wiA
       (@Monomial.Proof.takeL (rad) (rah ^ m * 1) (rae * 1) (rah ^ m * (rae * 1)) (@Monomial.Proof.takeL (rah ^ m) 1 (rae * 1) (rae * 1) wjC))) (@Monomial.Proof.merge (rad * rae) (rah ^ m) (rad * (rae * 1)) (rah ^ m * 1) (rad * (rah ^ m * (rae * 1))) wjD wcY
       (@Monomial.Proof.takeL (rad) (rae * 1) (rah ^ m * 1) (rah ^ m * (rae * 1)) (@Monomial.Proof.takeR (rah ^ m) (rae * 1) 1 (rae * 1) wiF)))) (@Monomial.Proof.rfl' (rad * rah ^ m * raa ^ 53)) wio))))) (@RealTerm.eqGe wjp wjq (@Rules.compareEq false (rai)
       (rae * rab) wiE)))))));
    let wjG := @RealTerm.neg (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2)));
    let wjH := @RealTerm.scale 4 (raa ^ 43 * (rad * rag));
    let wjI := @RealTerm.le wjG wjH;
    let wjJ := @Rules.L false (raa ^ 43 * (rad * rag));
    let wjK := @RealTerm.add wjJ (@RealTerm.scale 2 waq);
    let wjL := @Rules.L false (raa ^ 43);
    let wjM := stack wac (stack wjJ (stack wbN (stack wbO (stack wjL (stack wdh (stack wbM (stack wdj (stack wbJ (stack wdk (stack wdl (stack wbn (stack wai (stack wak (stack waj (stack wdm (stack wap (stack waq (stack wbL (stack 1 (@Pack.Slots.nil
       kQ22))))))))))))))))))));
    let wjN := step (start wjM);
    let wjO := step (step wjN);
    let wjP := step (step wjO);
    let wjQ := step (step wjP);
    let wjR := step (step wjQ);
    let wjS := step (step wjR);
    let wjT := step (step wjS);
    let wjU := step (step wjT);
    let wjV := step (step wjU);
    let wjW := aP (plusW wjN) (sP 2 (plusW wjV));
    let wjX := step (step wjV);
    let wjY := plusW (step wjT);
    let wjZ := @Rules.npowLit false (raa) 43 rfl;
    let wka := minusW (step wjT);
    let wkb := sumW (sumW (sumW (mulW 2076918743413930588442153230202306559 (testLT (Pack.zeroM (Pack.Env.mk kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22
       (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 (Pack.up kQ22 1)))))))))))))))))))) wjM)) (plusW wjX) waE)) (mulW 51539607551 (testLT (sM 100 (minusW wjV)) (sP 70 (plusW wjX))
       waF.2))) (sumW (mulW 1638399 (testLT (minusW (step wjU)) (plusW wjS) wbE)) (mulW kQ6 (testRev (minusW (step wjV)) (plusW (step wjQ)) wde)))) (sumW (sumW (mulW kQ6 (testEq (minusW (step wjO)) (sP 43 wjY) wjZ.2.2.1)) (mulW kQ6 (testRev (minusW (start
       wjM)) (plusW (step wjR)) wdU))) (sumW (mulW kQ6 (testRev (sM 4 wka) (plusW wjO) wcK.2.1)) (sumW (mulW kQ6 (testRev (sM 40 wka) (plusW (start wjM)) waJ.2.1)) (mulW kQ6 (testEq (minusW wjP) (plusW (step wjN)) wdW)))));
    let wkc := sP 1048576 (plusW wjX);
    let wkd := @Rules.mul_rules false (raa ^ 43) (rad * rag);
    let wke := wkd.2.2.2.2;
    let wkf := wke.2.2.2.2.2.2.1 (wkd.1 (wjZ.2.1 wbj) wef);
    let wkg := sumW (sumW (mulW kQ6 (testRev (minusW (step wjP)) (plusW (step wjV)) wdc)) (mulW 1638399 (testLE (sM 1048576 (nM (plusW (step wjS)))) (plusW (step wjU)) waV))) (sumW (mulW kQ6 (testLT (sM 65536 (minusW wjT)) (aP wjY wkc) wbh)) (sumW (mulW 24
       (testLT (sM 65536 (minusW wjS)) (aP (plusW wjT) wkc) web)) (mulW kQ6 (testEq (minusW wjN) (aP (plusW (step wjO)) (plusW wjP)) wkf))));
    let wkh := sumW (mulW kQ6 (testRev (aM (minusW (step wjN)) (minusW wjO)) (plusW (step wjP)) wcM)) (mulW kQ6 (testRev (aM (minusW (step wjS)) (minusW (step wjR))) (plusW wjU) weh));
    let wki := mulW 112589990684262374 (testLT (sM kQ1 (minusW wjX)) (plusW wjT) wbG);
    let wkj := mulW kQ6 (testLE (minusW wjU) (aP (plusW wjQ) (sP 1 (plusW wjV))) wdR);
    let wkk := aM (minusW (step wjQ)) (minusW wjQ);
    let wkl := @RealTerm.scale 256 (raa);
    let wkm := @RealTerm.scale 8 waq;
    let wkn := stack wak (stack waj (stack wdg (stack waq (stack 1 (@Pack.Slots.nil kQ23)))));
    let wko := step (start wkn);
    let wkp := step (step wko);
    let wkq := plusW (step wkp);
    let wkr := @RealTerm.notLe (raa ^ 2) wkl (@revLe (@RealTerm.le (raa ^ 2) wkl) wdg (@RealTerm.add waj wkm) (@Rules.compareLe false false false 0 8 (raa ^ 2) (raa) (wdV.1 wbj)) (endLT (aP (plusW wko) (sP 8 (plusW wkp))) (minusW (step wko)) 24 (sumW (sumW
       (mulW 30223145490365729341439859 (testLT (Pack.zeroM (Pack.Env.mk kQ23 (Pack.up kQ23 (Pack.up kQ23 (Pack.up kQ23 (Pack.up kQ23 (Pack.up kQ23 1))))) wkn)) wkq waE)) (mulW 1 (testLT (sM 100 (minusW wkp)) (sP 70 wkq) waF.2))) (sumW (mulW 24 (testRev (sM 2
       (minusW wko)) (plusW (step wko)) wdV.2.1)) (sumW (mulW 24 (testLT (sM 65536 (minusW (start wkn))) (aP (plusW wko) (sP 1048576 wkq)) wbh)) (mulW 1638399 (testLT (sM kQ1 (minusW (step wkp))) (plusW (start wkn)) wbG))))) rfl));
    let wks := @RealTerm.scale 256 (raa ^ 2);
    let wkt := stack wak (stack waj (stack wbO (stack wdg (stack waq (stack 1 (@Pack.Slots.nil kQ24))))));
    let wku := step (start wkt);
    let wkv := step (step wku);
    let wkw := step (step wkv);
    let wkx := @RealTerm.notLe (raa ^ 4) wks (@revLe (@RealTerm.le (raa ^ 4) wks) wbO (@RealTerm.add wdg wkm) (@Rules.compareLe false false false 0 8 (raa ^ 4) (raa ^ 2) (wcK.1 wbj)) (endLT (aP (plusW wkv) (sP 8 (plusW (step wkv)))) (minusW (step wku)) 24
       (sumW (sumW (mulW 60446290980731458682879859 (testLT (Pack.zeroM (Pack.Env.mk kQ24 (Pack.up kQ24 (Pack.up kQ24 (Pack.up kQ24 (Pack.up kQ24 (Pack.up kQ24 (Pack.up kQ24 1)))))) wkt)) (plusW wkw) waE)) (sumW (mulW 1 (testLT (sM 100 (minusW (step wkv))) (sP
       70 (plusW wkw)) waF.2)) (mulW 24 (testRev (sM 4 (minusW wku)) (plusW (step wku)) wcK.2.1)))) (sumW (mulW 24 (testEq (minusW wkv) (sP 2 (plusW wku)) wdV.2.1)) (sumW (mulW 49 (testLT (sM 65536 (minusW (start wkt))) (aP (plusW wku) (sP 1048576 (plusW
       wkw))) wbh)) (mulW 3276799 (testLT (sM kQ1 (minusW wkw)) (plusW (start wkt)) wbG))))) rfl));
    let wky := @RealTerm.scale 256 (raa ^ 4);
    let wkz := stack wac (stack wak (stack waj (stack wbO (stack waq (stack 1 (@Pack.Slots.nil kQ25))))));
    let wkA := step (start wkz);
    let wkB := step (step wkA);
    let wkC := step (step wkB);
    let wkD := plusW (step wkA);
    let wkE := @RealTerm.notLe (raa ^ 40) wky (@revLe (@RealTerm.le (raa ^ 40) wky) wac (@RealTerm.add wbO wkm) (@Rules.compareLe false false false 0 8 (raa ^ 40) (raa ^ 4) (waJ.1 wbj)) (endLT (aP (plusW wkB) (sP 8 (plusW (step wkB)))) (minusW (start wkz)) 24
       (sumW (sumW (mulW 1088033237653166256291839859 (testLT (Pack.zeroM (Pack.Env.mk kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 (Pack.up kQ25 1)))))) wkz)) (plusW wkC) waE)) (sumW (mulW 1 (testLT (sM 100 (minusW (step wkB)))
       (sP 70 (plusW wkC)) waF.2)) (mulW 24 (testEq (minusW wkB) (sP 4 wkD) wcK.2.1)))) (sumW (mulW 24 (testRev (sM 40 (minusW (step wkA))) (plusW (start wkz)) waJ.2.1)) (sumW (mulW 899 (testLT (sM 65536 (minusW wkA)) (aP wkD (sP 1048576 (plusW wkC))) wbh))
       (mulW 58982399 (testLT (sM kQ1 (minusW wkC)) (plusW wkA) wbG))))) rfl));
    let wkF := @Monomial.Proof.single (raa ^ 2);
    let wkG := @chainSW waa (rad * rag) (rab) wef (@RealTerm.eqGe (rab) (rad * rag) wcN);
    let wkH := @Project.posLt (rab) wkl (raa ^ 2) (@RealTerm.scale 256 (raa * rab)) (raa ^ 2 * rab) (@Monomial.Proof.scale (rab) 256 (raa) (raa * rab) (@Monomial.Proof.join (rab * raa) (raa * rab) (raa * (rab * 1)) (@Monomial.Proof.merge (rab) (raa) (rab * 1)
       (raa * 1) (raa * (rab * 1)) whd wix (@Monomial.Proof.takeR (raa) (rab * 1) 1 (rab * 1) (@Monomial.Proof.right (rab * 1)))) (@Monomial.Proof.merge (raa) (rab) (raa * 1) (rab * 1) (raa * (rab * 1)) wix whd (@Monomial.Proof.takeL (raa) 1 (rab * 1) (rab *
       1) (@Monomial.Proof.left (rab * 1)))))) (@Monomial.Proof.join (rab * raa ^ 2) (raa ^ 2 * rab) (rab * (raa ^ 2 * 1)) (@Monomial.Proof.merge (rab) (raa ^ 2) (rab * 1) (raa ^ 2 * 1) (rab * (raa ^ 2 * 1)) whd wkF (@Monomial.Proof.takeL (rab) 1 (raa ^ 2 * 1)
       (raa ^ 2 * 1) (@Monomial.Proof.left (raa ^ 2 * 1)))) (@Monomial.Proof.merge (raa ^ 2) (rab) (raa ^ 2 * 1) (rab * 1) (rab * (raa ^ 2 * 1)) wkF whd (@Monomial.Proof.takeR (rab) (raa ^ 2 * 1) 1 (raa ^ 2 * 1) (@Monomial.Proof.right (raa ^ 2 * 1))))) wkG
       wkr;
    let wkI := @RealTerm.le ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) waa;
    let wkJ := stack (Real.exp (-c * rac)) (stack (Real.exp (-c * rac) * (1 / 2)⁻¹) wbP);
    let wkK := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wkJ;
    let wkL := step (start wkJ);
    let wkM := endLT (Pack.zeroP wkK) (minusW wkL) 0 (sumW (mulW 1 (testLT (Pack.zeroM wkK) (plusW (start wkJ)) waG.1)) (testRev (sM 2 (minusW (start wkJ))) (plusW wkL) (@Rules.Scale.linear (Real.exp (-c * rac) * (1 / 2)⁻¹) (Real.exp (-c * rac)) false 2 0
       waX))) rfl;
    let wkN := start (stack ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) (stack ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) (stack 1 (@Pack.Slots.nil 16))));
    let wkO := plusW (step wkN);
    let wkP := step (step wkN);
    let wkQ := @Rules.add_rule ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) 1;
    let wkR := stack ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) (stack 1 (@Pack.Slots.nil kQ26));
    let wkS := step (start wkR);
    let wkT := start (stack wht (stack 1 (stack ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) (@Pack.Slots.nil 8453972567412253592813589606905651920916))));
    let wkU := plusW (step wkT);
    let wkV := step (step wkT);
    let wkW := @Rules.L false ((rc count2));
    let wkX := start (stack whs (stack wkW (stack wht (stack 1 (@Pack.Slots.nil 128997384146305139050500329695215676)))));
    let wkY := step (step wkX);
    let wkZ := minusW (step wkY);
    let wla := stack whD (stack 1 (@Pack.Slots.nil 42999038971768980945638303852527656));
    let wlb := start (stack wkW wla);
    let wlc := step (step wlb);
    let wld := start (stack whA wla);
    let wle := step (step wld);
    let wlf := start (stack whz (stack whA (stack wdh (stack 1 (@Pack.Slots.nil 42999038971768980945638303852527676)))));
    let wlg := step (step wlf);
    let wlh := minusW (step wlg);
    let wli := start (stack wcd (stack whC (stack whz (stack 1 (@Pack.Slots.nil 512584547516602769630822412)))));
    let wlj := step (step wli);
    let wlk := sM kQ27 (minusW (step wlj));
    let wll := start (stack waj (stack wcd (stack 1 (@Pack.Slots.nil 256292273758301384815411416))));
    let wlm := step (step wll);
    let wln := endLT (sP kQ27 (plusW wlm)) (minusW (step wll)) 0 (sumW (mulW 52 (testLT (sM kQ11 (minusW wlm)) (plusW wll) wfX)) (testRev (sM 53 (minusW wll)) (plusW (step wll)) wgw.2.1)) rfl;
    let wlo := @RealTerm.eqGe whC wcd wip;
    let wlp := @Rules.compareEq false ((rc count2)) (rae * rai) wiu;
    let wlq := start (stack whs (stack whp (stack whq (stack 1 (@Pack.Slots.nil 17199669034907231620972405168537612)))));
    let wlr := step (step wlq);
    let wls := minusW (step wlr);
    let wlt := start (stack (raa ^ 2 * rab) (stack wdi (stack 1 (@Pack.Slots.nil 8599676061130948447037914374995972))));
    let wlu := step (step wlt);
    let wlv := start (stack wdf (stack wdg (stack wdh (stack 1 (@Pack.Slots.nil 131220643022627997543913488396)))));
    let wlw := step (step wlv);
    let wlx := minusW (step wlw);
    let wly := start (stack waj (stack wdg (stack 1 (@Pack.Slots.nil 72057044273725452))));
    let wlz := step (step wly);
    let wlA := start (stack wak (stack waj (stack 1 (@Pack.Slots.nil 36028522141319172))));
    let wlB := step (step wlA);
    let wlC := start (stack wbn (stack wak wgt));
    let wlD := step (step wlC);
    let wlE := @Rules.L false (rag);
    let wlF := stack wlE (stack wdh (stack wbV (stack 1 (@Pack.Slots.nil kQ28))));
    let wlG := step (start wlF);
    let wlH := step (step wlG);
    let wlI := endLT (sP kQ13 (plusW wlH)) (minusW wlG) 0 (sumW (testLT (sM kQ13 (minusW wlH)) (plusW (step wlG)) wgC) (sumW (testLT (Pack.zeroM (Pack.Env.mk kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 (Pack.up kQ28 1)))) wlF)) (plusW (start wlF)) (@chainSW
       waa wbU wlE (@chainSW waa (rad * Rules.L false rah) wbU wgT wcx) (@RealTerm.eqGe wlE wbU (@Rules.compareEq false (rag) (rah ^ m) wcX)))) (testRev (aM (minusW (step wlG)) (minusW (start wlF))) (plusW wlG) (wee.2.2.2.2.2.2.2.2.2.2.1 wef)))) rfl;
    let wlJ := @RealTerm.scale kQ29 1;
    let wlK := start (stack whv (stack (raa * rab) (stack 1 (@Pack.Slots.nil 8599992973776283173934490802454532))));
    let wlL := step (step wlK);
    let wlM := @Rules.L false (rab);
    let wlN := start (stack wlM (stack whv (stack waj (stack 1 (@Pack.Slots.nil 131225478725834399016334393356)))));
    let wlO := step (step wlN);
    let wlP := minusW (step wlO);
    let wlQ := @Rules.mul_rules false ((rc count2)) (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z));
    let wlR := wlQ.2.2.2.2;
    let wlS := @RealTerm.le ((rc count2)) waa;
    let wlT := (@Rules.nat_rules count2).1;
    let wlU := stack whz (stack whA (stack wdh wbP));
    let wlV := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wlU;
    let wlW := step (start wlU);
    let wlX := Pack.zeroM wlV;
    let wlY := stack wcd (stack whC (stack whz wbP));
    let wlZ := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wlY;
    let wma := step (start wlY);
    let wmb := Pack.zeroM wlZ;
    let wmc := wlQ.1 (@RealTerm.notLe ((rc count2)) waa (@revEq wlS wkW waa (@skipGuard wlS (@RealTerm.le waa ((rc count2))) (@RealTerm.eq wkW waa) ((@Rules.log_rules false ((rc count2))).1) wlT) (@chainSW waa whD wkW (@chainSW waa whA whD (endLT (Pack.zeroP
       wlV) (minusW wlW) 0 (sumW (testLT wlX (plusW (start wlU)) (endLT (Pack.zeroP wlZ) (minusW (step wma)) 0 (sumW (testLT wmb (plusW wma) (@chainSW waa wcd whC wjz wlo)) (sumW (testLE wmb (plusW (start wlY)) wjA) (testRev (aM (minusW wma) (minusW (start
       wlY))) (plusW (step wma)) wjk))) rfl)) (sumW (testLE wlX (plusW (step wlW)) (@RealTerm.weaken waa wdh (@chainSW waa wbN wdh wcG (@RealTerm.eqGe wdh wbN wdW)))) (testRev (aM (minusW (start wlU)) (minusW (step wlW))) (plusW wlW) wjm))) rfl)
       (@RealTerm.eqGe whD whA wiG)) (@RealTerm.eqGe wkW whD wlp)))) wiZ;
    let wmd := stack whp (stack whq (stack wbN (stack whr (stack (@Rules.L false ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))))) (stack wdh (stack whs (stack wht (stack (raa ^ 43 * rab) (stack (raa
       ^ 43 * (rad * rag)) (stack (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (stack (-(raa ^ 43 * rab)) (stack whu (stack whv (stack wcd (stack whw (stack wgJ (stack wgF (stack (raa ^ 40) (stack whz (stack whA (stack (raa * rab) (stack whB (stack
       (raa ^ 2) (stack wgm (stack wgi (stack (rad * Rules.L false rah) (stack wbV (stack wbU (stack wch (stack (raa ^ 4) (stack wak (stack waj (stack (rac) (stack (raa) (stack (raa ^ 2 * rab) (stack whC (stack whD (stack waq (stack wbo (stack whE (stack 1
       (stack whF (@Pack.Slots.nil kQ30)))))))))))))))))))))))))))))))))))))))))));
    let wme := step (start wmd);
    let wmf := step (step wme);
    let wmg := step (step wmf);
    let wmh := step (step wmg);
    let wmi := step (step wmh);
    let wmj := step (step wmi);
    let wmk := step (step wmj);
    let wml := step (step wmk);
    let wmm := step (step wml);
    let wmn := step (step wmm);
    let wmo := step (step wmn);
    let wmp := step (step wmo);
    let wmq := step (step wmp);
    let wmr := step (step wmq);
    let wms := step (step wmr);
    let wmt := step (step wms);
    let wmu := step (step wmt);
    let wmv := step (step wmu);
    let wmw := step (step wmv);
    let wmx := plusW (step wmw);
    let wmy := stack ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)))) (stack (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) (stack
       (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (stack ((Real.exp (-c * rac) / (1 / 2)) ^ count5) (stack (Real.exp (-(raa ^ 43 * rab))) (@Pack.Slots.nil 2100)))));
    let wmz := step (start wmy);
    let wmA := step (step wmz);
    let wmB := plusW (step wmz);
    let wmC := @Monomial.Proof.single ((Real.exp (-c * rac) / (1 / 2)) ^ count5);
    let wmD := @Monomial.Proof.single ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1);
    let wmE := @Monomial.Proof.right ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1);
    let wmF := wii.2.1 wkM;
    let wmG := @RealTerm.scale 256 ((Real.exp (-c * rac) / (1 / 2)) ^ count5);
    let wmH := stack wab (stack wjJ (stack wbN (stack wjL (stack (raa ^ 43) (stack wdh (stack (raa ^ 43 * rab) (stack (raa ^ 43 * (rad * rag)) (stack (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (stack (-(raa ^ 43 * rab)) (stack whu (stack whx (stack
       whw (stack wgJ (stack wgF (stack why (stack wgm (stack wgi (stack wbV (stack (rad * Rules.L false rah) (stack wbU (stack wch (stack wak (stack waj (stack waq (stack (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf) (stack wbo (stack 1
       (@Pack.Slots.nil kQ31))))))))))))))))))))))))))));
    let wmI := step (start wmH);
    let wmJ := step (step wmI);
    let wmK := step (step wmJ);
    let wmL := step (step wmK);
    let wmM := step (step wmL);
    let wmN := step (step wmM);
    let wmO := step (step wmN);
    let wmP := step (step wmO);
    let wmQ := step (step wmP);
    let wmR := step (step wmQ);
    let wmS := step (step wmR);
    let wmT := step (step wmS);
    let wmU := plusW (step wmT);
    let wmV := Pack.Env.mk kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31
       (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 (Pack.up kQ31 1)))))))))))))))))))))))))))) wmH;
    let wmW := Pack.zeroM wmV;
    let wmX := step (step wmT);
    let wmY := step (step wmX);
    let wmZ := sP 1048576 (plusW wmY);
    let wna := wjZ.1 wiL;
    let wnb := minusW (step wmQ);
    let wnc := @RealTerm.scale 4 (raa ^ 43);
    let wnd := @RealTerm.add wnc (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf);
    let wne := @RealTerm.scale 4 (raa ^ 43 * rab);
    let wnf := @RealTerm.add wne (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab));
    let wng := @Monomial.Proof.single (raa ^ 43);
    let wnh := stack (raa ^ 43 * rab) (stack (raa ^ 43 * (rad * rag)) (stack (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (stack (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (@Pack.Slots.nil 40))));
    let wni := step (start wnh);
    let wnj := step (step wni);
    let wnk := Pack.zeroM (Pack.Env.mk kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30
       (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30
       (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 (Pack.up kQ30 1))))))))))))))))))))))))))))))))))))))))))) wmd);
    let wnl := step (step wmw);
    let wnm := step (step wnl);
    let wnn := plusW (step wmr);
    let wno := plusW (step wmk);
    let wnp := plusW (step wmt);
    let wnq := minusW (step wmt);
    let wnr := sP 1048576 (plusW wnm);
    let wns := @Rules.mul_rules false ((Real.exp (-c * rac) / (1 / 2)) ^ count5) ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)));
    let wnt := minusW (step wmi);
    Classical.byContradiction (fun hB7318 =>
    let wnu := @Asym.realNLe (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) (Real.exp (-(raa ^ 43 * rab)) / 2) hB7318;
    let wnv := @chainWS waa (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) (@RealTerm.weaken waa (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) wiT) wnu;
    @splitGuard waa (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (fun hB1067 => endW (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW wax) way waA)) (mulW 1267650570005083910031461816729319 (testLT waB waD waE))) (sumW (mulW 3 (testLT (sM 100 (minusW
       waC)) (sP 70 waD) waF.2)) (mulW 399 (testEq (minusW (step wat)) (plusW (step was)) waG.2)))) (sumW (sumW (mulW 399 (testEq (minusW (start war)) (plusW waC) waH)) (mulW 26214399 (testEq (minusW (step wav)) (plusW wau) waI))) (sumW (mulW 26214399 (testRev
       (sM 40 (minusW (step waw))) (plusW was) waJ.2.1)) (mulW 399 (testEq (minusW (step was)) (minusW (step wax)) waP))))) (sumW (sumW (sumW (mulW 26214399 (testRev (minusW wav) (plusW wat) waS)) (mulW 24 (testLE (sM 1048576 (nM (plusW (step wav)))) (plusW
       wax) waV))) (sumW (mulW 399 (testEq (minusW (step wau)) (aP (plusW (step wat)) (plusW (start war))) waY)) (mulW kQ4 (testLT (sM 65536 (minusW waw)) (aP way waZ) wbh)))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW wau) (minusW was)) (plusW wav) wbk))
       (mulW 399 (testLT (sM 65536 (minusW wat)) (aP (plusW (step wax)) waZ) wbl))) (sumW (mulW kQ5 (testLT (sM kQ1 (minusW (step waC))) (plusW waw) wbG)) (mulW 399 (testLE waB (plusW (step wau)) (@RealTerm.notLt wag waa (@revLt (@RealTerm.lt wag waa) (raj *
       Rules.L false (Real.exp (-c * rac) / (1 / 2))) waa (wbH.1 (@RealTerm.notLe (raj) waa (@revEq wbI wbJ waa (@skipGuard wbI (@RealTerm.le waa (raj)) (@RealTerm.eq wbJ waa) ((@Rules.log_rules false (raj)).1) wbK) (@chainSW waa wbL wbJ (@chainSW waa wbM wbL
       (endLT (Pack.zeroP wbR) (minusW (step wbS)) 0 (sumW (testLT wbT (plusW (start wbQ)) wcG) (sumW (testLE wbT (plusW wbS) (@RealTerm.weaken waa wbO (endLT (Pack.zeroP wcI) (minusW wcJ) 0 (sumW (mulW 3 (testLT (Pack.zeroM wcI) (plusW (start wcH)) wbg))
       (testRev (sM 4 (minusW (start wcH))) (plusW wcJ) wcK.2.1)) rfl))) (testRev (aM (minusW (start wbQ)) (minusW wbS)) (plusW (step wbS)) wcM))) rfl) (@RealTerm.eqGe wbL wbM wdc)) (@RealTerm.eqGe wbJ wbL wde))))) hB1067)))))))) rfl) (fun hB7316 =>
    let wnw := wem.2 hB7316;
    let wnx := @RealTerm.notLe waa wag (@revLe wfN waa (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) wfO hB7316);
    let wny := endLT wer wes 4 (sumW (testLT wet wev (endLT wex wez 0 (sumW (mulW 65535 (testLT weA weB (endLT weF weG 0 (sumW (testLT weH weI (endLT weM weN 4 (sumW (mulW 4 (testLT weP weQ (endLT weV weW 0 (sumW (testLT weX weY (endLT wfb wfc 19 (sumW wfe
       (sumW (mulW 9 (testLT (nM wfd) wff (endLT wfk wfl 0 (sumW wfm (sumW wfo (mulW 9 (testLT wfp wfq (@Rules.compareLt false false true 0 1 1 (-c * rac) waE (endLT (plusW wft) wfu 99 (sumW (mulW 1 (testLT wfv wfw (endLT wfz wfB 0 (sumW (testLT wfC wfD (endLT
       wfG wfI 0 (sumW wfL (sumW (mulW 99 (testLT (minusW wfF) wfM wnx)) wfP)) rfl)) wfQ) rfl))) wfR) rfl)))))) rfl))) wfS)) rfl)) (sumW wfY (mulW 4 (testRev wfZ (plusW weS) (wgb.2 (wga.1 wnx wgc)))))) rfl))) (sumW wgX (mulW 24 (testRev wgY (plusW weL) (wgZ.2
       (@chainWS (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag)) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) waa whg (@chainWS (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (raj * Rules.L false
       (Real.exp (-c * rac) / (1 / 2))) waa whj hB7316))))))) rfl)) whk) rfl))) (mulW 4 (testLT whl whm (whn.2 (@RealTerm.weaken (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) waa hB7316))))) rfl)) who) rfl;
    let wnz := wem.2 hB7316;
    let wnA := @RealTerm.notLe waa wag (@revLe wfN waa (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) wfO hB7316);
    let wnB := endLT wer wes 4 (sumW (testLT wet wev (endLT wex wez 0 (sumW (mulW 65535 (testLT weA weB (endLT weF weG 0 (sumW (testLT weH weI (endLT weM weN 4 (sumW (mulW 4 (testLT weP weQ (endLT weV weW 0 (sumW (testLT weX weY (endLT wfb wfc 19 (sumW wfe
       (sumW (mulW 9 (testLT (nM wfd) wff (endLT wfk wfl 0 (sumW wfm (sumW wfo (mulW 9 (testLT wfp wfq (@Rules.compareLt false false true 0 1 1 (-c * rac) waE (endLT (plusW wft) wfu 99 (sumW (mulW 1 (testLT wfv wfw (endLT wfz wfB 0 (sumW (testLT wfC wfD (endLT
       wfG wfI 0 (sumW wfL (sumW (mulW 99 (testLT (minusW wfF) wfM wnA)) wfP)) rfl)) wfQ) rfl))) wfR) rfl)))))) rfl))) wfS)) rfl)) (sumW wfY (mulW 4 (testRev wfZ (plusW weS) (wgb.2 (wga.1 wnA wgc)))))) rfl))) (sumW wgX (mulW 24 (testRev wgY (plusW weL) (wgZ.2
       (@chainWS (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf * (rad * rag)) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) waa whg (@chainWS (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (raj * Rules.L false
       (Real.exp (-c * rac) / (1 / 2))) waa whj hB7316))))))) rfl)) whk) rfl))) (mulW 4 (testLT whl whm (whn.2 (@RealTerm.weaken (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) waa hB7316))))) rfl)) who) rfl;
    let wnC := @RealTerm.notLe wjG wjH (@revLe wjI wdk wjK (@Rules.compareLe false true false 0 2 (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (raa ^ 43 * (rad * rag)) wnB) (endLT wjW (minusW wjR) kQ6 (sumW wkb (sumW wkg (sumW wkh (sumW wki (sumW wkj
       (mulW kQ6 (testRev wkk (plusW wjR) wnz))))))) rfl));
    @splitGuard (Real.exp (raa * rab)) (outer (z, m) (V z)) (fun hB5909 => endW (sumW wdX (sumW wec (sumW wei (sumW wej (sumW (mulW kQ6 (testRev wek wel wnw)) (mulW kQ6 (testLE wen weo (@Rules.compareLe false true false 0 3 (raj * Rules.L false (Real.exp (-c *
       rac) / (1 / 2))) (raa ^ 2 * rab) wny (endLE whM (sM 8 (minusW wib)) 2 (sumW (sumW (sumW (sumW (sumW (mulW 3 (testLE (minusW whH) (plusW (step whU)) (@liftLe false (outer (z, m) (V z)) (Real.exp (raa * rab)) ho.2 ho.1))) (mulW kQ32 (testLT wic (plusW
       wif) waE))) (sumW (mulW kQ33 (testRev wic (plusW wie) wbv)) (sumW (mulW kQ34 (testLT (sM 100 (minusW (step wid))) (sP 70 (plusW wif)) waF.2)) (mulW kQ35 (testLT (minusW whY) (plusW (step whV)) wgz))))) (sumW (sumW (mulW 3 (testEq (minusW (step whU))
       (plusW whU) wig.2)) (sumW (mulW 3 (testRev (minusW whN) (plusW (step whN)) wih.2)) (mulW 3 (testEq (minusW whP) (plusW (step whL)) wii.2.2.1)))) (sumW (mulW 3 (testRev (nM (plusW (step whK))) (plusW whN) wij)) (sumW (mulW 3 (testEq (minusW (step whH))
       (plusW wib) wik.2)) (mulW 3 (testEq (minusW (start whG)) wil waH)))))) (sumW (sumW (sumW (mulW 335282171 (testRev (minusW (step whW)) wim wcw.2.1)) (sumW (mulW 3 (testEq (minusW (step wib)) win wip)) (mulW kQ36 (testRev (minusW (step whS)) (plusW wia)
       waR)))) (sumW (mulW 7 (testEq (minusW (step whO)) (sP 53 wiq) wgw.2.1)) (sumW (mulW 3 (testEq (minusW whK) (plusW (step whI)) wiv)) (mulW 3 (testEq (minusW whJ) (plusW whI) wdW))))) (sumW (sumW (mulW 3 (testEq (minusW (step whK)) (plusW whL) wiw)) (sumW
       (mulW 335282175 (testRev (minusW (step wif)) (plusW whO) wiy)) (mulW 3 (testEq (minusW wid) (plusW (step whT)) wiG)))) (sumW (mulW 3 (testRev (nM (plusW (start whG))) (plusW (step whP)) wiH)) (sumW (mulW kQ35 (testLE (sM 1048576 (minusW wia)) (plusW
       whY) wiI)) (mulW kQ37 (testLT (sM 65536 wiJ) (aP (plusW (step wia)) wiK) wiM))))))) (sumW (sumW (sumW (sumW (mulW 3 (testRev (aM (minusW (step whN)) (minusW (step whP))) (plusW (step whR)) wiO)) (sumW (mulW 3 (testLT (minusW (step whR)) (plusW whS)
       (@liftLt false (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) wnu wiT))) (mulW kQ38 (testLT (sM 65536 (minusW whZ)) (aP wiq wiK) wbh)))) (sumW (mulW
       kQ39 (testLT (sM 65536 (minusW whW)) (aP (plusW whX) wiK) wgB)) (sumW (mulW kQ40 (testLT (sM 65536 (minusW (step whV))) (aP (plusW whW) wiK) wgA)) (mulW 5115 (testLT (sM 65536 (minusW whO)) (aP (plusW whU) wiK) wiX))))) (sumW (sumW (mulW 3 (testEq
       (minusW (step whJ)) (aP (plusW (step whH)) (plusW whH)) wja)) (sumW (mulW kQ33 (testRev (aM (minusW whX) (minusW whQ)) (plusW (step whQ)) wgU)) (mulW 335282171 (testLT (sM 65536 (minusW (step whQ))) (aP (plusW (step whW)) wiK) wgV)))) (sumW (mulW 3
       (testEq (minusW whI) (aP (plusW whX) wim) wcF)) (sumW (mulW 335282175 (testRev (aM wiJ (minusW whX)) (plusW (step wie)) wjd)) (mulW 3 (testEq (minusW whS) (aP (plusW whR) (plusW whP)) (wje.2.2.2.2.1 wnv))))))) (sumW (sumW (sumW (mulW 335282175 (testRev
       (aM (minusW (step wie)) (minusW (step whX))) (plusW (step wif)) wjg)) (sumW (mulW 3 (testEq (minusW whT) (aP (plusW (step wib)) win) wjk)) (mulW 3 (testEq (minusW (step whT)) (aP (plusW whT) (plusW whJ)) wjm)))) (sumW (mulW 3 (testEq (minusW (step whI))
       (aP (plusW (step whJ)) (plusW wid)) wjF)) (sumW (mulW kQ33 (testLT (minusW wie) (aP (plusW whQ) (sP 1 wil)) wgS)) (mulW kQ41 (testLT (sM kQ1 (minusW wif)) (plusW whZ) wbG))))) (sumW (sumW (testLT (sM 4 (minusW whL)) whM (@RealTerm.notLe wjG wjH (@revLe
       wjI wdk wjK (@Rules.compareLe false true false 0 2 (raj * Rules.L false (Real.exp (-c * rac) / (1 / 2))) (raa ^ 43 * (rad * rag)) wny) (endLT wjW (minusW wjR) kQ6 (sumW wkb (sumW wkg (sumW wkh (sumW wki (sumW wkj (mulW kQ6 (testRev wkk (plusW wjR)
       wnw))))))) rfl)))) (sumW (mulW kQ42 (testLT (sM 256 (minusW (step wia))) (plusW whV) wkr)) (mulW kQ43 (testLT (sM 256 (minusW whV)) (plusW (step whY)) wkx)))) (sumW (mulW kQ36 (testLT (sM 256 (minusW (step whY))) (plusW (step whS)) wkE)) (sumW (mulW 19
       (testLT (sM 256 (minusW whU)) (plusW wib) wkH)) (mulW 3 (testLE (minusW whR) (aP (plusW whK) (sP 1 wil)) (@Rules.compareLe false false false 0 1 ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) ((rc count2) * (Real.exp (raa ^ 2 * rab)
       * outer (z, m) (V z))) (@RealTerm.notLe ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) waa (@revLe wkI (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) waa (@skipGuard
       wkI (@RealTerm.le waa ((Real.exp (-c * rac) / (1 / 2)) ^ count5)) (@RealTerm.le (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) waa) wje.1 (wii.1 (@RealTerm.weaken waa (Real.exp (-c * rac)
       * (1 / 2)⁻¹) wkM))) wnv)) (endLE (plusW wkN) (sM 2 (minusW (step wkN))) 0 (sumW (testEq (minusW wkN) (aP wkO (plusW wkP)) wkQ) (testLE (minusW wkP) wkO (endLE (plusW wkS) (minusW (start wkR)) 4 (sumW (testLT (sM kQ44 (minusW wkS)) (sP 5 (plusW (start
       wkR))) (endLT (sP kQ44 wkU) (sM 5 (minusW wkV)) 0 (sumW (mulW 65535 (testLT (sM kQ45 (minusW (step wkT))) (sP 5 (plusW wkT)) (endLT (sP kQ45 (plusW (step wkY))) (sM 5 (minusW wkY)) 0 (sumW (testLT (sM kQ46 wkZ) (sP 5 (plusW (step wkX))) (endLT (sP kQ46
       (plusW wlc)) (sM 5 (minusW wlb)) 0 (sumW (testLT (sM kQ46 (minusW wlc)) (sP 5 (plusW (step wlb))) (endLT (sP kQ46 (plusW wle)) (sM 5 (minusW (step wld))) 0 (sumW (testLT (sM kQ46 (minusW wle)) (sP 5 (plusW wld)) (endLT (sP kQ46 (plusW (step wlg))) (sM 5
       (minusW (step wlf))) 0 (sumW (mulW 4 (testLT (sM kQ47 wlh) (plusW wlf) (endLT (sP kQ47 (plusW (step wlj))) (minusW wlj) 0 (sumW (testLT wlk (plusW (step wli)) (@chainSW (@RealTerm.scale kQ27 1) wcd whC wln wlo)) (sumW (testLT wlk (plusW wli) wln)
       (testRev (aM (minusW (step wli)) (minusW wli)) (plusW wlj) wjk))) rfl))) (sumW (testLT (sM kQ18 wlh) (sP 5 (plusW wlg)) wgW) (mulW 4 (testRev (aM (minusW wlf) (minusW wlg)) (plusW (step wlf)) wjm)))) rfl)) (mulW 4 (testRev (minusW wld) (plusW (step
       wld)) wiG))) rfl)) (mulW 4 (testRev (minusW (step wlb)) (plusW wlb) wlp))) rfl)) (sumW (mulW 4 (testLT (sM kQ48 wkZ) (plusW wkX) (endLT (sP kQ48 (plusW (step wlr))) (minusW wlq) 0 (sumW (testLT (sM kQ49 wls) (plusW wlr) (@chainSW (@RealTerm.scale kQ49
       1) (raa ^ 2 * rab) whq (endLT (sP kQ49 (plusW wlu)) (minusW wlt) 0 (sumW (mulW 65535 (testLT (sM kQ50 (minusW wlu)) (plusW (step wlt)) (@chainSW (@RealTerm.scale kQ50 1) wdf wdi (endLT (sP kQ50 (plusW (step wlw))) (minusW wlv) 0 (sumW (testLT (sM kQ51
       wlx) (plusW (step wlv)) (endLT (sP kQ51 (plusW wlz)) (minusW (step wly)) 0 (sumW (mulW 1 (testLT (sM kQ52 (minusW wlz)) (plusW wly) (endLT (sP kQ52 (plusW wlB)) (minusW (step wlA)) 0 (sumW (mulW 65535 (testLT (sM kQ17 (minusW wlB)) (plusW wlA) (endLT
       (sP kQ17 (plusW wlD)) (minusW (step wlC)) 0 (sumW (mulW 65535 (testLT (sM 2097152 (minusW wlD)) (plusW wlC) wbF)) (testLT (sM 65536 (minusW wlC)) (aP (plusW (step wlC)) (sP 1048576 (plusW wlD))) web)) rfl))) (testLT (sM 65536 (minusW wlA)) (aP (plusW
       (step wlA)) (sP 1048576 (plusW wlB))) wbh)) rfl))) (testRev (sM 2 (minusW wly)) (plusW (step wly)) wdV.2.1)) rfl)) (sumW (testLT (sM kQ13 wlx) (plusW wlw) wlI) (testRev (aM (minusW (step wlv)) (minusW wlw)) (plusW wlv) weg))) rfl) (@RealTerm.eqGe wdi
       wdf wdY)))) (testLT (sM 65536 (minusW (step wlt))) (aP (plusW wlt) (sP 1048576 (plusW wlu))) (((@Rules.log_rules false (raa ^ 2 * rab)).2).1 ((((((@Rules.mul_rules false (raa ^ 2) (rab)).2).2).2).2).1 ((@Rules.powEvenRules (raa) 2 (@Rules.powEven 1)).1)
       wiW)))) rfl) (@RealTerm.eqGe whq (raa ^ 2 * rab) wik.2))) (sumW (testLT (sM kQ29 wls) (plusW (step wlq)) (@chainSW wlJ whB whp (@chainSW wlJ (raa * rab) whB (endLT (sP kQ29 (plusW wlL)) (minusW (step wlK)) 0 (sumW (mulW 65535 (testLT (sM kQ53 (minusW
       wlL)) (plusW wlK) (endLT (sP kQ53 (plusW (step wlO))) (minusW (step wlN)) 0 (sumW (testLT (sM kQ11 wlP) (plusW wlO) wfX) (sumW (testLT (sM kQ13 wlP) (plusW wlN) (@chainSW (@RealTerm.scale kQ13 1) wdh wlM wlI (@RealTerm.eqGe wlM wdh (@Rules.compareEq
       false (rab) (rad * rag) wcN)))) (testRev (aM (minusW wlO) (minusW wlN)) (plusW (step wlN)) (wiV.2.2.2.2.2.2.1 (wiU.1 wbj wkG))))) rfl))) (testLT (sM 65536 (minusW wlK)) (aP (plusW (step wlK)) (sP 1048576 (plusW wlL))) wiX)) rfl) (@RealTerm.eqGe whB (raa
       * rab) wig.2)) (@Rules.compareLe false false false 0 0 (Real.exp (raa * rab)) (outer (z, m) (V z)) wig.1 hB5909))) (testRev (aM (minusW wlr) (minusW (step wlq))) (plusW wlq) wja))) rfl))) (mulW 4 (testRev (aM (minusW (step wkX)) (minusW wkX)) (plusW
       wkY) (wlR.2.2.2.2.2.2.1 wmc))))) rfl))) (mulW 4 (testLT (sM 65536 (minusW wkT)) (aP (plusW wkV) (sP 1048576 wkU)) (((@Rules.log_rules false ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)))).2).1 (wlR.1 wlT (@RealTerm.weaken waa (Real.exp
       (raa ^ 2 * rab) * outer (z, m) (V z)) wiZ)))))) rfl)) (mulW 2113493141853063398203397401726407409658 (testLT (Pack.zeroM (Pack.Env.mk kQ26 (Pack.up kQ26 (Pack.up kQ26 1)) wkR)) (plusW wkS) waE))) rfl))) rfl)))))))))) rfl))))))))) rfl) (fun hB7314 =>
       @splitGuard wjG (@RealTerm.scale 8 (raa ^ 2 * rab)) (fun hB5981 => endW (sumW wdX (sumW wec (sumW wei (sumW wej (sumW (mulW kQ6 (testRev wek wel wnz)) (mulW kQ6 (testLE wen weo (@Rules.compareLe false true false 0 3 (raj * Rules.L false (Real.exp (-c *
       rac) / (1 / 2))) (raa ^ 2 * rab) wnB hB5981)))))))) rfl) (fun hB7312 => endW (sumW (sumW (sumW (sumW (sumW (mulW 3 (testLE (minusW (step wmj)) (aP (plusW (step wmf)) (sP 2 wmx)) (@Rules.compareLe false false false 0 2 (Real.exp (-(raa ^ 43 * rab)))
       ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)))) wih.1 (endLE (plusW (step wmA)) (sM 4 (minusW (start wmy))) 0 (sumW (sumW (mulW 3 (testLT (minusW (step wmz)) (plusW wmz) (@Asym.realNLe (((rc
       count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) (Real.exp (-(raa ^ 43 * rab)) / 2) hB7318))) (testRev (minusW (step wmA)) (sP 2 wmB) wiS)) (sumW (mulW 3 (testEq (minusW wmz) (aP (plusW (start
       wmy)) (plusW wmA)) (@Monomial.Proof.dist ((Real.exp (-c * rac) / (1 / 2)) ^ count5) ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) (@RealTerm.add ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) 1) (((rc count2) *
       (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^ count5) (@RealTerm.add ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)))) ((Real.exp (-c * rac) / (1 / 2))
       ^ count5)) (@Monomial.Proof.join ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1)) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * (Real.exp (-c * rac) / (1 / 2)) ^
       count5) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1)) (@Monomial.Proof.merge ((Real.exp (-c * rac) / (1 / 2)) ^ count5) ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V
       z)) + 1) ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * 1) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1)) wmC
       wmD (@Monomial.Proof.takeR ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) 1 ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) wmE)) (@Monomial.Proof.merge ((rc count2) * (Real.exp (raa ^ 2
       * rab) * outer (z, m) (V z)) + 1) ((Real.exp (-c * rac) / (1 / 2)) ^ count5) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) * 1) ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) (((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z,
       m) (V z)) + 1) * ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1)) wmD wmC (@Monomial.Proof.takeL ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)) + 1) 1 ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) ((Real.exp (-c * rac) / (1 / 2)) ^
       count5 * 1) (@Monomial.Proof.left ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1))))) (@Monomial.Proof.add ((Real.exp (-c * rac) / (1 / 2)) ^ count5) ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z))) 1 ((Real.exp (-c * rac) / (1 / 2)) ^
       count5 * ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)))) ((Real.exp (-c * rac) / (1 / 2)) ^ count5) (@Monomial.Proof.rfl' ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * ((rc count2) * (Real.exp (raa ^ 2 * rab) * outer (z, m) (V z)))))
       (@Monomial.Proof.join ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) ((Real.exp (-c * rac) / (1 / 2)) ^ count5) ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) (@Monomial.Proof.merge ((Real.exp (-c * rac) / (1 / 2)) ^ count5) 1 ((Real.exp (-c * rac) / (1
       / 2)) ^ count5 * 1) 1 ((Real.exp (-c * rac) / (1 / 2)) ^ count5 * 1) wmC (@Monomial.Proof.rfl' 1) wmE) wmC)) wkQ))) (sumW (mulW 507 (testLT (Pack.zeroM (Pack.Env.mk 2100 (Pack.up 2100 (Pack.up 2100 (Pack.up 2100 (Pack.up 2100 (Pack.up 2100 1))))) wmy))
       (plusW wmA) wmF)) (mulW 1 (testLT (sM 256 (minusW wmA)) wmB (@RealTerm.notLe (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) wmG (@revLe (@RealTerm.le (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) wmG) why (@RealTerm.add whw wkm) (@Rules.compareLe false false false 0 8
       (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) ((Real.exp (-c * rac) / (1 / 2)) ^ count5) wiT) (endLT (aP (plusW (step wmN)) (sP 8 wmU)) (minusW wmP) 99 (sumW (sumW (sumW (sumW (mulW 79077976524431645416150741091097026921630404149297429872009 (testLT wmW (plusW
       wmY) waE)) (sumW (mulW kQ54 (testRev wmW (plusW (step wmX)) wbv)) (mulW 12884901896 (testLT (sM 100 (minusW (step wmT))) (sP 70 (plusW wmY)) waF.2)))) (sumW (sumW (mulW kQ55 (testLT (minusW wmS) (plusW (step wmP)) wgz)) (mulW 99 (testRev (minusW wmM)
       (plusW (step wmM)) wih.2))) (sumW (mulW 99 (testEq (minusW (step wmN)) (plusW (step wmL)) wii.2.2.1)) (mulW 99 (testRev (nM (plusW (step wmK))) (plusW wmM) wij))))) (sumW (sumW (mulW 1521203931649611882676198224691199 (testRev (sM 43 (minusW wmT))
       (plusW wmJ) wjZ.2.2.1)) (sumW (mulW 99 (testEq (minusW (start wmH)) wmU waH)) (mulW 19660799 (testRev (minusW wmR) (plusW (step wmR)) wcw.2.1)))) (sumW (sumW (mulW 19660799 (testRev (minusW (step wmI)) (plusW wmK) wdW)) (mulW 99 (testEq (minusW (step
       wmK)) (plusW wmL) wiw))) (sumW (mulW 99 (testRev (nM (plusW (start wmH))) (plusW wmN) wiH)) (mulW kQ55 (testLE (sM 1048576 (nM (plusW wmX))) (plusW wmS) ((@Asym.costSpecs wch 1048576 (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf)
       (@Asym.envelopeRight wch wce wcf wgx)).2))))))) (sumW (sumW (sumW (mulW 99 (testRev (aM (minusW (step wmM)) (minusW wmN)) (plusW wmP) wiO)) (sumW (mulW 65411769060933310955076523661721599 (testLT (sM 65536 (minusW (step wmS))) (aP (plusW wmT) wmZ) wbh))
       (mulW 1288509849599 (testLT (sM 65536 (minusW wmQ)) (aP (plusW (step wmQ)) wmZ) wgB)))) (sumW (sumW (mulW 84443781503385599 (testLT (sM 65536 (minusW (step wmP))) (aP (plusW wmQ) wmZ) wgA)) (mulW 23211729914087095377749606399 (testLT (sM 65536 (minusW
       wmJ)) (aP (plusW (step wmJ)) wmZ) (((@Rules.log_rules false (raa ^ 43)).2).1 wna)))) (sumW (mulW kQ54 (testRev (aM wnb (minusW wmO)) (plusW (step wmO)) wgU)) (mulW 19660799 (testLT (sM 65536 (minusW (step wmO))) (aP (plusW wmR) wmZ) wgV))))) (sumW (sumW
       (mulW 19660799 (testRev (aM wnb (minusW (step wmR))) (plusW (step wmI)) wcF)) (sumW (mulW 299 (testLT (sM 65536 (minusW wmI)) (aP (plusW wmL) wmZ) (((@Rules.log_rules false (raa ^ 43 * (rad * rag))).2).1 (wke.1 wna (@chainWW waa (rab) (rad * rag) wiW
       (@RealTerm.eqLe (rab) (rad * rag) wcN)))))) (mulW 19660799 (testRev (aM (minusW wmJ) (minusW wmK)) (plusW wmI) wkf)))) (sumW (sumW (mulW kQ54 (testLT (minusW (step wmX)) (aP (plusW wmO) (sP 1 wmU)) wgS)) (mulW 4286825697177325466751895054694586777599
       (testLT (sM kQ1 (minusW wmY)) (plusW (step wmS)) wbG))) (sumW (mulW 99 (testLT (sM 4 (minusW wmL)) (minusW (step wmL)) wnC)) (mulW 5802932478521773844437401599 (testLT (aM (sM 4 (minusW (step wmJ))) (minusW wmX)) (Pack.zeroP wmV) (@RealTerm.notLe waa
       wnd (@revLe (@RealTerm.le waa wnd) waa wnf (@Project.posLe (rab) waa wnd waa wnf (@Monomial.Proof.zero (rab)) (@Monomial.Proof.add (rab) wnc (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf) wne (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) *
       (raf * rab)) (@Monomial.Proof.scale (rab) 4 (raa ^ 43) (raa ^ 43 * rab) (@Monomial.Proof.join (rab * raa ^ 43) (raa ^ 43 * rab) (rab * (raa ^ 43 * 1)) (@Monomial.Proof.merge (rab) (raa ^ 43) (rab * 1) (raa ^ 43 * 1) (rab * (raa ^ 43 * 1)) whd wng
       (@Monomial.Proof.takeL (rab) 1 (raa ^ 43 * 1) (raa ^ 43 * 1) (@Monomial.Proof.left (raa ^ 43 * 1)))) (@Monomial.Proof.merge (raa ^ 43) (rab) (raa ^ 43 * 1) (rab * 1) (rab * (raa ^ 43 * 1)) wng whd (@Monomial.Proof.takeR (rab) (raa ^ 43 * 1) 1 (raa ^ 43
       * 1) (@Monomial.Proof.right (raa ^ 43 * 1)))))) (@Monomial.Proof.join (rab * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf)) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * rab)) (rab * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹)
       * (raf * 1))) (@Monomial.Proof.merge (rab) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * raf) (rab * 1) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) (rab * (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1))) whd whc
       (@Monomial.Proof.takeL (rab) 1 (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1)) (@Monomial.Proof.left (Rules.L false (Real.exp (-c * rac) * (1 / 2)⁻¹) * (raf * 1))))) whe)) wkG)
       (endLT (aP (sP 4 (plusW (start wnh))) (plusW wnj)) (Pack.zeroM (Pack.Env.mk 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 1)))) wnh)) 0 (sumW (testRev (minusW wnj) (plusW (step wni)) whi) (sumW (mulW 3 (testEq (minusW (start wnh)) (plusW wni) wiw))
       (testLT (sM 4 (minusW wni)) (minusW (step wni)) wnC))) rfl)))))))))) rfl)))))))) rfl)))) (mulW kQ32 (testLT wnk (plusW wnm) waE))) (sumW (mulW kQ33 (testRev wnk (plusW wnl) wbv)) (sumW (mulW kQ34 (testLT (sM 100 (minusW (step wmw))) (sP 70 (plusW wnm))
       waF.2)) (mulW kQ35 (testLT (minusW wms) (plusW (step wmp)) wgz))))) (sumW (sumW (mulW 3 (testEq (minusW (step wmo)) (plusW wmo) wig.2)) (sumW (mulW 3 (testRev (minusW wmj) (plusW (step wmj)) wih.2)) (mulW 3 (testEq (minusW wml) (plusW (step wmi))
       wii.2.2.1)))) (sumW (mulW 3 (testRev (nM (plusW (step wmh))) (plusW wmj) wij)) (sumW (mulW 3 (testEq (minusW wme) (plusW wmv) wik.2)) (mulW 335282171 (testRev (minusW (step wmq)) wnn wcw.2.1)))))) (sumW (sumW (sumW (mulW 3 (testEq (minusW (step wmv))
       wno wip)) (mulW kQ36 (testRev (minusW (step wmm)) (plusW wmu) waR))) (sumW (mulW 7 (testEq (minusW (step wmk)) (sP 53 wnp) wgw.2.1)) (sumW (mulW 3 (testEq (minusW wmh) (plusW wmf) wiv)) (mulW 3 (testEq (minusW wmg) (plusW (step wme)) wdW))))) (sumW
       (sumW (mulW 3 (testEq (minusW (step wmh)) (plusW wmi) wiw)) (sumW (mulW 335282175 (testRev (minusW (step wnm)) (plusW wmk) wiy)) (mulW 3 (testEq (minusW wmw) (plusW (step wmn)) wiG)))) (sumW (mulW kQ35 (testLE (sM 1048576 (minusW wmu)) (plusW wms) wiI))
       (sumW (mulW kQ37 (testLT (sM 65536 wnq) (aP (plusW (step wmu)) wnr) wiM)) (mulW kQ38 (testLT (sM 65536 (minusW wmt)) (aP wnp wnr) wbh))))))) (sumW (sumW (sumW (sumW (mulW kQ39 (testLT (sM 65536 (minusW wmq)) (aP (plusW wmr) wnr) wgB)) (mulW kQ40 (testLT
       (sM 65536 (minusW (step wmp))) (aP (plusW wmq) wnr) wgA))) (sumW (mulW 5115 (testLT (sM 65536 (minusW wmk)) (aP (plusW wmo) wnr) wiX)) (sumW (mulW 3 (testEq (minusW (step wmg)) (aP (plusW wme) (plusW (start wmd))) wja)) (mulW kQ33 (testRev (aM (minusW
       wmr) (minusW (step wml))) (plusW wmm) wgU))))) (sumW (sumW (mulW 335282171 (testLT (sM 65536 (minusW wmm)) (aP (plusW (step wmq)) wnr) wgV)) (sumW (mulW 3 (testEq (minusW (step wme)) (aP (plusW wmr) wnn) wcF)) (mulW 335282175 (testRev (aM wnq (minusW
       wmr)) (plusW (step wnl)) wjd)))) (sumW (mulW 335282175 (testRev (aM (minusW (step wnl)) (minusW (step wmr))) (plusW (step wnm)) wjg)) (sumW (mulW 3 (testEq (minusW wmn) (aP (plusW (step wmv)) wno) wjk)) (mulW 3 (testEq (minusW (step wmn)) (aP (plusW
       wmn) (plusW wmg)) wjm)))))) (sumW (sumW (sumW (mulW 3 (testEq (minusW wmf) (aP (plusW (step wmg)) (plusW wmw)) wjF)) (mulW 3 (testEq (minusW (step wmf)) (aP (plusW wml) (plusW wmh)) (wns.2.2.2.2.2.2.2.2.2.2.1 (wns.1 wmF wmc))))) (sumW (mulW kQ33 (testLT
       (minusW wnl) (aP (plusW (step wml)) (sP 1 wmx)) wgS)) (sumW (mulW kQ41 (testLT (sM kQ1 (minusW wnm)) (plusW wmt) wbG)) (testLT (sM 4 (minusW wmi)) wnt wnC)))) (sumW (sumW (mulW kQ42 (testLT (sM 256 (minusW (step wmu))) (plusW wmp) wkr)) (sumW (mulW kQ43
       (testLT (sM 256 (minusW wmp)) (plusW (step wms)) wkx)) (mulW kQ36 (testLT (sM 256 (minusW (step wms))) (plusW (step wmm)) wkE)))) (sumW (mulW 19 (testLT (sM 256 (minusW wmo)) (plusW wmv) wkH)) (sumW (mulW 3 (testLT (minusW (start wmd)) (plusW (step
       wmo)) (@liftLt false (outer (z, m) (V z)) (Real.exp (raa * rab)) hB7314 ho.1))) (mulW 2 (testLT (sM 8 (minusW wmv)) wnt hB7312)))))))) rfl)))))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

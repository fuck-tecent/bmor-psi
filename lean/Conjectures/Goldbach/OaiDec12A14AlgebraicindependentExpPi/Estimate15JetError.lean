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
-- Arithmetic certificate for jetError. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 241785163922925834954355400
private abbrev kQ1 : ℕ := 170335432691452969216682038287435391536998760466866185969493624800
private abbrev kQ2 : ℕ := 18446744073709551616
private abbrev kQ3 : ℕ := 2170618320
private abbrev kQ4 : ℕ := 25904350386243531658232008
private abbrev kQ5 : ℕ := 49408627293097558316
private abbrev kQ6 : ℕ := 6476087596560882914557977
private abbrev kQ7 : ℕ := 6476087596560882914557952
private abbrev kQ8 : ℕ := 809510949570110364319744
private abbrev kQ9 : ℕ := 12352156823274389504
private abbrev kQ10 : ℕ := 233059562703290368
private abbrev kQ11 : ℕ := 3556206706688
private abbrev kQ12 : ℕ := 25629227375830138481541121228
private abbrev kQ13 : ℕ := 25629227375830138481541122028
private abbrev kQ14 : ℕ := 1039644974923418770719105112179635446033755314672648165785600
private abbrev kQ15 : ℕ := 212770944252174734759821512
private abbrev kQ16 : ℕ := 991482710765284539763129073471345016576356070621185200
private abbrev kQ17 : ℕ := 1267650600228229401496703205375799
private abbrev kQ18 : ℕ := 18446744073709551615999
private abbrev kQ19 : ℕ := 664613997892457936451903530140067430399
private abbrev kQ20 : ℕ := 4294967295999
private abbrev kQ21 : ℕ := 6407306843957534620385280207
private abbrev kQ22 : ℕ := 64073068439575346203852800
private abbrev kQ23 : ℕ := 1208925819614629173657600
private abbrev kQ24 : ℕ := 7737125245533625000132607999
private abbrev kQ25 : ℕ := 112589990684262399
private abbrev kQ26 : ℕ := 4056481920730333184069524783103999
private abbrev kQ27 : ℕ := 7378697629483820646399
private abbrev kQ28 : ℕ := 107374182399
private abbrev kQ29 : ℕ := 3868562622766813359059763199

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_jetError
    (a0 : ℝ)
    (ha : 1 ≤ a0)
    (z : ℕ)
    (m : ℕ)
    (evt290 : Asym.Wide false (@Asym.costOf 1048576 1) 3 (rc z))
    (evt579 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))) 3 (rc z))
    (evt646 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) (@Asym.envelope (@Asym.costOf 1048576 (Real.exp (a0 * ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (a0 * ((Nat.cast (8 * z ^ 53) : ℝ) + 1))))))) 3 (rc m)) :
    0 < Real.exp (a0 * ((rc (8 * z ^ 53)) + 1)) * ((a0 * ((rc (8 * z ^ 53)) + 1)) ^ (z ^ 44 * 2 ^ m) * (Real.exp (rc (z ^ 44 * 2 ^ m)) / (rc (z ^ 44 * 2 ^ m)) ^ (z ^ 44 * 2 ^ m)) * 2) ∧ Real.exp (a0 * ((rc (8 * z ^ 53)) + 1)) * ((a0 * ((rc (8 * z ^ 53)) + 1)) ^ (z ^ 44 * 2 ^ m) * (Real.exp (rc (z ^ 44 * 2 ^ m)) / (rc (z ^ 44 * 2 ^ m)) ^ (z ^ 44 * 2 ^ m)) * 2) ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) ^ 4 := by
  exact (
    let count7 : ℕ := z ^ 44 * 2 ^ m;
    let raa := (rc count7);
    let rab := (rc (8 * z ^ 53));
    let rac := (rc z);
    let rad := (rc 2);
    let rae := (rc (z ^ 53));
    let raf := (rc (z ^ 44));
    let rag := (rc (2 ^ m));
    let rah := (rc m);
    let rai := (rc 8);
    let raj := (rc (m * 2 ^ m));
    let waa := @Pack.Slots.nil 4;
    let wab := stack (raa ^ count7) waa;
    let wac := Pack.Env.mk 4 (Pack.up 4 1) wab;
    let wad := @RealTerm.zero;
    let wae := @Rules.inv_rules false (raa ^ count7);
    let waf := @Rules.mul_rules false (Real.exp raa) ((raa ^ count7)⁻¹);
    let wag := @Rules.exp_false (raa);
    let wah := @Rules.mul_rules false ((a0 * (rab + 1)) ^ count7) (Real.exp raa / raa ^ count7);
    let wai := @Rules.pow_rules false (a0 * (rab + 1)) count7;
    let waj := @Rules.mul_rules false a0 (rab + 1);
    let wak := @Rules.one_rule;
    let wal := @chainSW wad 1 a0 wak ha;
    let wam := @Pack.Slots.nil 12;
    let wan := stack (rab + 1) (stack (rab) (stack 1 wam));
    let wao := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wan;
    let wap := Pack.zeroM wao;
    let waq := step (start wan);
    let war := (@Rules.nat_rules (8 * z ^ 53)).1;
    let was := @Rules.add_rule (rab) 1;
    let wat := @Rules.mul_rules false (Real.exp (a0 * (rab + 1))) ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7));
    let wau := @Rules.exp_false (a0 * (rab + 1));
    let wav := stack (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2)) (stack (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7))) wam);
    let waw := step (start wav);
    let wax := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wav;
    let way := @Rules.Scale.nat 2;
    let waz := @Rules.Scale.right ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)) 2 false 2 1 way;
    let waA := @Monomial.Proof.dist (Real.exp (a0 * (rab + 1))) ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2) (@RealTerm.scale 2 ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7))) (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^
       count7 * (Real.exp raa / raa ^ count7) * 2)) (@RealTerm.scale 2 (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)))) (@Monomial.Proof.rfl' (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa /
       raa ^ count7) * 2))) (@Monomial.Proof.scale (Real.exp (a0 * (rab + 1))) 2 ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)) (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7))) (@Monomial.Proof.rfl'
       (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7))))) (@Rules.Scale.linear ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2) ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)) false 2 0 waz);
    let waB := (@Rules.pow_rules false (raa) count7).2;
    let waC := @Rules.mul_rules false (raf) (rag);
    let waD := (@Rules.npowLit false (rac) 44 rfl).2;
    let waE := @Asym.costOf 1048576 1;
    let waF := @Pack.Slots.nil 4194308;
    let waG := stack waE (stack 1 waF);
    let waH := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waG;
    let waI := step (start waG);
    let waJ := @Rules.nat_pow z 44;
    let waK := @RealTerm.eqGe (raf) (rac ^ 44) waJ;
    let waL := (@Rules.pow_rules false (rad) m).2;
    let waM := stack 2 (stack 1 wam);
    let waN := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waM;
    let waO := step (start waM);
    let waP := waL.1 (endLT (Pack.zeroP waN) (minusW (start waM)) 0 (sumW (mulW 1 (testLT (Pack.zeroM waN) (plusW waO) wak)) (testRev (sM 2 (minusW waO)) (plusW (start waM)) (@Rules.Scale.linear 2 1 false 2 0 way))) rfl);
    let waQ := @Rules.nat_pow 2 m;
    let waR := @chainSW wad (rad ^ m) (rag) waP (@RealTerm.eqGe (rag) (rad ^ m) waQ);
    let waS := @Rules.nat_mul (z ^ 44) (2 ^ m);
    let waT := @RealTerm.eqGe (raa) (raf * rag) waS;
    let waU := @Rules.L false (raa);
    let waV := @Rules.L false (rad ^ m * rac ^ 44);
    let waW := @Rules.L false (rah);
    let waX := @Rules.L false 2;
    let waY := @Rules.L false waX;
    let waZ := @Rules.L false (rah * Rules.L false rad);
    let wba := @Rules.L false (rac ^ 44);
    let wbb := @Rules.L false (rac);
    let wbc := @Rules.L false wbb;
    let wbd := @Rules.L false (rad ^ m);
    let wbe := @Rules.L false waU;
    let wbf := @Rules.L false (raa * Rules.L false raa);
    let wbg := @Rules.L false (raf * rag);
    let wbh := @Rules.L false 1;
    let wbi := stack (@Rules.L false (rah * rag)) (stack waU (stack waV (stack waW (stack waY (stack waZ (stack wba (stack (@Rules.L false (rac ^ 43)) (stack wbc (stack wbb (stack wbd (stack wbe (stack wbf (stack (@Rules.L false (rah * rad ^ m)) (stack waX
       (stack (@Rules.L false (rac ^ 43 * (rah * rag))) (stack wbg (stack wbh (stack 1 (@Pack.Slots.nil kQ0)))))))))))))))))));
    let wbj := step (start wbi);
    let wbk := step (step wbj);
    let wbl := step (step wbk);
    let wbm := step (step wbl);
    let wbn := step (step wbm);
    let wbo := step (step wbn);
    let wbp := step (step wbo);
    let wbq := step (step wbp);
    let wbr := plusW (step wbp);
    let wbs := @Rules.mul_rules false (raa) waU;
    let wbt := @Rules.Scale.K false 8 1;
    let wbu := @Asym.costOf 1048576 wbt;
    let wbv := @Asym.envelope waE wbu;
    let wbw := stack wbv (stack 1 waF);
    let wbx := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbw;
    let wby := step (start wbw);
    let wbz := @RealTerm.reflex wbv;
    let wbA := endLT (Pack.zeroP wbx) (minusW (start wbw)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbx) (plusW wby) wak)) (testLE (sM 1048576 (minusW wby)) (plusW (start wbw)) ((@Asym.costSpecs wbv 1048576 1 (@Asym.envelopeLeft wbv waE wbu wbz)).1))) rfl;
    let wbB := @RealTerm.weaken wad wbv wbA;
    let wbC := @chainWS wad wbv (rac) wbB (@Asym.wideHead false wbv 3 (rac) (id evt579));
    let wbD := @chainSW wad (raf * rag) (raa) (waC.1 (@chainSW wad (rac ^ 44) (raf) (waD.1 wbC) waK) waR) waT;
    let wbE := stack waV (stack wba (stack wbd wam));
    let wbF := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wbE;
    let wbG := Pack.zeroM wbF;
    let wbH := step (start wbE);
    let wbI := @Rules.mul_rules false (rah) (@Rules.L false (rad));
    let wbJ := @Asym.costOf 1048576 wbv;
    let wbK := @Asym.costOf 1048576 (Real.exp (a0 * (rab + 1)));
    let wbL := @Rules.L false (a0 * (rab + 1));
    let wbM := @Rules.L false wbL;
    let wbN := @Asym.costOf 1048576 wbM;
    let wbO := @Asym.envelope wbK wbN;
    let wbP := @Asym.envelope wbJ wbO;
    let wbQ := stack wbP (stack wbv waF);
    let wbR := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbQ;
    let wbS := step (start wbQ);
    let wbT := @RealTerm.reflex wbP;
    let wbU := @RealTerm.weaken wad wbP (endLT (Pack.zeroP wbR) (minusW (start wbQ)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbR) (plusW wbS) wbA)) (testLE (sM 1048576 (minusW wbS)) (plusW (start wbQ)) ((@Asym.costSpecs wbP 1048576 wbv (@Asym.envelopeLeft
       wbP wbJ wbO wbT)).1))) rfl);
    let wbV := @chainWS wad wbP (rah) wbU (@Asym.wideHead false wbP 3 (rah) (id evt646));
    let wbW := stack waX (stack 1 (@Pack.Slots.nil 676));
    let wbX := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wbW;
    let wbY := step (start wbW);
    let wbZ := @Rules.log_two_false;
    let wca := endLT (Pack.zeroP wbX) (minusW (start wbW)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wbX) (plusW wbY) (@RealTerm.weaken wad 1 wak))) (testLT (sM 69 (minusW wbY)) (sP 100 (plusW (start wbW))) wbZ.1)) rfl;
    let wcb := wbI.1 wbV wca;
    let wcc := stack wba (stack wbb (@Pack.Slots.nil 180));
    let wcd := Pack.Env.mk 180 (Pack.up 180 (Pack.up 180 1)) wcc;
    let wce := step (start wcc);
    let wcf := @Asym.wideTail false wbv 2 (rac) (id evt579);
    let wcg := @chainWS wad wbv wbb wbB (@Asym.wideHead false wbv 2 wbb wcf);
    let wch := @Rules.mul_rules false (rad ^ m) (rac ^ 44);
    let wci := wch.2.2.2.2.2.2.2.2.2.2.1 (wch.1 waP (waD.1 wbC));
    let wcj := @Monomial.Proof.single (rad ^ m);
    let wck := @Monomial.Proof.single (raf);
    let wcl := @Rules.compareEq false (raf * rag) (rad ^ m * rac ^ 44) (@eqComp (raf * rag) (raf * rad ^ m) (rad ^ m * rac ^ 44) (@eqFlip (raf * rad ^ m) (raf * rag) (@eqFlip (raf * rag) (raf * rad ^ m) (@Monomial.Proof.dist (raf) (rag) (rad ^ m) (raf * rag)
       (raf * rad ^ m) (@Monomial.Proof.rfl' (raf * rag)) (@Monomial.Proof.rfl' (raf * rad ^ m)) waQ))) (@Monomial.Proof.dist (rad ^ m) (raf) (rac ^ 44) (raf * rad ^ m) (rad ^ m * rac ^ 44) (@Monomial.Proof.join (rad ^ m * raf) (raf * rad ^ m) (raf * (rad ^ m
       * 1)) (@Monomial.Proof.merge (rad ^ m) (raf) (rad ^ m * 1) (raf * 1) (raf * (rad ^ m * 1)) wcj wck (@Monomial.Proof.takeR (raf) (rad ^ m * 1) 1 (rad ^ m * 1) (@Monomial.Proof.right (rad ^ m * 1)))) (@Monomial.Proof.merge (raf) (rad ^ m) (raf * 1) (rad ^
       m * 1) (raf * (rad ^ m * 1)) wck wcj (@Monomial.Proof.takeL (raf) 1 (rad ^ m * 1) (rad ^ m * 1) (@Monomial.Proof.left (rad ^ m * 1))))) (@Monomial.Proof.rfl' (rad ^ m * rac ^ 44)) waJ));
    let wcm := @Rules.compareEq false (raa) (raf * rag) waS;
    let wcn := wbs.1 wbD (@chainSW wad wbg waU (@chainSW wad waV wbg (endLT (Pack.zeroP wbF) (minusW (start wbE)) 0 (sumW (testLT wbG (plusW (step wbH)) (@chainSW wad (rah * Rules.L false rad) wbd wcb (@RealTerm.eqGe wbd (rah * Rules.L false rad) waL.2.1)))
       (sumW (testLE wbG (plusW wbH) (@RealTerm.weaken wad wba (endLT (Pack.zeroP wcd) (minusW (start wcc)) 0 (sumW (mulW 43 (testLT (Pack.zeroM wcd) (plusW wce) wcg)) (testRev (sM 44 (minusW wce)) (plusW (start wcc)) waD.2.1)) rfl))) (testRev (aM (minusW
       (step wbH)) (minusW wbH)) (plusW (start wbE)) wci))) rfl) (@RealTerm.eqGe wbg waV wcl)) (@RealTerm.eqGe waU wbg wcm));
    let wco := @Rules.L false (a0 * rac ^ 53);
    let wcp := @Rules.L false (raa * Rules.L false (a0 * (rab + 1)));
    let wcq := @Rules.L false (a0 * rae);
    let wcr := @Rules.L false a0;
    let wcs := @Rules.Scale.K false 2 1;
    let wct := @Rules.L false (Real.exp (a0 * (rab + 1)));
    let wcu := @Rules.L false waW;
    let wcv := @Rules.L false wcu;
    let wcw := @Rules.L false (rac ^ 53);
    let wcx := stack (@Rules.L false (raa ^ count7)) (stack wco (stack (raf * rag) (stack wbM (stack waU (stack wcp (stack (@Rules.L false ((raa ^ count7)⁻¹)) (stack wcq (stack (@Rules.L false (Real.exp raa)) (stack (raa) (stack waV (stack (raa * Rules.L false
       (a0 * (rab + 1))) (stack (@Rules.L false (Real.exp raa * (raa ^ count7)⁻¹)) (stack (@Rules.L false ((a0 * (rab + 1)) ^ count7)) (stack wcr (stack (rac ^ 43 * raj) (stack wcs (stack (@Rules.L false ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^
       count7))) (stack (a0 * rae) (stack (a0 * (rab + 1)) (stack (-(rac ^ 43 * raj)) (stack (@Rules.L false ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2)) (stack wct (stack (a0 * (rai * rae)) (stack (@Rules.L false (Real.exp (a0 * (rab + 1))
       * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2))) (stack (Real.exp (a0 * (rab + 1))) (stack (@Rules.L false (Real.exp (-(rac ^ 43 * raj)))) (stack (@Rules.L false (Real.exp (-(rac ^ 43 * raj)) ^ 4)) (stack (rac ^ 43 * (rah * rag))
       (stack wcv (stack (a0 * rab) (stack wcu (stack waW (stack waY (stack waZ (stack wbP (stack wba (stack wcw (stack (rah * Rules.L false rad) (stack wbc (stack wbd (stack wbb (stack a0 (stack (raa * Rules.L false raa) (stack waX (stack wbg (stack wbh
       (stack 1 (@Pack.Slots.nil kQ1))))))))))))))))))))))))))))))))))))))))))))))));
    let wcy := step (start wcx);
    let wcz := step (step wcy);
    let wcA := step (step wcz);
    let wcB := step (step wcA);
    let wcC := step (step wcB);
    let wcD := step (step wcC);
    let wcE := step (step wcD);
    let wcF := step (step wcE);
    let wcG := step (step wcF);
    let wcH := step (step wcG);
    let wcI := step (step wcH);
    let wcJ := step (step wcI);
    let wcK := step (step wcJ);
    let wcL := step (step wcK);
    let wcM := step (step wcL);
    let wcN := step (step wcM);
    let wcO := step (step wcN);
    let wcP := step (step wcO);
    let wcQ := step (step wcP);
    let wcR := step (step wcQ);
    let wcS := step (step wcR);
    let wcT := step (step wcS);
    let wcU := Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up
       kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1
       (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 1)))))))))))))))))))))))))))))))))))))))))))))))) wcx);
    let wcV := step (step wcT);
    let wcW := step (step wcV);
    let wcX := @Rules.log_one_rule false;
    let wcY := minusW (step wcT);
    let wcZ := @Asym.wideTail false wbP 2 (rah) (id evt646);
    let wda := @Asym.wideTail false wbP 1 waW wcZ;
    let wdb := @Asym.wideHead false wbP 0 wcv (@Asym.wideTail false wbP 0 wcu wda);
    let wdc := (@Rules.npowLit false (Real.exp (-(rac ^ 43 * raj))) 4 rfl).2;
    let wdd := @Rules.exp_false (-(rac ^ 43 * raj));
    let wde := plusW (step wcI);
    let wdf := plusW (step wcT);
    let wdg := @Rules.Scale.K2 false;
    let wdh := (@Rules.npowLit false (rac) 53 rfl).2;
    let wdi := @Monomial.Proof.rfl' (a0 * rab);
    let wdj := @Monomial.Proof.single a0;
    let wdk := @Monomial.Proof.dist a0 (rab + 1) (@RealTerm.add (rab) 1) (a0 * (rab + 1)) (@RealTerm.add (a0 * rab) a0) (@Monomial.Proof.rfl' (a0 * (rab + 1))) (@Monomial.Proof.add a0 (rab) 1 (a0 * rab) a0 wdi (@Monomial.Proof.join (a0 * 1) a0 (a0 * 1)
       (@Monomial.Proof.merge a0 1 (a0 * 1) 1 (a0 * 1) wdj (@Monomial.Proof.rfl' 1) (@Monomial.Proof.right (a0 * 1))) wdj)) was;
    let wdl := @Monomial.Proof.rfl' (a0 * (rai * rae));
    let wdm := @Rules.nat_mul 8 (z ^ 53);
    let wdn := @Monomial.Proof.dist a0 (rab) (rai * rae) (a0 * rab) (a0 * (rai * rae)) wdi wdl wdm;
    let wdo := @Monomial.Proof.rfl' (a0 * rae);
    let wdp := @Rules.Scale.left (rai) (rae) false 8 1 (@Rules.Scale.nat 8);
    let wdq := @Rules.Scale.linear (rai * rae) (rae) false 8 0 wdp;
    let wdr := @Monomial.Proof.dist a0 (rai * rae) (@RealTerm.scale 8 (rae)) (a0 * (rai * rae)) (@RealTerm.scale 8 (a0 * rae)) wdl (@Monomial.Proof.scale a0 8 (rae) (a0 * rae) wdo) wdq;
    let wds := @Rules.nat_pow z 53;
    let wdt := @Monomial.Proof.dist a0 (rae) (rac ^ 53) (a0 * rae) (a0 * rac ^ 53) wdo (@Monomial.Proof.rfl' (a0 * rac ^ 53)) wds;
    let wdu := @Rules.compareEq false (a0 * rae) (a0 * rac ^ 53) wdt;
    let wdv := @Asym.envelopeRight wbP wbJ wbO wbT;
    let wdw := (@Asym.costSpecs wbP 1048576 (Real.exp (a0 * (rab + 1))) (@Asym.envelopeLeft wbP wbK wbN wdv)).1;
    let wdx := minusW (step wcV);
    let wdy := @liftLe false 1 a0 ha wak;
    let wdz := sP 1048576 (plusW wcW);
    let wdA := @RealTerm.weaken wad (Real.exp (a0 * (rab + 1))) wau.1;
    let wdB := ((@Rules.log_rules false (Real.exp (a0 * (rab + 1)))).2).1 wdA;
    let wdC := ((@Rules.log_rules false wbb).2).1 (@RealTerm.weaken wad wbb wcg);
    let wdD := ((@Rules.log_rules false waW).2).1 (@RealTerm.weaken wad waW (@chainWS wad wbP waW wbU (@Asym.wideHead false wbP 2 waW wcZ)));
    let wdE := ((@Rules.log_rules false wcu).2).1 (@RealTerm.weaken wad wcu (@chainWS wad wbP wcu wbU (@Asym.wideHead false wbP 1 wcu wda)));
    let wdF := wbI.2.2.2.2.2.2.2.2.2.2.1 wcb;
    let wdG := @RealTerm.weaken wad waX wca;
    let wdH := @Rules.mul_rules false a0 (rac ^ 53);
    let wdI := wdH.2.2.2.2;
    let wdJ := wdI.2.2.2.2.2.2.1 (wdH.1 wal (wdh.1 wbC));
    let wdK := @RealTerm.weaken wad a0 wal;
    let wdL := (@Rules.nat_rules (z ^ 53)).1;
    let wdM := ((@Rules.log_rules false (a0 * rae)).2).1 ((((((@Rules.mul_rules false a0 (rae)).2).2).2).2).1 wdK wdL);
    let wdN := stack (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7))) (stack (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2)) wam);
    let wdO := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wdN;
    let wdP := step (start wdN);
    let wdQ := wah.2.2.2.2.2;
    let wdR := stack (rab) (stack (rab + 1) (stack 1 wam));
    let wdS := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdR;
    let wdT := Pack.zeroP wdS;
    let wdU := step (start wdR);
    let wdV := Pack.zeroM wdS;
    let wdW := plusW (start wdR);
    let wdX := plusW (step wdU);
    let wdY := testRev (aM (minusW (start wdR)) (minusW (step wdU))) (plusW wdU) was;
    let wdZ := waj.1 wal (endLT wdT (minusW wdU) 0 (sumW (testLE wdV wdW war) (sumW (testLT wdV wdX wak) wdY)) rfl);
    let wea := stack waX (stack 1 (@Pack.Slots.nil 1352));
    let web := step (start wea);
    let wec := @Rules.compareLt false false false 0 1 1 waX wak (endLT (plusW web) (sM 2 (minusW (start wea))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW web)) (sP 100 (plusW (start wea))) wbZ.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352
       (Pack.up 1352 1)) wea)) (plusW web) wak))) rfl);
    let wed := @RealTerm.scale kQ2 1;
    let wee := @Rules.L false wbc;
    let wef := @Asym.wideTail false wbv 1 wbb wcf;
    let weg := @chainWS wad wbv wbc wbB (@Asym.wideHead false wbv 1 wbc wef);
    let weh := stack wee (stack waX (stack wbh (stack 1 (@Pack.Slots.nil kQ3))));
    let wei := step (start weh);
    let wej := Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 1)))) weh;
    let wek := step (step wei);
    let wel := start (stack waX (stack 1 (@Pack.Slots.nil 680)));
    let wem := start (stack wee (stack wbv (stack 1 (@Pack.Slots.nil 217055432))));
    let wen := step (step wem);
    let weo := start (stack wbt (stack wbv (stack 1 (@Pack.Slots.nil 1287651728))));
    let wep := step (step weo);
    let weq := start (stack wcs (stack wbt (stack 1 (@Pack.Slots.nil 2428))));
    let wer := step (step weq);
    let wes := start (stack wcs (stack waX (stack 1 (@Pack.Slots.nil 1076))));
    let wet := step (step wes);
    let weu := endLT (sP 207 (plusW wer)) (sM 100 (minusW (step weq))) 0 (sumW (mulW 2 (testLT (sM 69 (minusW wer)) (sP 100 (plusW weq)) (endLT (sP 69 (plusW wet)) (sM 100 (minusW wes)) 0 (sumW (testLT (sM 69 (minusW wet)) (sP 100 (plusW (step wes))) wbZ.1)
       (mulW 99 (testRev (minusW (step wes)) (plusW wes) wdg))) rfl))) (mulW 99 (testRev (sM 3 (minusW weq)) (plusW (step weq)) (@Rules.Scale.Kpower false 8 3 2 rfl)))) rfl;
    let wev := endLT (sP 54263808 (plusW wen)) (sM 25 (minusW wem)) 0 (sumW (testLT (sM 54263808 (minusW wen)) (sP 25 (plusW (step wem))) (endLT (sP 54263808 (plusW wep)) (sM 25 (minusW (step weo))) 3 (sumW (mulW 1048575 (testLT (sM 207 (minusW wep)) (sP 100
       (plusW weo)) weu)) (mulW 99 (testLE (sM 1048576 (minusW weo)) (plusW (step weo)) ((@Asym.costSpecs wbv 1048576 wbt (@Asym.envelopeRight wbv waE wbu wbz)).1)))) rfl)) (mulW 24 (testLT (minusW (step wem)) (plusW wem) (@Asym.wideHead false wbv 0 wee
       (@Asym.wideTail false wbv 0 wbc wef))))) rfl;
    let wew := @RealTerm.notLe wbc wed (@revLe (@RealTerm.le wbc wed) wee (@RealTerm.add wbh (@RealTerm.scale 64 waX)) (@Rules.compareLe false false false 0 64 wbc 1 weg) (endLT (aP (plusW (step wei)) (sP 64 (plusW wei))) (minusW (start weh)) 249 (sumW (sumW
       (mulW 249 (testLE (minusW (step wei)) (Pack.zeroP wej) (@RealTerm.eqLe wbh wad wcX))) (mulW 1599 (testLT (sM 10 (minusW wei)) (sP 7 (plusW wek)) (endLT (sP 10 (plusW wel)) (sM 7 (minusW (step wel))) 9 (testLT (sM 100 (minusW wel)) (sP 70 (plusW (step
       wel))) wbZ.2) rfl)))) (sumW (mulW 9 (testLT (sM 54263808 (minusW wek)) (sP 25 (plusW (start weh))) wev)) (mulW 542626879 (testLT (Pack.zeroM wej) (plusW wek) wak)))) rfl));
    let wex := @Rules.mul_rules false (raa) wbL;
    let wey := stack waX (stack wbL (stack wbh (@Pack.Slots.nil 264)));
    let wez := Pack.Env.mk 264 (Pack.up 264 (Pack.up 264 (Pack.up 264 1))) wey;
    let weA := step (start wey);
    let weB := Pack.zeroM wez;
    let weC := @RealTerm.eqGe wbh wad wcX;
    let weD := @Pack.Slots.nil kQ4;
    let weE := stack (a0 * (rab + 1)) (stack 1 weD);
    let weF := step (start weE);
    let weG := start (stack (a0 * (rab + 1)) (stack a0 (stack (a0 * rab) (stack 1 (@Pack.Slots.nil 25904350386243531658232208)))));
    let weH := step (step weG);
    let weI := minusW (step weH);
    let weJ := start (stack (a0 * (rai * rae)) (stack 1 (stack (a0 * rab) weD)));
    let weK := step (step weJ);
    let weL := start (stack (a0 * rae) (stack (a0 * (rai * rae)) (stack 1 (@Pack.Slots.nil 25904350386243531658232708))));
    let weM := step (step weL);
    let weN := start (stack (a0 * rac ^ 53) (stack (a0 * rae) (stack 1 (@Pack.Slots.nil 3238043798280441457279176))));
    let weO := step (step weN);
    let weP := start (stack (a0 * rac ^ 53) (stack wco (stack 1 (@Pack.Slots.nil 3238043798280441568690276))));
    let weQ := step (step weP);
    let weR := stack wcw (stack wco (stack wcr (stack 1 (@Pack.Slots.nil kQ5))));
    let weS := step (start weR);
    let weT := step (step weS);
    let weU := @chainWW wad wbh wcr weC wdy;
    let weV := start (stack wcw (stack wbb (stack 1 (@Pack.Slots.nil 49408627293097563416))));
    let weW := step (step weV);
    let weX := start (stack wbc (stack wbb (stack 1 (@Pack.Slots.nil 932238250924572772))));
    let weY := step (step weX);
    let weZ := start (stack wee (stack wbc (stack 1 (@Pack.Slots.nil 14224938238052))));
    let wfa := step (step weZ);
    let wfb := wex.1 wbD (endLT (Pack.zeroP wez) (minusW weA) 0 (sumW (testLE weB (plusW (step weA)) weC) (sumW (mulW 63 (testLE weB (plusW (start wey)) wdG)) (testLT (aM (minusW (step weA)) (sM 64 (minusW (start wey)))) (plusW weA) (@Rules.compareLt false
       false false 64 0 1 (a0 * (rab + 1)) wak (endLT (sP kQ2 (plusW weF)) (minusW (start weE)) 24 (sumW (testLT (sM kQ6 (minusW weF)) (sP 25 (plusW (start weE))) (endLT (sP kQ6 (plusW (step weH))) (sM 25 (minusW weG)) 0 (sumW (testLT (sM kQ7 weI) (sP 25
       (plusW weH)) (endLT (sP kQ7 (plusW (step weJ))) (sM 25 (minusW weK)) 0 (sumW (testLT (sM kQ7 (minusW (step weJ))) (sP 25 (plusW weJ)) (endLT (sP kQ7 (plusW weM)) (sM 25 (minusW (step weL))) 0 (sumW (mulW 7 (testLT (sM kQ8 (minusW weM)) (sP 25 (plusW
       weL)) (endLT (sP kQ8 (plusW weO)) (sM 25 (minusW (step weN))) 0 (sumW (testLT (sM kQ8 (minusW weO)) (sP 25 (plusW weN)) (endLT (sP kQ8 (plusW weQ)) (sM 25 (minusW weP)) 0 (sumW (mulW 65535 (testLT (sM kQ9 (minusW weQ)) (sP 25 (plusW (step weP))) (endLT
       (sP kQ9 (plusW weT)) (sM 25 (minusW weS)) 0 (sumW (mulW 24 (testLE (Pack.zeroM (Pack.Env.mk kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 1)))) weR)) (plusW (step weS)) weU)) (sumW (testLT (sM kQ9 (minusW weT)) (sP 25 (plusW (start weR)))
       (endLT (sP kQ9 (plusW weW)) (sM 25 (minusW weV)) 0 (sumW (mulW 52 (testLT (sM kQ10 (minusW weW)) (sP 25 (plusW (step weV))) (endLT (sP kQ10 (plusW weY)) (sM 25 (minusW (step weX))) 0 (sumW (mulW 65535 (testLT (sM kQ11 (minusW weY)) (sP 25 (plusW weX))
       (endLT (sP kQ11 (plusW wfa)) (sM 25 (minusW (step weZ))) 0 (sumW (mulW 65535 (testLT (sM 54263808 (minusW wfa)) (sP 25 (plusW weZ)) wev)) (mulW 24 (testLT (sM 65536 (minusW weZ)) (aP (plusW (step weZ)) (sP 1048576 (plusW wfa))) (((@Rules.log_rules false
       wbc).2).1 (@RealTerm.weaken wad wbc weg))))) rfl))) (mulW 24 (testLT (sM 65536 (minusW weX)) (aP (plusW (step weX)) (sP 1048576 (plusW weY))) wdC))) rfl))) (mulW 24 (testRev (sM 53 (minusW (step weV))) (plusW weV) wdh.2.1))) rfl)) (mulW 24 (testRev (aM
       (minusW (step weS)) (minusW (start weR))) (plusW weS) wdJ)))) rfl))) (mulW 24 (testLT (sM 65536 (minusW (step weP))) (aP (plusW weP) (sP 1048576 (plusW weQ))) (((@Rules.log_rules false (a0 * rac ^ 53)).2).1 (wdI.1 wdK (@chainWW wad (rae) (rac ^ 53) wdL
       (@RealTerm.eqLe (rae) (rac ^ 53) wds))))))) rfl)) (mulW 24 (testRev (minusW weN) (plusW (step weN)) wdt))) rfl))) (mulW 24 (testRev (sM 8 (minusW weL)) (plusW (step weL)) wdr))) rfl)) (mulW 24 (testRev (minusW weJ) (plusW weK) wdn))) rfl)) (sumW (mulW
       24 (testLE weI (plusW (step weG)) ha)) (mulW 24 (testRev (aM (minusW weH) (minusW (step weG))) (plusW weG) wdk)))) rfl)) (mulW 6475626427959040175767576 (testLT (Pack.zeroM (Pack.Env.mk kQ4 (Pack.up kQ4 (Pack.up kQ4 1)) weE)) (plusW weF) wak))) rfl)))))
       rfl);
    let wfc := wex.2.2.2.2.2.2.2.2.2.2.1 wfb;
    let wfd := stack wbL (stack 1 (@Pack.Slots.nil kQ12));
    let wfe := step (start wfd);
    let wff := @Rules.L false (rab + 1);
    let wfg := stack 1 (@Pack.Slots.nil kQ13);
    let wfh := stack wff (stack wcr (stack wbL wfg));
    let wfi := step (start wfh);
    let wfj := step (step wfi);
    let wfk := stack (@Rules.L false (rab)) (stack 1 (@Pack.Slots.nil 25629227375830138481541121628));
    let wfl := start (stack wff wfk);
    let wfm := step (step wfl);
    let wfn := @Rules.L false (rai * rae);
    let wfo := start (stack wfn wfk);
    let wfp := step (step wfo);
    let wfq := @Rules.L false (rae);
    let wfr := start (stack wbt (stack wfn (stack wfq wfg)));
    let wfs := step (step wfr);
    let wft := minusW (step wfs);
    let wfu := start (stack wcw (stack wbb (stack 1 (@Pack.Slots.nil 256292273758301384815411416))));
    let wfv := step (step wfu);
    let wfw := start (stack wbc (stack wbb (stack 1 (@Pack.Slots.nil 4835703278458516699086852))));
    let wfx := step (step wfw);
    let wfy := @chainSW wad (rac ^ 53) (rae) (wdh.1 wbC) (@RealTerm.eqGe (rae) (rac ^ 53) wds);
    let wfz := stack (rae) (stack (rai * rae) (@Pack.Slots.nil 36));
    let wfA := Pack.Env.mk 36 (Pack.up 36 (Pack.up 36 1)) wfz;
    let wfB := step (start wfz);
    let wfC := start (stack 1 waa);
    let wfD := Pack.zeroM (Pack.Env.mk 4 (Pack.up 4 1) (stack 1 waa));
    let wfE := @RealTerm.scale 8 (raa * Rules.L false (a0 * (rab + 1)));
    let wfF := @RealTerm.scale 3 waX;
    let wfG := stack wco (stack wbM (stack waU (stack wcp (stack wcq (stack wcr (stack (a0 * rae) (stack (a0 * (rab + 1)) (stack wct (stack (a0 * (rai * rae)) (stack (Real.exp (a0 * (rab + 1))) (stack wcv (stack (a0 * rab) (stack wcu (stack waY (stack waW
       (stack waZ (stack wbP (stack wcw (stack wbc (stack wbb (stack wbe (stack wbf (stack a0 (stack waX (stack wbh (stack 1 (@Pack.Slots.nil kQ14)))))))))))))))))))))))))));
    let wfH := step (start wfG);
    let wfI := step (step wfH);
    let wfJ := step (step wfI);
    let wfK := step (step wfJ);
    let wfL := step (step wfK);
    let wfM := step (step wfL);
    let wfN := step (step wfM);
    let wfO := step (step wfN);
    let wfP := step (step wfO);
    let wfQ := step (step wfP);
    let wfR := step (step wfQ);
    let wfS := step (step wfR);
    let wfT := plusW (step wfS);
    let wfU := Pack.zeroM (Pack.Env.mk kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14
       (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 1))))))))))))))))))))))))))) wfG);
    let wfV := step (step wfS);
    let wfW := plusW (step wfV);
    let wfX := minusW (step wfV);
    let wfY := sP 1048576 wfW;
    let wfZ := wbs.2.2.2.2.2.2.2.2.2.2.1 wcn;
    let wga := stack waV (stack wba (stack (rah * Rules.L false rad) (stack wbc (stack wbd (stack wbb (stack waU (stack wbg (stack 1 (@Pack.Slots.nil kQ15)))))))));
    let wgb := step (start wga);
    let wgc := step (step wgb);
    let wgd := step (step wgc);
    let wge := step (step wgd);
    let wgf := plusW (step wge);
    let wgg := @Rules.compareLe false false false 0 0 (rah * Rules.L false rad) waU wcb (endLE (plusW (step wgb)) (minusW (step wgd)) 0 (sumW (sumW (sumW (mulW 53192736063043683640934399 (testLT (Pack.zeroM (Pack.Env.mk kQ15 (Pack.up kQ15 (Pack.up kQ15
       (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 1))))))))) wga)) wgf wak)) (testRev (minusW wge) (plusW (step wgd)) wcm)) (sumW (testRev (minusW (step wgb)) (plusW (step wgc)) waL.2.1) (testRev (sM 44
       (minusW wgd)) (plusW wgb) waD.2.1))) (sumW (sumW (testRev (minusW (start wga)) (plusW wge) wcl) (mulW 43 (testLT (sM 65536 (minusW wgc)) (aP (plusW wgd) (sP 1048576 wgf)) wdC))) (sumW (testRev (aM (minusW (step wgc)) (minusW wgb)) (plusW (start wga))
       wci) (mulW 2883583 (testLT (sM kQ2 (minusW (step wge))) (plusW wgc) wew))))) rfl);
    let wgh := @RealTerm.scale 8 (raf * rag);
    let wgi := stack wco (stack waU (stack wcq (stack wcr (stack (a0 * rae) (stack (a0 * (rab + 1)) (stack wct (stack (a0 * (rai * rae)) (stack (Real.exp (a0 * (rab + 1))) (stack wcv (stack (a0 * rab) (stack wcu (stack waY (stack waW (stack waZ (stack wbP
       (stack wcw (stack wbc (stack wbb (stack wbe (stack wbf (stack a0 (stack waX (stack wbh (stack wbg (stack 1 (@Pack.Slots.nil kQ16))))))))))))))))))))))))));
    let wgj := step (start wgi);
    let wgk := step (step wgj);
    let wgl := step (step wgk);
    let wgm := step (step wgl);
    let wgn := step (step wgm);
    let wgo := step (step wgn);
    let wgp := step (step wgo);
    let wgq := step (step wgp);
    let wgr := step (step wgq);
    let wgs := step (step wgr);
    let wgt := step (step wgs);
    let wgu := step (step wgt);
    let wgv := plusW (step wgt);
    let wgw := Pack.zeroM (Pack.Env.mk kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16
       (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 (Pack.up kQ16 1)))))))))))))))))))))))))) wgi);
    let wgx := step (step wgu);
    let wgy := sP 1048576 (plusW wgx);
    let wgz := Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up
       kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))))))) wbi);
    let wgA := step (step wbq);
    let wgB := plusW (step wgA);
    let wgC := (@Rules.npowLit false (rac) 43 rfl).2;
    let wgD := @Rules.mul_rules false (rah) (rad ^ m);
    let wgE := @Rules.mul_rules false (rac ^ 43) (rah * rag);
    And.intro (Classical.byContradiction (fun hB336 => endW (sumW (testLE (minusW (start wab)) (Pack.zeroP wac) (@RealTerm.notLt wad (raa ^ count7) (@revLt (@RealTerm.lt wad (raa ^ count7)) wad ((raa ^ count7)⁻¹) wae.2.1 (@RealTerm.notLt wad ((raa ^ count7)⁻¹)
       (@revLt (@RealTerm.lt wad ((raa ^ count7)⁻¹)) wad (Real.exp raa * (raa ^ count7)⁻¹) (waf.1 wag.1) (@RealTerm.notLt wad (Real.exp raa * (raa ^ count7)⁻¹) (@revLt (@RealTerm.lt wad (Real.exp raa * (raa ^ count7)⁻¹)) wad ((a0 * (rab + 1)) ^ count7 *
       (Real.exp raa / raa ^ count7)) (wah.1 (wai.2.1 (waj.1 wal (endLT (Pack.zeroP wao) (minusW (start wan)) 0 (sumW (testLE wap (plusW waq) war) (sumW (testLT wap (plusW (step waq)) wak) (testRev (aM (minusW waq) (minusW (step waq))) (plusW (start wan))
       was))) rfl)))) (@RealTerm.notLt wad ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)) (@revLt (@RealTerm.lt wad ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7))) wad (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 *
       (Real.exp raa / raa ^ count7))) (wat.1 wau.1) (endLE (plusW waw) (Pack.zeroM wax) 1 (sumW (testLE (minusW (start wav)) (Pack.zeroP wax) (@Asym.realNLt 0 (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2))
       hB336)) (testRev (sM 2 (minusW waw)) (plusW (start wav)) waA)) rfl)))))))))) (testLT (Pack.zeroM wac) (plusW (start wab)) (waB.1 (@chainSW wad (raf * rag) (raa) (waC.1 (@chainSW wad (rac ^ 44) (raf) (waD.1 (@chainWS wad waE (rac) (@RealTerm.weaken wad
       waE (endLT (Pack.zeroP waH) (minusW (start waG)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waH) (plusW waI) wak)) (testLE (sM 1048576 (minusW waI)) (plusW (start waG)) ((@Asym.costSpecs waE 1048576 1 (@RealTerm.reflex waE)).1))) rfl)) (@Asym.wideHead
       false waE 3 (rac) (id evt290)))) waK) waR) waT)))) rfl)) (Classical.byContradiction (fun hB4228 =>
    let wgF := @Asym.realNLe (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2)) (Real.exp (-(rac ^ 43 * raj)) ^ 4) hB4228;
    let wgG := @chainWS wad (Real.exp (-(rac ^ 43 * raj)) ^ 4) (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2)) ((@Rules.powEvenRules (Real.exp (-(rac ^ 43 * raj))) 4 (@Rules.powEven 2)).1) wgF;
    let wgH := @RealTerm.notLe ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)) wad (@revLe (@RealTerm.le ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)) wad) (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa
       ^ count7))) wad (wat.2.2.2.2.2.1 wdA) (endLT (Pack.zeroP wdO) (minusW (start wdN)) 1 (sumW (testLT (Pack.zeroM wdO) (plusW wdP) wgG) (testEq (minusW wdP) (sP 2 (plusW (start wdN))) waA)) rfl));
    endW (sumW (sumW (sumW (sumW (mulW 49 (testLE (minusW (step wbo)) (aP (plusW wbq) (sP 5 wbr)) (@Rules.compareLe false false false 0 5 (raa * Rules.L false raa) (rac ^ 43 * (rah * rag)) wcn (endLE (plusW wcT) (sM 32 (minusW (step wcL))) 24 (sumW (sumW (sumW
       (sumW (sumW (mulW 42583858172863242264926375578128250841308562137311365059261234859 (testLT wcU (plusW wcW) wak)) (sumW (mulW 664613997892457936451903534435100262399 (testRev wcU (plusW (step wcV)) wcX)) (mulW 42907729921 (testLT (sM 100 wcY) (sP 70
       (plusW wcW)) wbZ.2)))) (sumW (mulW kQ17 (testLE (minusW wcW) (plusW (step wcS)) ha)) (sumW (mulW kQ18 (testLT (minusW wcP) (plusW wcM) wdb)) (mulW 199 (testRev (sM 4 (minusW (step wcK))) (plusW wcL) wdc.2.1))))) (sumW (sumW (mulW 799 (testRev (minusW
       (step wcH)) (plusW (step wcK)) wdd.2)) (sumW (mulW kQ17 (testRev (minusW wcH) wde wau.2)) (mulW 799 (testRev (nM (plusW wcF)) (plusW (step wcH)) (@Rules.neg_rule (rac ^ 43 * raj)))))) (sumW (mulW 199 (testEq (minusW (step wcF)) wdf wdg)) (sumW (mulW 199
       (testEq (minusW wcE) (plusW wcD) wai.2.2.1)) (mulW 199 (testEq (minusW wcC) (plusW (step wcy)) waS)))))) (sumW (sumW (sumW (mulW 65535999 (testRev (minusW wcV) (plusW (step wcz)) wcm)) (sumW (mulW 199 (testEq (minusW (step wcB)) (plusW wcC) wag.2))
       (mulW 199 (testEq (minusW (step wcA)) (minusW (start wcx)) wae.1)))) (sumW (mulW 199 (testRev (minusW wcT) (plusW (start wcx)) waB.2.1)) (sumW (mulW 65535999 (testRev (minusW (step wcQ)) (plusW (step wcR)) waL.2.1)) (mulW kQ19 (testRev (sM 53 (minusW
       wcS)) (plusW wcQ) wdh.2.1))))) (sumW (sumW (mulW 65535999 (testRev (sM 44 (minusW wcS)) (plusW (step wcP)) waD.2.1)) (sumW (mulW kQ17 (testRev (aM (minusW (step wcM)) (minusW (step wcS))) (plusW wcH) wdk)) (mulW 799 (testEq (minusW wcF) (plusW (step
       wcL)) (@Monomial.Proof.dist (rac ^ 43) (raj) (rah * rag) (rac ^ 43 * raj) (rac ^ 43 * (rah * rag)) (@Monomial.Proof.rfl' (rac ^ 43 * raj)) (@Monomial.Proof.rfl' (rac ^ 43 * (rah * rag))) (@Rules.nat_mul m (2 ^ m))))))) (sumW (mulW kQ17 (testRev (minusW
       wcJ) (plusW (step wcM)) wdn)) (sumW (mulW 65535999 (testRev (minusW (step wcC)) (plusW wcV) wcl)) (mulW kQ17 (testRev (sM 8 (minusW (step wcG))) (plusW wcJ) wdr))))))) (sumW (sumW (sumW (sumW (mulW kQ19 (testRev (minusW wcy) (plusW wcB) wdu)) (sumW
       (mulW kQ18 (testLE (sM 1048576 (minusW wcK)) (plusW wcP) wdw)) (mulW kQ19 (testLE wdx (plusW (step wcE)) wdy)))) (sumW (mulW 19342813113834066795298815999 (testLT (sM 65536 (minusW (step wcI))) (aP (plusW wcK) wdz) wdB)) (sumW (mulW 199 (testLT (minusW
       wcL) (plusW (step wcJ)) (@liftLt false (Real.exp (-(rac ^ 43 * raj)) ^ 4) (Real.exp (a0 * (rab + 1)) * ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2)) wgF (wdc.1 wdd.1)))) (mulW 199 (testEq (minusW (step wcJ)) (aP wde (plusW wcI))
       ((((((((((((@Rules.mul_rules false (Real.exp (a0 * (rab + 1))) ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2)).2).2).2).2).2).2).2).2).2).2).1 wgG)))))) (sumW (sumW (mulW 35224541888300270631950887097426457395199 (testLT (sM 65536
       (minusW wcR)) (aP (plusW wcS) wdz) wdC)) (sumW (mulW kQ20 (testLT (sM 65536 (minusW wcN)) (aP (plusW (step wcN)) wdz) wdD)) (mulW 281474976710655999 (testLT (sM 65536 (minusW wcM)) (aP (plusW wcN) wdz) wdE)))) (sumW (mulW kQ20 (testRev (aM (minusW (step
       wcN)) (minusW wcO)) (plusW (step wcO)) wdF)) (sumW (mulW 65535999 (testLT (sM 65536 (minusW (step wcO))) (aP (plusW (step wcQ)) wdz) (((@Rules.log_rules false (rah * Rules.L false rad)).2).1 (wbI.2.2.2.2.1 ((@Rules.nat_rules m).1) wdG)))) (mulW kQ19
       (testRev (aM (minusW (step wcE)) (minusW wcQ)) (plusW wcy) wdJ)))))) (sumW (sumW (sumW (mulW 10141204801825835211973625643006399 (testLT (sM 65536 (minusW wcB)) (aP (plusW (step wcG)) wdz) wdM)) (sumW (mulW 65535999 (testRev (aM (minusW (step wcR))
       (minusW (step wcP))) (plusW (step wcC)) wci)) (mulW 199 (testEq (minusW wcI) (aP (plusW wcG) (plusW (step wcF))) ((@Rules.Scale.lift false ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7) * 2) ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^
       count7)) false 2 1 waz rfl).1 wgH))))) (sumW (mulW 199 (testEq (minusW wcG) (aP (plusW wcE) (plusW (step wcD))) (wdQ.2.2.2.2.2.1 wgH))) (sumW (mulW 199 (testEq (minusW (step wcD)) (aP (plusW (step wcB)) (plusW (step wcA))) (waf.2.2.2.2.2.2.2.2.2.2.1
       (@RealTerm.notLe (Real.exp raa * (raa ^ count7)⁻¹) wad (@revLe (@RealTerm.le (Real.exp raa * (raa ^ count7)⁻¹) wad) ((a0 * (rab + 1)) ^ count7 * (Real.exp raa / raa ^ count7)) wad (wdQ.1 (wai.1 (@RealTerm.weaken wad (a0 * (rab + 1)) wdZ))) wgH)))))
       (mulW kQ20 (testLT wdx (aP (plusW wcO) (sP 1 wdf)) wec))))) (sumW (sumW (mulW 2308475577191646536135533336816940311851827199 (testLT (sM kQ2 (minusW wcW)) (plusW wcR) wew)) (sumW (mulW 65535999 (testRev (aM (minusW (step wcz)) (minusW wcz)) (plusW wcA)
       wfc)) (mulW 999 (testLT (sM 65536 (minusW wcA)) (aP (plusW wcD) wdz) (((@Rules.log_rules false (raa * Rules.L false (a0 * (rab + 1)))).2).1 (@RealTerm.weaken wad (raa * Rules.L false (a0 * (rab + 1))) wfb)))))) (sumW (mulW 65535999 (testLT (aM wdx (sM
       64 wcY)) (plusW wcz) (@Rules.compareLt false false false 64 0 1 wbL wak (endLT (sP kQ2 (plusW wfe)) (minusW (start wfd)) 99 (sumW (testLT (sM kQ21 (minusW wfe)) (sP 100 (plusW (start wfd))) (endLT (sP kQ21 (plusW wfj)) (sM 100 (minusW (step wfi))) 0
       (sumW (mulW 99 (testLE (Pack.zeroM (Pack.Env.mk kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 1)))) wfh)) (plusW wfi) weU)) (sumW (testLT (sM kQ21 (minusW wfj)) (sP 100 (plusW (start wfh))) (endLT (sP kQ21 (plusW wfm)) (sM 100 (minusW
       wfl)) 0 (sumW (testLT (sM kQ21 (minusW wfm)) (sP 100 (plusW (step wfl))) (endLT (sP kQ21 (plusW wfp)) (sM 100 (minusW (step wfo))) 0 (sumW (testLT (sM kQ21 (minusW wfp)) (sP 100 (plusW wfo)) (endLT (sP kQ21 (plusW (step wfs))) (sM 100 (minusW (step
       wfr))) 0 (sumW (mulW 99 (testLT (sM kQ22 wft) (plusW wfs) (@chainSW (@RealTerm.scale kQ22 1) wcw wfq (endLT (sP kQ22 (plusW wfv)) (minusW wfu) 0 (sumW (mulW 52 (testLT (sM kQ23 (minusW wfv)) (plusW (step wfu)) (endLT (sP kQ23 (plusW wfx)) (minusW (step
       wfw)) 0 (sumW (mulW 65535 (testLT (sM kQ2 (minusW wfx)) (plusW wfw) wew)) (testLT (sM 65536 (minusW wfw)) (aP (plusW (step wfw)) (sP 1048576 (plusW wfx))) wdC)) rfl))) (testRev (sM 53 (minusW (step wfu))) (plusW wfu) wdh.2.1)) rfl) (@RealTerm.eqGe wfq
       wcw (@Rules.compareEq false (rae) (rac ^ 53) wds))))) (sumW (testLT (sM 207 wft) (sP 100 (plusW wfr)) weu) (mulW 99 (testRev (aM (minusW wfs) (minusW wfr)) (plusW (step wfr)) ((@Rules.Scale.lift false (rai * rae) (rae) false 8 1 wdp rfl).1 wfy)))))
       rfl)) (mulW 99 (testRev (minusW wfo) (plusW (step wfo)) (@Rules.compareEq false (rab) (rai * rae) wdm)))) rfl)) (mulW 99 (testLE (minusW (step wfl)) (plusW wfl) (@Rules.compareLe false false false 0 0 (rab) (rab + 1) (@chainSW wad (rai * rae) (rab)
       (endLT (Pack.zeroP wfA) (minusW wfB) 0 (sumW (mulW 7 (testLT (Pack.zeroM wfA) (plusW (start wfz)) wfy)) (testRev (sM 8 (minusW (start wfz))) (plusW wfB) wdq)) rfl) (@RealTerm.eqGe (rab) (rai * rae) wdm)) (endLE wdW (minusW wdU) 0 (sumW wdY (testLE (nM
       wdX) wdT (endLE (minusW wfC) wfD 0 (testLT wfD (plusW wfC) wak) rfl))) rfl))))) rfl)) (mulW 99 (testRev (aM (minusW wfi) (minusW (start wfh))) (plusW (step wfi)) (waj.2.2.2.2.2.2.2.2.2.2.1 wdZ))))) rfl)) (mulW 6407304999283127249430118606 (testLT
       (Pack.zeroM (Pack.Env.mk kQ12 (Pack.up kQ12 (Pack.up kQ12 1)) wfd)) (plusW wfe) wak))) rfl)))) (sumW (mulW 149 (testLT (sM 8 (minusW wcD)) (plusW wcT) (@RealTerm.notLe (raa * Rules.L false raa) wfE (@revLe (@RealTerm.le (raa * Rules.L false raa) wfE)
       wbf (@RealTerm.add wcp wfF) (@Rules.compareLe false false false 0 3 (raa * Rules.L false raa) (raa * Rules.L false (a0 * (rab + 1))) wcn) (endLT (aP (plusW wfI) (sP 3 wfT)) (minusW (step wfR)) 26214399 (sumW (sumW (sumW (sumW (mulW 24 (testLE (sM
       1048576 (minusW wfH)) (plusW wfP) ((@Asym.costSpecs wbP 1048576 wbM (@Asym.envelopeRight wbP wbK wbN wdv)).1))) (sumW (mulW 259911243730854692440249093024580563601988024734405760122879 (testLT wfU wfW wak)) (mulW 4056481920730333184069524809318399
       (testRev wfU (plusW wfV) wcX)))) (sumW (mulW 1048575 (testLT (sM 100 (minusW (step wfS))) (sP 70 wfW) wbZ.2)) (sumW (mulW kQ24 (testLE wfX (plusW wfS) ha)) (mulW kQ25 (testLT (minusW wfP) (plusW wfM) wdb))))) (sumW (sumW (mulW kQ24 (testRev (minusW wfK)
       (plusW (step wfK)) wau.2)) (sumW (mulW kQ26 (testRev (sM 53 (minusW (step wfQ))) (plusW (step wfP)) wdh.2.1)) (mulW kQ24 (testRev (aM (minusW (step wfM)) (minusW wfS)) (plusW wfK) wdk)))) (sumW (sumW (mulW kQ24 (testRev (minusW wfL) (plusW (step wfM))
       wdn)) (mulW kQ24 (testRev (sM 8 (minusW (step wfJ))) (plusW wfL) wdr))) (sumW (mulW kQ26 (testRev (minusW (start wfG)) (plusW (step wfI)) wdu)) (mulW 112589990684262374 (testLE (sM 1048576 (minusW (step wfL))) (plusW wfP) wdw)))))) (sumW (sumW (sumW
       (mulW kQ26 (testLE (minusW wfV) (plusW wfJ) wdy)) (sumW (mulW 118059162071741104127999 (testLT (sM 65536 (minusW (step wfK))) (aP (plusW (step wfL)) wfY) wdB)) (mulW 214993541798707658755684813504511999 (testLT (sM 65536 (minusW wfQ)) (aP (plusW (step
       wfQ)) wfY) wdC)))) (sumW (mulW 26214399 (testLT (sM 65536 (minusW wfN)) (aP (plusW wfO) wfY) wdD)) (sumW (mulW 1717986918399 (testLT (sM 65536 (minusW wfM)) (aP (plusW wfN) wfY) wdE)) (mulW 26214399 (testRev (aM (minusW wfO) (minusW (step wfN))) (plusW
       (step wfO)) wdF))))) (sumW (sumW (mulW kQ26 (testRev (aM (minusW wfJ) (minusW (step wfP))) (plusW (start wfG)) wdJ)) (sumW (mulW 61897001964269000001060863999 (testLT (sM 65536 (minusW (step wfI))) (aP (plusW (step wfJ)) wfY) wdM)) (mulW 26214399
       (testRev (aM (minusW (step wfH)) (minusW wfR)) (plusW (step wfR)) wfZ)))) (sumW (sumW (mulW 26214399 (testLT (minusW wfV) (aP (plusW (step wfN)) (sP 1 wfT)) wec)) (mulW 14089816755320105124212559937831698431999 (testLT (sM kQ2 wfX) (plusW wfQ) wew)))
       (sumW (mulW 26214399 (testEq (minusW wfI) (aP (plusW (step wfH)) (plusW wfH)) wfc)) (mulW 26214399 (testLE (minusW (step wfO)) (plusW wfR) wgg))))))) rfl))))) (mulW 24 (testLT (sM 8 (minusW (step wcy))) (plusW wcT) (@RealTerm.notLe (raa * Rules.L false
       raa) wgh (@revLe (@RealTerm.le (raa * Rules.L false raa) wgh) wbf (@RealTerm.add wbg wfF) (@Rules.compareLe false false false 0 3 (raa * Rules.L false raa) (raf * rag) wcn) (endLT (aP (plusW (step wgu)) (sP 3 wgv)) (minusW (step wgs)) 24 (sumW (sumW
       (sumW (sumW (mulW 247870677691321134712351343932861248906347575377919929 (testLT wgw (plusW wgx) wak)) (sumW (mulW 3868562622766813359059763224 (testRev wgw (plusW wgu) wcX)) (testLT (sM 100 (minusW (step wgt))) (sP 70 (plusW wgx)) wbZ.2))) (sumW (mulW
       kQ27 (testLE (minusW wgx) (plusW wgt) ha)) (sumW (mulW kQ28 (testLT (minusW wgq) (plusW wgn) wdb)) (mulW kQ27 (testRev (minusW wgl) (plusW (step wgl)) wau.2))))) (sumW (sumW (mulW 24 (testRev (minusW (step wgu)) (plusW wgj) wcm)) (sumW (mulW kQ29
       (testRev (sM 53 (minusW (step wgr))) (plusW (step wgq)) wdh.2.1)) (mulW kQ27 (testRev (aM (minusW (step wgn)) (minusW wgt)) (plusW wgl) wdk)))) (sumW (mulW kQ27 (testRev (minusW wgm) (plusW (step wgn)) wdn)) (sumW (mulW kQ27 (testRev (sM 8 (minusW (step
       wgk))) (plusW wgm) wdr)) (mulW kQ29 (testRev (minusW (start wgi)) (plusW (step wgj)) wdu)))))) (sumW (sumW (sumW (mulW kQ28 (testLE (sM 1048576 (minusW (step wgm))) (plusW wgq) wdw)) (sumW (mulW kQ29 (testLE (minusW wgu) (plusW wgk) wdy)) (mulW kQ25
       (testLT (sM 65536 (minusW (step wgl))) (aP (plusW (step wgm)) wgy) wdB)))) (sumW (mulW 205033819006641108030167449599 (testLT (sM 65536 (minusW wgr)) (aP (plusW (step wgr)) wgy) wdC)) (sumW (mulW 24 (testLT (sM 65536 (minusW wgo)) (aP (plusW wgp) wgy)
       wdD)) (mulW 1638399 (testLT (sM 65536 (minusW wgn)) (aP (plusW wgo) wgy) wdE))))) (sumW (sumW (mulW 24 (testRev (aM (minusW wgp) (minusW (step wgo))) (plusW (step wgp)) wdF)) (sumW (mulW kQ29 (testRev (aM (minusW wgk) (minusW (step wgq))) (plusW (start
       wgi)) wdJ)) (mulW 59029581035870565171199 (testLT (sM 65536 (minusW (step wgj))) (aP (plusW (step wgk)) wgy) wdM)))) (sumW (sumW (mulW 24 (testRev (aM (minusW wgj) (minusW wgs)) (plusW (step wgs)) wfZ)) (mulW 24 (testLT (minusW wgu) (aP (plusW (step
       wgo)) (sP 1 wgv)) wec))) (sumW (mulW 13437096362419231655865053976985599 (testLT (sM kQ2 (minusW wgx)) (plusW wgr) wew)) (mulW 24 (testLE (minusW (step wgp)) (plusW wgs) wgg))))))) rfl))))))))))) rfl)))) (mulW 60446290980731458682879789 (testLT wgz wgB
       wak))) (sumW (mulW 49 (testRev wgz (plusW wgA) wcX)) (mulW 2 (testLT (sM 100 (minusW (step wbp))) (sP 70 wgB) wbZ.2)))) (sumW (sumW (mulW 49 (testEq (minusW wbm) (sP 43 (plusW wbn)) wgC.2.1)) (mulW 49 (testRev (minusW (step wbq)) (plusW wbj) wcm)))
       (sumW (mulW 49 (testRev (sM 44 (minusW wbn)) (plusW (step wbl)) waD.2.1)) (sumW (mulW 49 (testEq (minusW (start wbi)) (plusW wbp) (@Rules.compareEq false (rah * rag) (rah * rad ^ m) (@Monomial.Proof.dist (rah) (rag) (rad ^ m) (rah * rag) (rah * rad ^ m)
       (@Monomial.Proof.rfl' (rah * rag)) (@Monomial.Proof.rfl' (rah * rad ^ m)) waQ)))) (mulW 49 (testRev (minusW (step wbj)) (plusW (step wbq)) wcl)))))) (sumW (sumW (sumW (mulW 49 (testLT (sM 65536 (minusW (step wbm))) (aP (plusW wbn) (sP 1048576 wgB))
       wdC)) (mulW 49 (testRev (aM (minusW wbk) (minusW (step wbk))) (plusW wbl) wdF))) (sumW (mulW 49 (testEq (minusW wbp) (aP (plusW wbk) (plusW (step wbn))) (wgD.2.2.2.2.2.2.2.2.2.2.1 (wgD.1 wbV waP)))) (mulW 49 (testEq (minusW wbq) (aP (plusW wbm) (plusW
       (start wbi))) (wgE.2.2.2.2.2.2.2.2.2.2.1 (wgE.1 (wgC.1 wbC) ((@Rules.mul_rules false (rah) (rag)).1 wbV waR))))))) (sumW (sumW (mulW 49 (testRev (aM (minusW (step wbn)) (minusW (step wbl))) (plusW (step wbj)) wci)) (mulW 49 (testRev (aM (minusW wbj)
       (minusW wbo)) (plusW (step wbo)) wfZ))) (sumW (mulW 49 (testLT (minusW wgA) (aP (plusW (step wbk)) (sP 1 wbr)) wec)) (sumW (mulW 3276799 (testLT (sM kQ2 (minusW (step wgA))) (plusW (step wbm)) wew)) (mulW 49 (testLE (minusW wbl) (plusW wbo) wgg)))))))
       rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

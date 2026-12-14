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
-- Arithmetic certificate for arcInner. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 241785163922925835019891600
private abbrev kQ1 : ℕ := 15692993790894962209827932092039277696054378205247018578798400
private abbrev kQ2 : ℕ := 18446744073709551616
private abbrev kQ3 : ℕ := 697704986845303179768523464784826800
private abbrev kQ4 : ℕ := 6871947673599
private abbrev kQ5 : ℕ := 29515240877898019635199
private abbrev kQ6 : ℕ := 40565438177322983538031952239001599
private abbrev kQ7 : ℕ := 212679724511123123931876961789176446975999
private abbrev kQ8 : ℕ := 1622617527092919341521278089769779199
private abbrev kQ9 : ℕ := 1677721599
private abbrev kQ10 : ℕ := 72141004799
private abbrev kQ11 : ℕ := 9455665781145599

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_arcInner
    (z : ℕ)
    (m : ℕ)
    (evt434 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 32 1))) 3 (rc z))
    (evt480 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 32 1)))) (@Asym.costOf 1048576 (20 * ((Nat.cast (z ^ 40) : ℝ))⁻¹⁻¹))) 3 (rc m)) :
    (20 / ((rc (z ^ 40)))⁻¹) ^ (12 * (m * 2 ^ m)) * Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) ≤ Real.exp (-32 * (Real.sqrt (rc z) * (rc z) ^ 2 * (rc (m * 2 ^ m))) / ((rc (z ^ 40)))⁻¹) := by
  exact (
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc (z ^ 40));
    let rac := (rc count9);
    let rad := (rc m);
    let rae := (rc (2 ^ m));
    let raf := (rc (12 * count9));
    let rag := (rc 2);
    let rah := (rc 12);
    let waa := @Rules.L false (raa ^ 2 * max 0 raa ^ (1 / 2));
    let wab := @Rules.L false ((rab)⁻¹⁻¹);
    let wac := @Rules.L false (raa ^ 43 * (rad * rae));
    let wad := @Rules.L false (raa ^ 2);
    let wae := @Rules.L false (√raa * raa ^ 2 * (rad * rae));
    let waf := @Rules.L false ((rab)⁻¹⁻¹ * (√raa * raa ^ 2 * rac));
    let wag := @Rules.L false (raa ^ 43);
    let wah := @Rules.Scale.K false 2 1;
    let wai := @Rules.L false (rab);
    let waj := @Rules.Scale.K false 1 2;
    let wak := @Rules.L false (max 0 raa);
    let wal := @Rules.L false wak;
    let wam := @Rules.L false (√raa * raa ^ 2);
    let wan := @Rules.L false (1 / 2 * Rules.L false (max 0 raa));
    let wao := @Rules.L false (raa);
    let wap := @Rules.L false wao;
    let waq := @Rules.L false (max 0 raa ^ (1 / 2));
    let war := @Rules.L false 2;
    let was := @Rules.L false (√raa * raa ^ 2 * rac);
    let wat := @Rules.L false (raa ^ 40);
    let wau := @Rules.L false ((rab)⁻¹);
    let wav := @Rules.L false (rad * rae);
    let waw := stack waa (stack wab (stack wac (stack wad (stack wae (stack waf (stack wag (stack wah (stack wai (stack waj (stack wal (stack wam (stack wan (stack wap (stack wak (stack wao (stack (1 / 2 * Rules.L false (max 0 raa)) (stack waq (stack war
       (stack was (stack wat (stack wau (stack 1 (stack wav (@Pack.Slots.nil kQ0))))))))))))))))))))))));
    let wax := step (start waw);
    let way := step (step wax);
    let waz := step (step way);
    let waA := step (step waz);
    let waB := step (step waA);
    let waC := step (step waB);
    let waD := step (step waC);
    let waE := step (step waD);
    let waF := step (step waE);
    let waG := plusW (step waF);
    let waH := @Rules.mul_rules false (raa ^ 43) (rad * rae);
    let waI := (@Rules.npowLit false (raa) 43 rfl).2;
    let waJ := @RealTerm.zero;
    let waK := @Asym.costOf 1048576 1;
    let waL := @Rules.Scale.K false 32 1;
    let waM := @Asym.costOf 1048576 waL;
    let waN := @Asym.envelope waK waM;
    let waO := @Pack.Slots.nil 4194308;
    let waP := stack waN (stack 1 waO);
    let waQ := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waP;
    let waR := step (start waP);
    let waS := @Rules.one_rule;
    let waT := @RealTerm.reflex waN;
    let waU := endLT (Pack.zeroP waQ) (minusW (start waP)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waQ) (plusW waR) waS)) (testLE (sM 1048576 (minusW waR)) (plusW (start waP)) ((@Asym.costSpecs waN 1048576 1 (@Asym.envelopeLeft waN waK waM waT)).1))) rfl;
    let waV := @RealTerm.weaken waJ waN waU;
    let waW := @chainWS waJ waN (raa) waV (@Asym.wideHead false waN 3 (raa) (id evt434));
    let waX := @Asym.costOf 1048576 waN;
    let waY := @Asym.costOf 1048576 (20 * (rab)⁻¹⁻¹);
    let waZ := @Asym.envelope waX waY;
    let wba := stack waZ (stack waN waO);
    let wbb := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wba;
    let wbc := step (start wba);
    let wbd := @RealTerm.reflex waZ;
    let wbe := @RealTerm.weaken waJ waZ (endLT (Pack.zeroP wbb) (minusW (start wba)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbb) (plusW wbc) waU)) (testLE (sM 1048576 (minusW wbc)) (plusW (start wba)) ((@Asym.costSpecs waZ 1048576 waN (@Asym.envelopeLeft
       waZ waX waY wbd)).1))) rfl);
    let wbf := @chainWS waJ waZ (rad) wbe (@Asym.wideHead false waZ 3 (rad) (id evt480));
    let wbg := (@Rules.pow_rules false (rag) m).2;
    let wbh := @Pack.Slots.nil 12;
    let wbi := stack 2 (stack 1 wbh);
    let wbj := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbi;
    let wbk := step (start wbi);
    let wbl := @Rules.Scale.nat 2;
    let wbm := wbg.1 (endLT (Pack.zeroP wbj) (minusW (start wbi)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wbj) (plusW wbk) waS)) (testRev (sM 2 (minusW wbk)) (plusW (start wbi)) (@Rules.Scale.linear 2 1 false 2 0 wbl))) rfl);
    let wbn := @Rules.nat_pow 2 m;
    let wbo := (@Rules.mul_rules false (rad) (rae)).1 wbf (@chainSW waJ (rag ^ m) (rae) wbm (@RealTerm.eqGe (rae) (rag ^ m) wbn));
    let wbp := waH.1 (waI.1 waW) wbo;
    let wbq := @Rules.L false (rad);
    let wbr := @Rules.L false wbq;
    let wbs := @Rules.L false wbr;
    let wbt := @Rules.L false 1;
    let wbu := stack wad (stack wah (stack wai (stack waj (stack wal (stack wam (stack wan (stack (raa ^ 43 * rac) (stack was (stack wau (stack (-(raa ^ 43 * rac)) (stack (raf * Rules.L false (20 / (rab)⁻¹)) (stack (@Rules.L false (rad * rag ^ m)) (stack (20 *
       (rab)⁻¹⁻¹) (stack waa (stack wab (stack wae (stack ((rab)⁻¹⁻¹) (stack waf (stack (@Rules.L false (Real.exp (-(raa ^ 43 * rac)))) (stack (@Rules.L false ((20 / (rab)⁻¹) ^ (12 * count9))) (stack (Rules.L false (20 * (rab)⁻¹⁻¹) * (rad * rae)) (stack
       (@Rules.L false ((20 / (rab)⁻¹) ^ (12 * count9) * Real.exp (-(raa ^ 43 * rac)))) (stack (Rules.L false (20 * (rab)⁻¹⁻¹) * rac) (stack (-32 * (√raa * raa ^ 2 * rac) * (rab)⁻¹⁻¹) (stack (@Rules.L false (Real.exp (-32 * (√raa * raa ^ 2 * rac) / (rab)⁻¹)))
       (stack (raa ^ 43 * (rad * rae)) (stack wbs (stack (Rules.L false (20 * (rab)⁻¹⁻¹) * (rah * rac)) (stack wbr (stack ((rab)⁻¹⁻¹ * (√raa * raa ^ 2 * rac)) (stack wbq (stack (@Rules.L false war) (stack waZ (stack (@Rules.L false (rad * Rules.L false rag))
       (stack (rad * Rules.L false rag) (stack (@Rules.L false (rag ^ m)) (stack wap (stack wak (stack wao (stack (1 / 2 * Rules.L false (max 0 raa)) (stack waq (stack war (stack wat (stack wbt (stack 1 (stack wav (@Pack.Slots.nil
       kQ1)))))))))))))))))))))))))))))))))))))))))))))));
    let wbv := step (start wbu);
    let wbw := step (step wbv);
    let wbx := step (step wbw);
    let wby := step (step wbx);
    let wbz := step (step wby);
    let wbA := step (step wbz);
    let wbB := step (step wbA);
    let wbC := step (step wbB);
    let wbD := step (step wbC);
    let wbE := step (step wbD);
    let wbF := step (step wbE);
    let wbG := step (step wbF);
    let wbH := step (step wbG);
    let wbI := plusW (step wbH);
    let wbJ := step (step wbH);
    let wbK := step (step wbJ);
    let wbL := @Rules.exp_false (-32 * (√raa * raa ^ 2 * rac) / (rab)⁻¹);
    let wbM := Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up
       kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1
       (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 1))))))))))))))))))))))))))))))))))))))))))))))) wbu);
    let wbN := step (step wbK);
    let wbO := step (step wbN);
    let wbP := step (step wbO);
    let wbQ := step (step wbP);
    let wbR := step (step wbQ);
    let wbS := step (step wbR);
    let wbT := step (step wbS);
    let wbU := step (step wbT);
    let wbV := @Rules.log_one_rule false;
    let wbW := @Rules.log_two_false;
    let wbX := @Asym.wideTail false waZ 2 (rad) (id evt480);
    let wbY := @Asym.wideTail false waZ 1 wbq wbX;
    let wbZ := @Rules.inv_rules false ((rab)⁻¹);
    let wca := @Rules.Scale.left 20 ((rab)⁻¹⁻¹) false 20 1 (@Rules.Scale.nat 20);
    let wcb := @Rules.inv_rules false (rab);
    let wcc := @Rules.nat_pow z 40;
    let wcd := @Rules.compareEq false (rab) (raa ^ 40) wcc;
    let wce := plusW (step wbS);
    let wcf := @Rules.Scale.K2 false;
    let wcg := (@Rules.npowLit false (raa) 2 rfl).2;
    let wch := (@Rules.npowLit false (raa) 40 rfl).2;
    let wci := minusW (step wbR);
    let wcj := @Rules.Scale.left (1 / 2) wak false 1 2 (@Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one wbl);
    let wck := @Rules.Scale.linear (1 / 2 * Rules.L false (max 0 raa)) wak false 1 1 wcj;
    let wcl := plusW (step wbK);
    let wcm := @RealTerm.scale 32 (√raa * raa ^ 2 * rac);
    let wcn := @RealTerm.scale 32 ((rab)⁻¹⁻¹ * (√raa * raa ^ 2 * rac));
    let wco := @Monomial.Proof.single ((rab)⁻¹⁻¹);
    let wcp := @Monomial.Proof.single (-32 * (√raa * raa ^ 2 * rac));
    let wcq := @Rules.L false (20 * (rab)⁻¹⁻¹);
    let wcr := @Monomial.Proof.single wcq;
    let wcs := @Monomial.Proof.single (raf);
    let wct := @Monomial.Proof.rfl' (Rules.L false (20 * (rab)⁻¹⁻¹) * (rah * rac));
    let wcu := @Rules.nat_mul m (2 ^ m);
    let wcv := @Rules.compareEq false (√raa * raa ^ 2 * rac) (√raa * raa ^ 2 * (rad * rae)) (@Monomial.Proof.dist (√raa * raa ^ 2) (rac) (rad * rae) (√raa * raa ^ 2 * rac) (√raa * raa ^ 2 * (rad * rae)) (@Monomial.Proof.rfl' (√raa * raa ^ 2 * rac))
       (@Monomial.Proof.rfl' (√raa * raa ^ 2 * (rad * rae))) wcu);
    let wcw := @Monomial.Proof.single (raa ^ 2);
    let wcx := @Monomial.Proof.single (√raa);
    let wcy := @Monomial.Proof.dist (raa ^ 2) (√raa) (max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) (@Monomial.Proof.join (raa ^ 2 * √raa) (√raa * raa ^ 2) (√raa * (raa ^ 2 * 1)) (@Monomial.Proof.merge (raa ^ 2) (√raa) (raa ^ 2 * 1)
       (√raa * 1) (√raa * (raa ^ 2 * 1)) wcw wcx (@Monomial.Proof.takeR (√raa) (raa ^ 2 * 1) 1 (raa ^ 2 * 1) (@Monomial.Proof.right (raa ^ 2 * 1)))) (@Monomial.Proof.merge (√raa) (raa ^ 2) (√raa * 1) (raa ^ 2 * 1) (√raa * (raa ^ 2 * 1)) wcx wcw
       (@Monomial.Proof.takeL (√raa) 1 (raa ^ 2 * 1) (raa ^ 2 * 1) (@Monomial.Proof.left (raa ^ 2 * 1))))) (@Monomial.Proof.rfl' (raa ^ 2 * max 0 raa ^ (1 / 2))) (@Rules.sqrt_rule (raa));
    let wcz := @Rules.compareEq false (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) wcy;
    let wcA := @Monomial.Proof.rfl' (Rules.L false (20 * (rab)⁻¹⁻¹) * rac);
    let wcB := @Monomial.Proof.dist wcq (rac) (rad * rae) (Rules.L false (20 * (rab)⁻¹⁻¹) * rac) (Rules.L false (20 * (rab)⁻¹⁻¹) * (rad * rae)) wcA (@Monomial.Proof.rfl' (Rules.L false (20 * (rab)⁻¹⁻¹) * (rad * rae))) wcu;
    let wcC := @Rules.Scale.Kinv false 2;
    let wcD := @Rules.rpow_rules false (max 0 raa) (1 / 2);
    let wcE := @Rules.max_rules 0 (raa);
    let wcF := wcD.2.2.1 wcE.1;
    let wcG := @Rules.compareEq false (max 0 raa) (raa) (wcE.2.2.1 ((@Rules.nat_rules z).1));
    let wcH := @Rules.compareEq false wak wao wcG;
    let wcI := sP 1048576 (plusW wbU);
    let wcJ := @Rules.mul_rules false (rad) (@Rules.L false (rag));
    let wcK := wcJ.2.2.2.2;
    let wcL := stack war (stack 1 (@Pack.Slots.nil 676));
    let wcM := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wcL;
    let wcN := step (start wcL);
    let wcO := endLT (Pack.zeroP wcM) (minusW (start wcL)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wcM) (plusW wcN) (@RealTerm.weaken waJ 1 waS))) (testLT (sM 69 (minusW wcN)) (sP 100 (plusW (start wcL))) wbW.1)) rfl;
    let wcP := @Rules.mul_rules false (raa ^ 2) (max 0 raa ^ (1 / 2));
    let wcQ := wcP.2.2.2.2;
    let wcR := wcP.1 (wcg.1 waW) (wcD.2.1 (@chainSW waJ (raa) (max 0 raa) waW wcE.2.1));
    let wcS := wcQ.2.2.2.2.2.2.1 wcR;
    let wcT := @Rules.mul_rules false (rad) (rag ^ m);
    let wcU := @Asym.wideTail false waN 2 (raa) (id evt434);
    let wcV := @chainWS waJ waN wao waV (@Asym.wideHead false waN 2 wao wcU);
    let wcW := @chainSW waJ wao wak wcV (@RealTerm.eqGe wak wao wcG);
    let wcX := (@Rules.Scale.lift false (1 / 2 * Rules.L false (max 0 raa)) wak false 1 2 wcj rfl).1 wcW;
    let wcY := wbZ.2.2.2.1 (wcb.2.2.2.1 ((@Rules.nat_rules (z ^ 40)).1));
    let wcZ := stack wak (stack (1 / 2 * Rules.L false (max 0 raa)) wbh);
    let wda := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wcZ;
    let wdb := step (start wcZ);
    let wdc := ((@Rules.log_rules false (1 / 2 * Rules.L false (max 0 raa))).2).1 (@RealTerm.weaken waJ (1 / 2 * Rules.L false (max 0 raa)) (endLT (Pack.zeroP wda) (minusW wdb) 1 (sumW (testLT (Pack.zeroM wda) (plusW (start wcZ)) wcW) (testRev (minusW (start
       wcZ)) (sP 2 (plusW wdb)) wck)) rfl));
    let wdd := @Rules.mul_rules false (√raa * raa ^ 2) (rad * rae);
    let wde := @RealTerm.eqGe (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) wcy;
    let wdf := @chainSW waJ (raa ^ 2 * max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) wcR wde;
    let wdg := wdd.2.2.2.2.2.2.2.2.2.2.1 (wdd.1 wdf wbo);
    let wdh := @Rules.mul_rules false ((rab)⁻¹⁻¹) (√raa * raa ^ 2 * rac);
    let wdi := wdh.2.2.2.2;
    let wdj := @Rules.mul_rules false (√raa * raa ^ 2) (rac);
    let wdk := wbZ.2.1 (wcb.2.1 (@chainSW waJ (raa ^ 40) (rab) (wch.1 waW) (@RealTerm.eqGe (rab) (raa ^ 40) wcc)));
    let wdl := @chainSW waJ (rad * rae) (rac) wbo (@RealTerm.eqGe (rac) (rad * rae) wcu);
    let wdm := wdi.2.2.2.2.2.2.1 (wdh.1 wdk (wdj.1 wdf wdl));
    let wdn := stack war (stack 1 (@Pack.Slots.nil 1352));
    let wdo := step (start wdn);
    let wdp := @RealTerm.scale kQ2 1;
    let wdq := @Rules.L false wap;
    let wdr := @Asym.wideTail false waN 1 wao wcU;
    let wds := stack wdq (stack war (stack wbt (stack 1 (@Pack.Slots.nil 723530640))));
    let wdt := step (start wds);
    let wdu := Pack.Env.mk 723530640 (Pack.up 723530640 (Pack.up 723530640 (Pack.up 723530640 (Pack.up 723530640 1)))) wds;
    let wdv := step (step wdt);
    let wdw := start (stack war (stack 1 (@Pack.Slots.nil 680)));
    let wdx := start (stack wdq (stack waN (stack 1 (@Pack.Slots.nil 72351784))));
    let wdy := step (step wdx);
    let wdz := start (stack waN (stack waL (stack 1 (@Pack.Slots.nil 373293136))));
    let wdA := step (step wdz);
    let wdB := start (stack waL (stack wah (stack 1 (@Pack.Slots.nil 3780))));
    let wdC := step (step wdB);
    let wdD := start (stack war (stack wah (stack 1 (@Pack.Slots.nil 1076))));
    let wdE := step (step wdD);
    let wdF := @RealTerm.notLe wap wdp (@revLe (@RealTerm.le wap wdp) wdq (@RealTerm.add wbt (@RealTerm.scale 64 war)) (@Rules.compareLe false false false 0 64 wap 1 (@chainWS waJ waN wap waV (@Asym.wideHead false waN 1 wap wdr))) (endLT (aP (plusW (step wdt))
       (sP 64 (plusW wdt))) (minusW (start wds)) 49 (sumW (sumW (mulW 49 (testLE (minusW (step wdt)) (Pack.zeroP wdu) (@RealTerm.eqLe wbt waJ wbV))) (mulW 319 (testLT (sM 10 (minusW wdt)) (sP 7 (plusW wdv)) (endLT (sP 10 (plusW wdw)) (sM 7 (minusW (step wdw)))
       9 (testLT (sM 100 (minusW wdw)) (sP 70 (plusW (step wdw))) wbW.2) rfl)))) (sumW (mulW 9 (testLT (sM 18087936 (minusW wdv)) (sP 5 (plusW (start wds))) (endLT (sP 18087936 (plusW wdy)) (sM 5 (minusW wdx)) 0 (sumW (testLT (sM 18087936 (minusW wdy)) (sP 5
       (plusW (step wdx))) (endLT (sP 18087936 (plusW wdA)) (sM 5 (minusW wdz)) 3 (sumW (mulW 1048575 (testLT (sM 69 (minusW wdA)) (sP 20 (plusW (step wdz))) (endLT (sP 69 (plusW wdC)) (sM 20 (minusW wdB)) 4 (sumW (mulW 4 (testLT (sM 69 (minusW wdC)) (sP 100
       (plusW (step wdB))) (endLT (sP 69 (plusW wdE)) (sM 100 (minusW (step wdD))) 0 (sumW (testLT (sM 69 (minusW wdE)) (sP 100 (plusW wdD)) wbW.1) (mulW 99 (testRev (minusW wdD) (plusW (step wdD)) wcf))) rfl))) (mulW 99 (testRev (sM 5 (minusW (step wdB)))
       (plusW wdB) (@Rules.Scale.Kpower false 32 5 2 rfl)))) rfl))) (mulW 19 (testLE (sM 1048576 (minusW (step wdz))) (plusW wdz) ((@Asym.costSpecs waN 1048576 waL (@Asym.envelopeRight waN waK waM waT)).1)))) rfl)) (mulW 4 (testLT (minusW (step wdx)) (plusW
       wdx) (@Asym.wideHead false waN 0 wdq (@Asym.wideTail false waN 0 wap wdr))))) rfl))) (mulW 180877119 (testLT (Pack.zeroM wdu) (plusW wdv) waS)))) rfl));
    let wdG := @RealTerm.scale 32 (Rules.L false (20 * (rab)⁻¹⁻¹) * (rad * rae));
    let wdH := @Rules.L false (Rules.L false (20 * (rab)⁻¹⁻¹) * (rad * rae));
    let wdI := @Rules.Scale.K false 5 1;
    let wdJ := @Rules.Scale.K false 20 1;
    let wdK := stack (@Rules.L false (Rules.L false (20 * (rab)⁻¹⁻¹) * rac)) (stack wdI (stack wab (stack wac (stack wag (stack wdJ (stack wah (stack wai (stack waj (stack (@Rules.L false (rac)) (stack wal (stack wan (stack wap (stack wao (stack wak (stack
       (@Rules.L false wcq) (stack (1 / 2 * Rules.L false (max 0 raa)) (stack wcq (stack war (stack wat (stack wau (stack wdH (stack wav (stack 1 (@Pack.Slots.nil kQ3))))))))))))))))))))))));
    let wdL := step (start wdK);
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
    let wdW := plusW (step wdT);
    let wdX := @Rules.Scale.enclose false 5 256 594 595 rfl rfl;
    let wdY := step (step wdV);
    let wdZ := plusW (step wdN);
    let wea := @Rules.Scale.Kproduct false 20 2 2 5 rfl rfl;
    let web := waH.2.2.2.2.2.2.2.2.2.2.1 wbp;
    let wec := sP 1048576 (plusW wdY);
    let wed := (@Rules.Scale.lift false (20 * (rab)⁻¹⁻¹) ((rab)⁻¹⁻¹) false 20 1 wca rfl).1 wdk;
    let wee := stack wab (stack wcq (stack wdJ wbh));
    let wef := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wee;
    let weg := step (start wee);
    let weh := Pack.zeroM wef;
    let wei := stack wau (@Pack.Slots.nil 8);
    let wej := stack wab wei;
    let wek := Pack.zeroP (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wej);
    let wel := step (start wej);
    let wem := stack wai wei;
    let wen := step (start wem);
    let weo := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wem);
    let wep := stack wao (stack wat (@Pack.Slots.nil 164));
    let weq := Pack.Env.mk 164 (Pack.up 164 (Pack.up 164 1)) wep;
    let wer := step (start wep);
    let wes := stack wdI (stack wdJ (stack wah (@Pack.Slots.nil 16)));
    let wet := Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 1))) wes;
    let weu := step (start wes);
    let wev := Pack.zeroM wet;
    let wew := stack wdI (stack war (@Pack.Slots.nil 3400));
    let wex := Pack.Env.mk 3400 (Pack.up 3400 (Pack.up 3400 1)) wew;
    let wey := step (start wew);
    let wez := endLT (Pack.zeroP wef) (minusW weg) 0 (sumW (testLT weh (plusW (start wee)) (endLT wek (minusW (start wej)) 0 (sumW (testLT (minusW wel) wek (endLT (plusW wen) weo 0 (sumW (testLT weo (plusW (start wem)) (@chainSW waJ wat wai (endLT (Pack.zeroP
       weq) (minusW wer) 0 (sumW (mulW 39 (testLT (Pack.zeroM weq) (plusW (start wep)) wcV)) (testRev (sM 40 (minusW (start wep))) (plusW wer) wch.2.1)) rfl) (@RealTerm.eqGe wai wat wcd))) (testEq (minusW wen) (minusW (start wem)) wcb.1)) rfl)) (testRev (nM
       (plusW wel)) (plusW (start wej)) wbZ.1)) rfl)) (sumW (testLE weh (plusW (step weg)) (@RealTerm.weaken waJ wdJ (endLT (Pack.zeroP wet) (minusW weu) 0 (sumW (mulW 1 (testLT wev (plusW (step weu)) (@chainSW waJ war wah wcO (@RealTerm.eqGe wah war wcf))))
       (sumW (testLE wev (plusW (start wes)) (@RealTerm.weaken waJ wdI (endLT (Pack.zeroP wex) (minusW (start wew)) 255 (sumW (mulW 593 (testLT (Pack.zeroM wex) (plusW wey) wcO)) (testLE (sM 594 (minusW wey)) (sP 256 (plusW (start wew))) wdX.1)) rfl)))
       (testRev (aM (sM 2 (minusW (step weu))) (minusW (start wes))) (plusW weu) wea))) rfl))) (testRev (aM (minusW (start wee)) (minusW (step weg))) (plusW weg) wed))) rfl;
    let weA := @Rules.mul_rules false wcq (rac);
    let weB := step (step waF);
    let weC := step (step weB);
    let weD := plusW (step weC);
    let weE := plusW (step waE);
    let weF := step (step weC);
    Classical.byContradiction (fun hB2775 =>
    let weG := @Asym.realNLe ((20 / (rab)⁻¹) ^ (12 * count9) * Real.exp (-(raa ^ 43 * rac))) (Real.exp (-32 * (√raa * raa ^ 2 * rac) / (rab)⁻¹)) hB2775;
    endW (sumW (sumW (sumW (sumW (mulW 49 (testLE (minusW (step wax)) (aP (plusW waz) (sP 6 waG)) (@Rules.compareLe false false false 0 6 (raa ^ 43 * (rad * rae)) ((rab)⁻¹⁻¹ * (√raa * raa ^ 2 * rac)) wbp (endLE wbI (sM 64 (minusW (step wbK))) 124 (sumW (sumW
       (sumW (sumW (sumW (mulW 199 (testLT (minusW wbH) (plusW (step wbF)) (@liftLt false (Real.exp (-32 * (√raa * raa ^ 2 * rac) / (rab)⁻¹)) ((20 / (rab)⁻¹) ^ (12 * count9) * Real.exp (-(raa ^ 43 * rac))) weG wbL.1))) (mulW
       3923248447723740547629145974827802663654074242087991828807679 (testLT wbM (plusW wbU) waS))) (sumW (mulW kQ4 (testRev wbM (plusW (step wbT)) wbV)) (sumW (mulW 2126797245111231239318769617960483946495 (testLT (sM 100 (minusW (step wbS))) (sP 70 (plusW
       wbU)) wbW.2)) (mulW kQ5 (testLT (minusW wbO) (plusW wbJ) (@Asym.wideHead false waZ 0 wbs (@Asym.wideTail false waZ 0 wbr wbY))))))) (sumW (sumW (mulW 199 (testRev (minusW (step wbG)) (plusW wbH) wbL.2)) (sumW (mulW 199 (testEq (minusW (step wbE)) (plusW
       wbA) ((((@Rules.pow_rules false (20 / (rab)⁻¹) (12 * count9)).2).2).1))) (mulW 199 (testEq (minusW wbE) (plusW (step wbz)) ((@Rules.exp_false (-(raa ^ 43 * rac))).2))))) (sumW (mulW kQ6 (testRev (nM (plusW wbz)) (plusW wbC) wbZ.1)) (sumW (mulW
       30948973218782793836999475199 (testRev (sM 20 (minusW wbD)) (plusW wbB) (@Rules.Scale.linear (20 * (rab)⁻¹⁻¹) ((rab)⁻¹⁻¹) false 20 0 wca))) (mulW 199 (testEq (minusW (step wbz)) (minusW wby) (@Rules.neg_rule (raa ^ 43 * rac)))))))) (sumW (sumW (sumW
       (mulW kQ6 (testEq (minusW wbz) (minusW (step wbv)) wcb.1)) (sumW (mulW kQ6 (testRev (minusW wbT) (plusW (step wbv)) wcd)) (mulW kQ7 (testEq (minusW wbv) wce wcf)))) (sumW (mulW 104857599 (testRev (sM 2 (minusW wbR)) (plusW (start wbu)) wcg.2.1)) (sumW
       (mulW kQ6 (testRev (sM 40 (minusW wbR)) (plusW wbT) wch.2.1)) (mulW kQ8 (testEq (sM 2 wci) (plusW (step wbQ)) wck))))) (sumW (sumW (mulW 104857599 (testRev (minusW wbP) (plusW (step wbP)) wbg.2.1)) (sumW (mulW 199 (testRev (nM (sP 32 wcl)) (plusW (step
       wbG)) (@Monomial.Proof.dist ((rab)⁻¹⁻¹) (-32 * (√raa * raa ^ 2 * rac)) (@RealTerm.neg wcm) (-32 * (√raa * raa ^ 2 * rac) * (rab)⁻¹⁻¹) (@RealTerm.neg wcn) (@Monomial.Proof.join ((rab)⁻¹⁻¹ * (-32 * (√raa * raa ^ 2 * rac))) (-32 * (√raa * raa ^ 2 * rac) *
       (rab)⁻¹⁻¹) (-32 * (√raa * raa ^ 2 * rac) * ((rab)⁻¹⁻¹ * 1)) (@Monomial.Proof.merge ((rab)⁻¹⁻¹) (-32 * (√raa * raa ^ 2 * rac)) ((rab)⁻¹⁻¹ * 1) (-32 * (√raa * raa ^ 2 * rac) * 1) (-32 * (√raa * raa ^ 2 * rac) * ((rab)⁻¹⁻¹ * 1)) wco wcp
       (@Monomial.Proof.takeR (-32 * (√raa * raa ^ 2 * rac)) ((rab)⁻¹⁻¹ * 1) 1 ((rab)⁻¹⁻¹ * 1) (@Monomial.Proof.right ((rab)⁻¹⁻¹ * 1)))) (@Monomial.Proof.merge (-32 * (√raa * raa ^ 2 * rac)) ((rab)⁻¹⁻¹) (-32 * (√raa * raa ^ 2 * rac) * 1) ((rab)⁻¹⁻¹ * 1) (-32 *
       (√raa * raa ^ 2 * rac) * ((rab)⁻¹⁻¹ * 1)) wcp wco (@Monomial.Proof.takeL (-32 * (√raa * raa ^ 2 * rac)) 1 ((rab)⁻¹⁻¹ * 1) ((rab)⁻¹⁻¹ * 1) (@Monomial.Proof.left ((rab)⁻¹⁻¹ * 1))))) (@Monomial.Proof.neg ((rab)⁻¹⁻¹) wcm wcn (@Monomial.Proof.scale
       ((rab)⁻¹⁻¹) 32 (√raa * raa ^ 2 * rac) ((rab)⁻¹⁻¹ * (√raa * raa ^ 2 * rac)) (@Monomial.Proof.rfl' ((rab)⁻¹⁻¹ * (√raa * raa ^ 2 * rac))))) (@Rules.Scale.linear (-32 * (√raa * raa ^ 2 * rac)) (√raa * raa ^ 2 * rac) true 32 0 (@Rules.Scale.left (-32) (√raa
       * raa ^ 2 * rac) true 32 1 (@Rules.Scale.negate 32 false 32 1 (@Rules.Scale.nat 32))))))) (mulW 199 (testEq (minusW wbA) (plusW (step wbJ)) (@Monomial.Proof.dist wcq (raf) (rah * rac) (raf * Rules.L false (20 / (rab)⁻¹)) (Rules.L false (20 * (rab)⁻¹⁻¹)
       * (rah * rac)) (@Monomial.Proof.join (Rules.L false (20 * (rab)⁻¹⁻¹) * raf) (raf * Rules.L false (20 / (rab)⁻¹)) (raf * (Rules.L false (20 * (rab)⁻¹⁻¹) * 1)) (@Monomial.Proof.merge wcq (raf) (Rules.L false (20 * (rab)⁻¹⁻¹) * 1) (raf * 1) (raf * (Rules.L
       false (20 * (rab)⁻¹⁻¹) * 1)) wcr wcs (@Monomial.Proof.takeR (raf) (Rules.L false (20 * (rab)⁻¹⁻¹) * 1) 1 (Rules.L false (20 * (rab)⁻¹⁻¹) * 1) (@Monomial.Proof.right (Rules.L false (20 * (rab)⁻¹⁻¹) * 1)))) (@Monomial.Proof.merge (raf) wcq (raf * 1)
       (Rules.L false (20 * (rab)⁻¹⁻¹) * 1) (raf * (Rules.L false (20 * (rab)⁻¹⁻¹) * 1)) wcs wcr (@Monomial.Proof.takeL (raf) 1 (Rules.L false (20 * (rab)⁻¹⁻¹) * 1) (Rules.L false (20 * (rab)⁻¹⁻¹) * 1) (@Monomial.Proof.left (Rules.L false (20 * (rab)⁻¹⁻¹) *
       1))))) wct (@Rules.nat_mul 12 count9)))))) (sumW (mulW 104857599 (testRev (minusW (step wbC)) (plusW (step wby)) wcv)) (sumW (mulW 199 (testRev (minusW (step wbH)) (plusW wby) (@Monomial.Proof.dist (raa ^ 43) (rac) (rad * rae) (raa ^ 43 * rac) (raa ^ 43
       * (rad * rae)) (@Monomial.Proof.rfl' (raa ^ 43 * rac)) (@Monomial.Proof.rfl' (raa ^ 43 * (rad * rae))) wcu))) (mulW 104857599 (testRev (minusW (step wbB)) (plusW wbx) wcz))))))) (sumW (sumW (sumW (sumW (mulW 104857599 (testRev (minusW (step wbA)) (plusW
       (step wbU)) (@Rules.compareEq false (rad * rae) (rad * rag ^ m) (@Monomial.Proof.dist (rad) (rae) (rag ^ m) (rad * rae) (rad * rag ^ m) (@Monomial.Proof.rfl' (rad * rae)) (@Monomial.Proof.rfl' (rad * rag ^ m)) wbn)))) (sumW (mulW 199 (testEq (minusW
       (step wbJ)) (sP 12 (plusW wbG)) (@Monomial.Proof.dist wcq (rah * rac) (@RealTerm.scale 12 (rac)) (Rules.L false (20 * (rab)⁻¹⁻¹) * (rah * rac)) (@RealTerm.scale 12 (Rules.L false (20 * (rab)⁻¹⁻¹) * rac)) wct (@Monomial.Proof.scale wcq 12 (rac) (Rules.L
       false (20 * (rab)⁻¹⁻¹) * rac) wcA) (@Rules.Scale.linear (rah * rac) (rac) false 12 0 (@Rules.Scale.left (rah) (rac) false 12 1 (@Rules.Scale.nat 12)))))) (mulW 2399 (testEq (minusW wbG) (plusW wbF) wcB)))) (sumW (mulW kQ7 (testRev (nM (plusW wbv))
       (plusW wbw) wcC)) (sumW (mulW kQ5 (testLE (sM 1048576 (minusW wbB)) (plusW wbO) ((@Asym.costSpecs waZ 1048576 (20 * (rab)⁻¹⁻¹) (@Asym.envelopeRight waZ waX waY wbd)).1))) (mulW 104857599 (testRev wci (plusW wbS) wcF))))) (sumW (sumW (mulW kQ8 (testEq
       (minusW (step wbQ)) (plusW wbR) wcG)) (sumW (mulW kQ7 (testRev (minusW wbQ) (plusW (step wbw)) wcH)) (mulW 199 (testEq (minusW (step wbF)) (aP (plusW (step wbE)) (plusW wbE)) ((((((((((((@Rules.mul_rules false ((20 / (rab)⁻¹) ^ (12 * count9)) (Real.exp
       (-(raa ^ 43 * rac)))).2).2).2).2).2).2).2).2).2).2).1 (@chainWS waJ (Real.exp (-32 * (√raa * raa ^ 2 * rac) / (rab)⁻¹)) ((20 / (rab)⁻¹) ^ (12 * count9) * Real.exp (-(raa ^ 43 * rac))) (@RealTerm.weaken waJ (Real.exp (-32 * (√raa * raa ^ 2 * rac) /
       (rab)⁻¹)) wbL.1) weG)))))) (sumW (mulW 6872052531199 (testLT (sM 65536 (minusW wbK)) (aP (plusW wbN) wcI) (((@Rules.log_rules false wbq).2).1 (@RealTerm.weaken waJ wbq (@chainWS waJ waZ wbq wbe (@Asym.wideHead false waZ 2 wbq wbX)))))) (sumW (mulW
       450366834684723199 (testLT (sM 65536 (minusW wbJ)) (aP (plusW wbK) wcI) (((@Rules.log_rules false wbr).2).1 (@RealTerm.weaken waJ wbr (@chainWS waJ waZ wbr wbe (@Asym.wideHead false waZ 1 wbr wbY)))))) (mulW kQ4 (testRev (aM (minusW wbN) (minusW (step
       wbN))) (plusW (step wbO)) (wcK.2.2.2.2.2.2.1 (wcJ.1 wbf wcO)))))))) (sumW (sumW (sumW (mulW 104857599 (testLT (sM 65536 (minusW (step wbO))) (aP (plusW wbP) wcI) (((@Rules.log_rules false (rad * Rules.L false rag)).2).1 (wcK.1 ((@Rules.nat_rules m).1)
       (@RealTerm.weaken waJ war wcO))))) (sumW (mulW 104857599 (testRev (aM (minusW (start wbu)) (minusW wbS)) (plusW (step wbB)) wcS)) (mulW 104857599 (testRev (aM (minusW wbN) (minusW (step wbP))) (plusW (step wbA)) (wcT.2.2.2.2.2.2.2.2.2.2.1 (wcT.1 wbf
       wbm)))))) (sumW (mulW kQ7 (testRev (aM (minusW (step wbw)) (minusW wbw)) (plusW (step wbx)) wcX)) (sumW (mulW 618979464375655876739989503999 (testLT (sM 65536 (minusW wbC)) (aP (plusW wbD) wcI) (((@Rules.log_rules false ((rab)⁻¹⁻¹)).2).1 wcY))) (mulW
       3245235054185838683042556179644415999 (testLT (sM 65536 (minusW (step wbx))) (aP (plusW (step wbR)) wcI) wdc))))) (sumW (sumW (mulW 104857599 (testRev (aM (minusW wbx) (minusW (step wbU))) (plusW (step wbC)) wdg)) (sumW (mulW 1599 (testLT (sM 65536
       (minusW (step wbD))) (aP wcl wcI) (((@Rules.log_rules false ((rab)⁻¹⁻¹ * (√raa * raa ^ 2 * rac))).2).1 (wdi.1 wcY (wdj.2.2.2.2.1 (@chainWW waJ (raa ^ 2 * max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) (wcQ.1 ((@Rules.powEvenRules (raa) 2 (@Rules.powEven 1)).1)
       (wcD.1 wcE.1)) wde) ((@Rules.nat_rules count9).1)))))) (mulW 104857599 (testRev (aM (minusW wbC) (minusW (step wby))) (plusW (step wbD)) wdm)))) (sumW (mulW kQ4 (testLT (minusW (step wbT)) (aP (plusW (step wbN)) (sP 1 wce)) (@Rules.compareLt false false
       false 0 1 1 war waS (endLT (plusW wdo) (sM 2 (minusW (start wdn))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wdo)) (sP 100 (plusW (start wdn))) wbW.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wdn)) (plusW wdo) waS)))
       rfl)))) (sumW (mulW kQ7 (testLT (sM kQ2 (minusW wbU)) (plusW wbQ) wdF)) (mulW 74 (testLT (sM 32 (minusW wbF)) wbI (@RealTerm.notLe (raa ^ 43 * (rad * rae)) wdG (@revLe (@RealTerm.le (raa ^ 43 * (rad * rae)) wdG) wac (@RealTerm.add wdH (@RealTerm.scale 5
       war)) (@Rules.compareLe false false false 0 5 (raa ^ 43 * (rad * rae)) (Rules.L false (20 * (rab)⁻¹⁻¹) * (rad * rae)) wbp) (endLT (aP (plusW wdV) (sP 5 wdW)) (minusW wdM) kQ9 (sumW (sumW (sumW (sumW (mulW 99 (testLE (sM 256 (minusW wdL)) (sP 595 wdW)
       wdX.2)) (mulW 174426246711325794727486911550509389 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up
       kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 1)))))))))))))))))))))))) wdK)) (plusW wdY) waS))) (sumW (mulW 94556741698642 (testLT (sM 100 (minusW
       (step wdT))) (sP 70 (plusW wdY)) wbW.2)) (sumW (mulW 25599 (testEq (minusW (step wdL)) (minusW (step wdU)) wbZ.1)) (mulW 25599 (testRev (nM (plusW wdO)) (plusW (step wdU)) wcb.1))))) (sumW (sumW (mulW kQ9 (testEq (minusW wdP) (plusW (step wdV))
       (@Rules.compareEq false (rac) (rad * rae) wcu))) (sumW (mulW 25599 (testEq (minusW wdO) (plusW wdU) wcd)) (mulW 9455665781196799 (testEq (minusW (step wdN)) wdW wcf)))) (sumW (mulW 25599 (testEq (minusW wdN) (aP (sP 2 wdZ) (plusW wdL)) wea)) (sumW (mulW
       kQ9 (testRev (sM 43 (minusW wdR)) (plusW (step wdM)) waI.2.1)) (mulW 25599 (testEq (minusW wdU) (sP 40 (plusW wdR)) wch.2.1)))))) (sumW (sumW (sumW (mulW kQ10 (testEq (sM 2 (minusW (step wdS))) (plusW (step wdR)) wck)) (sumW (mulW kQ9 (testRev (minusW
       wdV) (plusW (start wdK)) (@Rules.compareEq false (Rules.L false (20 * (rab)⁻¹⁻¹) * rac) (Rules.L false (20 * (rab)⁻¹⁻¹) * (rad * rae)) wcB))) (mulW kQ11 (testRev (nM wdZ) (plusW (step wdO)) wcC)))) (sumW (mulW kQ10 (testEq (minusW (step wdR)) (plusW
       wdR) wcG)) (sumW (mulW kQ11 (testRev (minusW (step wdQ)) (plusW (step wdP)) wcH)) (mulW kQ11 (testRev (aM (minusW (step wdP)) (minusW (step wdO))) (plusW wdQ) wcX))))) (sumW (sumW (mulW kQ9 (testRev (aM (minusW (step wdM)) (minusW (step wdV))) (plusW
       wdM) web)) (sumW (mulW 144282009599 (testLT (sM 65536 (minusW wdQ)) (aP (plusW (step wdS)) wec) wdc)) (mulW 25599 (testEq (minusW wdT) (aP (plusW (step wdL)) (plusW wdN)) wed)))) (sumW (mulW 25599 (testLT (sM 65536 (minusW wdS)) (aP (plusW wdT) wec)
       (((@Rules.log_rules false wcq).2).1 (@RealTerm.weaken waJ wcq wez)))) (sumW (mulW kQ9 (testEq (minusW (start wdK)) (aP (plusW wdS) (plusW wdP)) (weA.2.2.2.2.2.2.2.2.2.2.1 (weA.1 wez wdl)))) (mulW kQ11 (testLT (sM kQ2 (minusW wdY)) (plusW (step wdQ))
       wdF))))))) rfl))))))))))) rfl)))) (sumW (mulW 60446290980731458680586029 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))))))))))))))) waw)) weD waS)) (mulW 32770 (testLT (sM 100 (minusW (step
       waF))) (sP 70 weD) wbW.2)))) (sumW (mulW 49 (testEq (minusW wax) (minusW weC) wbZ.1)) (sumW (mulW 49 (testRev (nM (plusW (step waA))) (plusW weC) wcb.1)) (mulW 49 (testEq (minusW (step waA)) (plusW (step weB)) wcd))))) (sumW (sumW (mulW 3276799 (testEq
       (minusW waA) waG wcf)) (sumW (mulW 49 (testRev (sM 43 (minusW waE)) (plusW (step waz)) waI.2.1)) (mulW 49 (testEq (minusW way) (sP 2 (plusW waE)) wcg.2.1)))) (sumW (mulW 49 (testEq (minusW (step weB)) (sP 40 (plusW waE)) wch.2.1)) (sumW (mulW 49 (testEq
       (sM 2 (minusW (step waE))) (plusW (step waD)) wck)) (mulW 49 (testEq (minusW weB) (plusW (step way)) wcv)))))) (sumW (sumW (sumW (mulW 49 (testEq (minusW waC) (plusW (start waw)) wcz)) (sumW (mulW 3276799 (testRev (nM (plusW waA)) (plusW waB) wcC))
       (mulW 49 (testEq (minusW waF) weE wcF)))) (sumW (mulW 49 (testEq (minusW (step waD)) (plusW waE) wcG)) (sumW (mulW 3276799 (testRev (minusW waD) (plusW (step waB)) wcH)) (mulW 49 (testEq (minusW (start waw)) (aP (plusW way) (plusW waF)) wcS))))) (sumW
       (sumW (mulW 3276799 (testRev (aM (minusW (step waB)) (minusW waB)) (plusW (step waC)) wcX)) (sumW (mulW 49 (testRev (aM (minusW (step waz)) (minusW weF)) (plusW (step wax)) web)) (mulW 49 (testLT (sM 65536 (minusW (step waC))) (aP weE (sP 1048576 weD))
       wdc)))) (sumW (mulW 49 (testEq (minusW (step way)) (aP (plusW waC) (plusW weF)) wdg)) (sumW (mulW 49 (testEq (minusW waz) (aP (plusW wax) (plusW weB)) wdm)) (mulW 3276799 (testLT (sM kQ2 (minusW (step weC))) (plusW waD) wdF))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

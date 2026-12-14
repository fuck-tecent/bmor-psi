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
-- Arithmetic certificate for ratioBound. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 19342813113834066796347596
private abbrev kQ1 : ℕ := 2322953949492580129439752
private abbrev kQ2 : ℕ := 18446744073709551616
private abbrev kQ3 : ℕ := 580738487373145032359936
private abbrev kQ4 : ℕ := 72592310921643129044992
private abbrev kQ5 : ℕ := 1107670759912767488
private abbrev kQ6 : ℕ := 20899448300240896
private abbrev kQ7 : ℕ := 318900273152

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_ratioBound
    (z : ℕ)
    (m : ℕ)
    (evt237 : Asym.Wide true (@Asym.costOf 1048576 1) 3 (rc z))
    (evt330 : Asym.Wide true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 (rc m))
    (evt525 : Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 25 1))) 3 (rc z))
    (evt1513 : Asym.Wide true (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 25 1)))) 3 (rc m)) :
    0 < (z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m) * (z ^ 4 * (m * 2 ^ m) * (8 * z ^ 53 + 1)) ∧ (rc ((z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m) * (z ^ 4 * (m * 2 ^ m) * (8 * z ^ 53 + 1)))) * (rc z) ^ 5 ≤ 100 * (rc (z ^ 53 * (z ^ 53 * (m * 2 ^ m)) * 2 ^ m)) := by
  exact (
    let count0 : ℕ := z ^ 40 * 2 ^ m + z ^ 44 * 2 ^ m;
    let count1 : ℕ := z ^ 53 * (z ^ 53 * (m * 2 ^ m)) * 2 ^ m;
    let count2 : ℕ := z ^ 53 * (z ^ 53 * (m * 2 ^ m));
    let count3 : ℕ := z ^ 4 * (m * 2 ^ m) * (8 * z ^ 53 + 1);
    let count6 : ℕ := 8 * z ^ 53;
    let count7 : ℕ := z ^ 44 * 2 ^ m;
    let count8 : ℕ := z ^ 40 * 2 ^ m;
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc 2);
    let rac := (rc (2 ^ m));
    let rad := (rc (z ^ 53));
    let rae := (rc m);
    let raf := (rc (z ^ 53 * count9));
    let rag := (rc count0);
    let rah := (rc (z ^ 4));
    let rai := (rc count9);
    let raj := (rc (z ^ 40));
    let rak := (rc count3);
    let ral := (rc (z ^ 44));
    let ram := (rc (8 * z ^ 53 + 1));
    let ran := (rc (z ^ 4 * count9));
    let rao := (rc count6);
    let rap := (rc 1);
    let raq := (rc 8);
    let waa := stack (rag * (ran * ram)) (@Pack.Slots.nil 4);
    let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
    let wac := @RealTerm.zero;
    let wad := @Rules.nat_mul (z ^ 4 * count9) (8 * z ^ 53 + 1);
    let wae := @Rules.nat_mul count0 count3;
    let waf := @Pack.Slots.nil 12;
    let wag := stack ((rc count7)) (stack ((rc count8)) (stack (rag) waf));
    let wah := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wag;
    let wai := step (start wag);
    let waj := Pack.zeroM wah;
    let wak := @Rules.npowTwo (rab) m (Eq.refl rab);
    let wal := @Rules.nat_pow 2 m;
    let wam := @chainSW wac (rab ^ m) (rac) wak.1 (@RealTerm.eqGe (rac) (rab ^ m) wal);
    let wan := (@Rules.npowLit true (raa) 40 rfl).2;
    let wao := @Asym.costOf 1048576 1;
    let wap := @Pack.Slots.nil 4194308;
    let waq := stack wao (stack 1 wap);
    let war := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waq;
    let was := step (start waq);
    let wat := @Rules.one_rule;
    let wau := endLT (Pack.zeroP war) (minusW (start waq)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM war) (plusW was) wat)) (testLE (sM 1048576 (minusW was)) (plusW (start waq)) ((@Asym.costSpecs wao 1048576 1 (@RealTerm.reflex wao)).1))) rfl;
    let wav := @chainWS wac wao (raa) (@RealTerm.weaken wac wao wau) (@Asym.wideHead true wao 3 (raa) (id evt237));
    let waw := @Monomial.Proof.single (rac);
    let wax := @Monomial.Proof.single (raj);
    let way := @Monomial.Proof.right (rac * 1);
    let waz := @Monomial.Proof.left (rac * 1);
    let waA := @Rules.nat_pow z 40;
    let waB := @Rules.nat_mul (z ^ 40) (2 ^ m);
    let waC := @Rules.nat_add count8 count7;
    let waD := @Rules.mul_rules true (ran) (ram);
    let waE := (@Rules.npowLit true (raa) 4 rfl).2;
    let waF := @Rules.nat_pow z 4;
    let waG := @Rules.mul_rules true (rae) (rac);
    let waH := @Asym.costOf 1048576 wao;
    let waI := stack waH (stack wao wap);
    let waJ := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waI;
    let waK := step (start waI);
    let waL := @Rules.nat_mul m (2 ^ m);
    let waM := @RealTerm.eqGe (rai) (rae * rac) waL;
    let waN := @Rules.nat_mul (z ^ 4) count9;
    let waO := stack (ram) (stack (rap) (stack (rao) waf));
    let waP := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waO;
    let waQ := Pack.zeroM waP;
    let waR := step (start waO);
    let waS := (@Rules.nat_rules count6).1;
    let waT := @Rules.Scale.linear (rap) 1 false 1 0 (@Rules.Scale.nat 1);
    let waU := @chainSW wac 1 (rap) wat (@RealTerm.eqGe (rap) 1 waT);
    let waV := @Rules.nat_add count6 1;
    let waW := @Rules.L true (rab ^ m * raa ^ 44);
    let waX := @Rules.L true (rab ^ m);
    let waY := @Rules.L true (raa ^ 44);
    let waZ := @Rules.L true (ral * rac);
    let wba := @Rules.L true (raa);
    let wbb := @Rules.L true wba;
    let wbc := stack waW (stack (@Rules.L true (rab ^ m * raa ^ 40)) (stack waX (stack waY (stack waZ (stack (@Rules.L true (raa ^ 40)) (stack wbb (stack wba (stack (@Rules.L true (raj * rac)) (stack 1 (@Pack.Slots.nil kQ0))))))))));
    let wbd := step (start wbc);
    let wbe := step (step wbd);
    let wbf := step (step wbe);
    let wbg := step (step wbf);
    let wbh := (@Rules.npowLit true (raa) 44 rfl).2;
    let wbi := @Rules.Scale.K true 25 1;
    let wbj := @Asym.costOf 1048576 wbi;
    let wbk := @Asym.envelope wao wbj;
    let wbl := stack wbk (stack 1 wap);
    let wbm := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbl;
    let wbn := step (start wbl);
    let wbo := @RealTerm.reflex wbk;
    let wbp := endLT (Pack.zeroP wbm) (minusW (start wbl)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbm) (plusW wbn) wat)) (testLE (sM 1048576 (minusW wbn)) (plusW (start wbl)) ((@Asym.costSpecs wbk 1048576 1 (@Asym.envelopeLeft wbk wao wbj wbo)).1))) rfl;
    let wbq := @RealTerm.weaken wac wbk wbp;
    let wbr := @chainWS wac wbk (raa) wbq (@Asym.wideHead true wbk 3 (raa) (id evt525));
    let wbs := @Rules.nat_pow z 44;
    let wbt := start (stack (ral * rac) (stack (rag) (stack (raj * rac) (stack ((rc count7)) (stack ((rc count8)) (@Pack.Slots.nil 24))))));
    let wbu := step (step wbt);
    let wbv := step (step wbu);
    let wbw := @RealTerm.scale 2 (ral * rac);
    let wbx := @Rules.L true (rag);
    let wby := @Rules.L true 2;
    let wbz := ((((@Rules.mul_rules true (raa ^ 5) (rag)).2).2).2).2;
    let wbA := @Rules.npowLit true (raa) 5 rfl;
    let wbB := wbA.1 ((@Rules.nat_rules z).1);
    let wbC := @RealTerm.le (raa ^ 5 * rag) wac;
    let wbD := (((((@Rules.mul_rules true (raa ^ 5 * rag) (ran * ram)).2).2).2).2).2;
    let wbE := stack (100 * (rc count1)) (stack ((rc count1)) (@Pack.Slots.nil 404));
    let wbF := Pack.Env.mk 404 (Pack.up 404 (Pack.up 404 1)) wbE;
    let wbG := Pack.zeroP wbF;
    let wbH := minusW (start wbE);
    let wbI := Pack.zeroM wbF;
    let wbJ := step (start wbE);
    let wbK := (@Rules.nat_rules count1).1;
    let wbL := @Rules.Scale.left 100 ((rc count1)) false 100 1 (@Rules.Scale.nat 100);
    let wbM := testRev (sM 100 (minusW wbJ)) (plusW (start wbE)) (@Rules.Scale.linear (100 * (rc count1)) ((rc count1)) false 100 0 wbL);
    let wbN := @Monomial.Proof.single (raa ^ 5);
    let wbO := @Monomial.Proof.single ((rc (count0 * count3)));
    let wbP := @Monomial.Proof.dist (raa ^ 5) ((rc (count0 * count3))) (rag * rak) ((rc (count0 * count3)) * raa ^ 5) (raa ^ 5 * (rag * rak)) (@Monomial.Proof.join (raa ^ 5 * (rc (count0 * count3))) ((rc (count0 * count3)) * raa ^ 5) ((rc (count0 * count3)) *
       (raa ^ 5 * 1)) (@Monomial.Proof.merge (raa ^ 5) ((rc (count0 * count3))) (raa ^ 5 * 1) ((rc (count0 * count3)) * 1) ((rc (count0 * count3)) * (raa ^ 5 * 1)) wbN wbO (@Monomial.Proof.takeR ((rc (count0 * count3))) (raa ^ 5 * 1) 1 (raa ^ 5 * 1)
       (@Monomial.Proof.right (raa ^ 5 * 1)))) (@Monomial.Proof.merge ((rc (count0 * count3))) (raa ^ 5) ((rc (count0 * count3)) * 1) (raa ^ 5 * 1) ((rc (count0 * count3)) * (raa ^ 5 * 1)) wbO wbN (@Monomial.Proof.takeL ((rc (count0 * count3))) 1 (raa ^ 5 * 1)
       (raa ^ 5 * 1) (@Monomial.Proof.left (raa ^ 5 * 1))))) (@Monomial.Proof.rfl' (raa ^ 5 * (rag * rak))) wae;
    let wbQ := @Monomial.Proof.single (rag);
    let wbR := @Monomial.Proof.single (rak);
    let wbS := @Monomial.Proof.takeL (rag) 1 (rak * 1) (rak * 1) (@Monomial.Proof.left (rak * 1));
    let wbT := @Monomial.Proof.dist (raa ^ 5 * rag) (rak) (ran * ram) (raa ^ 5 * (rag * rak)) (raa ^ 5 * rag * (ran * ram)) (@Monomial.Proof.join (raa ^ 5 * rag * rak) (raa ^ 5 * (rag * rak)) (raa ^ 5 * (rag * (rak * 1))) (@Monomial.Proof.merge (raa ^ 5 * rag)
       (rak) (raa ^ 5 * (rag * 1)) (rak * 1) (raa ^ 5 * (rag * (rak * 1))) (@Monomial.Proof.merge (raa ^ 5) (rag) (raa ^ 5 * 1) (rag * 1) (raa ^ 5 * (rag * 1)) wbN wbQ (@Monomial.Proof.takeL (raa ^ 5) 1 (rag * 1) (rag * 1) (@Monomial.Proof.left (rag * 1))))
       wbR (@Monomial.Proof.takeL (raa ^ 5) (rag * 1) (rak * 1) (rag * (rak * 1)) wbS)) (@Monomial.Proof.merge (raa ^ 5) (rag * rak) (raa ^ 5 * 1) (rag * (rak * 1)) (raa ^ 5 * (rag * (rak * 1))) wbN (@Monomial.Proof.merge (rag) (rak) (rag * 1) (rak * 1) (rag *
       (rak * 1)) wbQ wbR wbS) (@Monomial.Proof.takeL (raa ^ 5) 1 (rag * (rak * 1)) (rag * (rak * 1)) (@Monomial.Proof.left (rag * (rak * 1)))))) (@Monomial.Proof.rfl' (raa ^ 5 * rag * (ran * ram))) wad;
    let wbU := @Rules.L true (raa ^ 53 * (rae * rac));
    let wbV := @Rules.L true (raa ^ 53);
    let wbW := @Rules.Scale.K true 5 1;
    let wbX := @Rules.L true ((rc count2) * rac);
    let wbY := @Rules.L true ((rc count1));
    let wbZ := @Rules.L true (rae * rac);
    let wca := @Rules.L true (rab ^ m * raa ^ 53);
    let wcb := @Rules.L true (rab ^ m * raa ^ 53 * (rad * rai));
    let wcc := @Rules.L true (rad * rai);
    let wcd := stack wbU (stack wbV (stack waW (stack waZ (stack (@Rules.L true (raa ^ 5 * rag)) (stack (@Rules.L true (raa ^ 5 * rag * (ran * ram))) (stack (@Rules.L true (ram)) (stack (@Rules.L true (ran)) (stack (@Rules.L true (rae * rab ^ m)) (stack
       (@Rules.L true (ran * ram)) (stack waX (stack (@Rules.L true (rad)) (stack (@Rules.L true (raa ^ 5 * (rag * rak))) (stack wbx (stack wbW (stack wbi (stack wbX (stack (@Rules.Scale.K true 2 1) (stack (@Rules.Scale.K true 8 1) (stack (@Rules.Scale.K true
       100 1) (stack (@Rules.L true (raq * rad)) (stack (@Rules.L true (raa ^ 5)) (stack (@Rules.L true (rao)) (stack (@Rules.L true ((rc (count0 * count3)) * raa ^ 5)) (stack wbY (stack (@Rules.L true (100 * (rc count1))) (stack (@Rules.L true (raa ^ 4))
       (stack wbZ (stack wca (stack wcb (stack waY (stack (@Rules.L true (rae * rab ^ m * raa ^ 4)) (stack wba (stack (@Rules.L true (rah * rai)) (stack wby (stack wcc (stack 1 (@Pack.Slots.nil 49808)))))))))))))))))))))))))))))))))))));
    let wce := step (start wcd);
    let wcf := step (step wce);
    let wcg := step (step wcf);
    let wch := step (step wcg);
    let wci := step (step wch);
    let wcj := step (step wci);
    let wck := step (step wcj);
    let wcl := step (step wck);
    let wcm := step (step wcl);
    let wcn := step (step wcm);
    let wco := step (step wcn);
    let wcp := step (step wco);
    let wcq := step (step wcp);
    let wcr := step (step wcq);
    let wcs := step (step wcr);
    let wct := step (step wcs);
    let wcu := step (step wct);
    let wcv := plusW (step wcu);
    let wcw := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
    let wcx := step (step wcu);
    let wcy := @Rules.Scale.linear wby 1 false 1 0 @Rules.Scale.logTwo;
    let wcz := @Rules.compareEq true ((rc count1)) ((rc count2) * rac) (@Rules.nat_mul count2 (2 ^ m));
    let wcA := plusW (step wct);
    let wcB := @Rules.nat_pow z 53;
    let wcC := (@Rules.npowLit true (raa) 53 rfl).2;
    let wcD := @Rules.nat_mul 8 (z ^ 53);
    let wcE := @Monomial.Proof.single (rab ^ m);
    let wcF := @Monomial.Proof.single (ral);
    let wcG := @Rules.compareEq true (ral * rac) (rab ^ m * raa ^ 44) (@eqComp (ral * rac) (ral * rab ^ m) (rab ^ m * raa ^ 44) (@eqFlip (ral * rab ^ m) (ral * rac) (@eqFlip (ral * rac) (ral * rab ^ m) (@Monomial.Proof.dist (ral) (rac) (rab ^ m) (ral * rac)
       (ral * rab ^ m) (@Monomial.Proof.rfl' (ral * rac)) (@Monomial.Proof.rfl' (ral * rab ^ m)) wal))) (@Monomial.Proof.dist (rab ^ m) (ral) (raa ^ 44) (ral * rab ^ m) (rab ^ m * raa ^ 44) (@Monomial.Proof.join (rab ^ m * ral) (ral * rab ^ m) (rab ^ m * (ral
       * 1)) (@Monomial.Proof.merge (rab ^ m) (ral) (rab ^ m * 1) (ral * 1) (rab ^ m * (ral * 1)) wcE wcF (@Monomial.Proof.takeL (rab ^ m) 1 (ral * 1) (ral * 1) (@Monomial.Proof.left (ral * 1)))) (@Monomial.Proof.merge (ral) (rab ^ m) (ral * 1) (rab ^ m * 1)
       (rab ^ m * (ral * 1)) wcF wcE (@Monomial.Proof.takeR (rab ^ m) (ral * 1) 1 (ral * 1) (@Monomial.Proof.right (ral * 1))))) (@Monomial.Proof.rfl' (rab ^ m * raa ^ 44)) wbs));
    let wcH := @Monomial.Proof.single (rai);
    let wcI := @Monomial.Proof.single (rad);
    let wcJ := @Monomial.Proof.right (rai * 1);
    let wcK := @Monomial.Proof.left (rai * 1);
    let wcL := @Monomial.Proof.single (raa ^ 53);
    let wcM := @Rules.compareEq true (rad * rai) (raa ^ 53 * (rae * rac)) (@eqComp (rad * rai) (rai * raa ^ 53) (raa ^ 53 * (rae * rac)) (@eqFlip (rai * raa ^ 53) (rad * rai) (@eqFlip (rad * rai) (rai * raa ^ 53) (@Monomial.Proof.dist (rai) (rad) (raa ^ 53)
       (rad * rai) (rai * raa ^ 53) (@Monomial.Proof.join (rai * rad) (rad * rai) (rad * (rai * 1)) (@Monomial.Proof.merge (rai) (rad) (rai * 1) (rad * 1) (rad * (rai * 1)) wcH wcI (@Monomial.Proof.takeR (rad) (rai * 1) 1 (rai * 1) wcJ)) (@Monomial.Proof.merge
       (rad) (rai) (rad * 1) (rai * 1) (rad * (rai * 1)) wcI wcH (@Monomial.Proof.takeL (rad) 1 (rai * 1) (rai * 1) wcK))) (@Monomial.Proof.rfl' (rai * raa ^ 53)) wcB))) (@Monomial.Proof.dist (raa ^ 53) (rai) (rae * rac) (rai * raa ^ 53) (raa ^ 53 * (rae *
       rac)) (@Monomial.Proof.join (raa ^ 53 * rai) (rai * raa ^ 53) (raa ^ 53 * (rai * 1)) (@Monomial.Proof.merge (raa ^ 53) (rai) (raa ^ 53 * 1) (rai * 1) (raa ^ 53 * (rai * 1)) wcL wcH (@Monomial.Proof.takeL (raa ^ 53) 1 (rai * 1) (rai * 1) wcK))
       (@Monomial.Proof.merge (rai) (raa ^ 53) (rai * 1) (raa ^ 53 * 1) (raa ^ 53 * (rai * 1)) wcH wcL (@Monomial.Proof.takeR (raa ^ 53) (rai * 1) 1 (rai * 1) wcJ))) (@Monomial.Proof.rfl' (raa ^ 53 * (rae * rac))) waL));
    let wcN := @Monomial.Proof.single (rae);
    let wcO := @Monomial.Proof.single (rah);
    let wcP := @Monomial.Proof.left (rah * 1);
    let wcQ := @Monomial.Proof.merge (rae) (rah) (rae * 1) (rah * 1) (rae * (rah * 1)) wcN wcO (@Monomial.Proof.takeL (rae) 1 (rah * 1) (rah * 1) wcP);
    let wcR := @Monomial.Proof.right (rah * 1);
    let wcS := @Monomial.Proof.takeR (rac) (rah * 1) 1 (rah * 1) wcR;
    let wcT := @Monomial.Proof.single ((rc count2));
    let wcU := @Monomial.Proof.single (raf);
    let wcV := @Monomial.Proof.left (raf * 1);
    let wcW := @Monomial.Proof.merge (rad) (raf) (rad * 1) (raf * 1) (rad * (raf * 1)) wcI wcU (@Monomial.Proof.takeL (rad) 1 (raf * 1) (raf * 1) wcV);
    let wcX := @Monomial.Proof.right (rad * (raf * 1));
    let wcY := @Monomial.Proof.merge (rab ^ m) (raf) (rab ^ m * 1) (raf * 1) (rab ^ m * (raf * 1)) wcE wcU (@Monomial.Proof.takeL (rab ^ m) 1 (raf * 1) (raf * 1) wcV);
    let wcZ := @Monomial.Proof.left (raa ^ 53 * 1);
    let wda := @Rules.compareEq true ((rc count2) * rac) (rab ^ m * raa ^ 53 * (rad * rai)) (@eqComp ((rc count2) * rac) (rab ^ m * raf * raa ^ 53) (rab ^ m * raa ^ 53 * (rad * rai)) (@eqFlip (rab ^ m * raf * raa ^ 53) ((rc count2) * rac) (@eqFlip ((rc count2)
       * rac) (rab ^ m * raf * raa ^ 53) (@eqComp ((rc count2) * rac) (rad * raf * rab ^ m) (rab ^ m * raf * raa ^ 53) (@eqFlip (rad * raf * rab ^ m) ((rc count2) * rac) (@eqFlip ((rc count2) * rac) (rad * raf * rab ^ m) (@eqComp ((rc count2) * rac) (rac *
       (rad * raf)) (rad * raf * rab ^ m) (@eqFlip (rac * (rad * raf)) ((rc count2) * rac) (@eqFlip ((rc count2) * rac) (rac * (rad * raf)) (@Monomial.Proof.dist (rac) ((rc count2)) (rad * raf) ((rc count2) * rac) (rac * (rad * raf)) (@Monomial.Proof.join (rac
       * (rc count2)) ((rc count2) * rac) ((rc count2) * (rac * 1)) (@Monomial.Proof.merge (rac) ((rc count2)) (rac * 1) ((rc count2) * 1) ((rc count2) * (rac * 1)) waw wcT (@Monomial.Proof.takeR ((rc count2)) (rac * 1) 1 (rac * 1) way)) (@Monomial.Proof.merge
       ((rc count2)) (rac) ((rc count2) * 1) (rac * 1) ((rc count2) * (rac * 1)) wcT waw (@Monomial.Proof.takeL ((rc count2)) 1 (rac * 1) (rac * 1) waz))) (@Monomial.Proof.rfl' (rac * (rad * raf))) (@Rules.nat_mul (z ^ 53) (z ^ 53 * count9)))))
       (@Monomial.Proof.dist (rad * raf) (rac) (rab ^ m) (rac * (rad * raf)) (rad * raf * rab ^ m) (@Monomial.Proof.join (rad * raf * rac) (rac * (rad * raf)) (rac * (rad * (raf * 1))) (@Monomial.Proof.merge (rad * raf) (rac) (rad * (raf * 1)) (rac * 1) (rac *
       (rad * (raf * 1))) wcW waw (@Monomial.Proof.takeR (rac) (rad * (raf * 1)) 1 (rad * (raf * 1)) wcX)) (@Monomial.Proof.merge (rac) (rad * raf) (rac * 1) (rad * (raf * 1)) (rac * (rad * (raf * 1))) waw wcW (@Monomial.Proof.takeL (rac) 1 (rad * (raf * 1))
       (rad * (raf * 1)) (@Monomial.Proof.left (rad * (raf * 1)))))) (@Monomial.Proof.rfl' (rad * raf * rab ^ m)) wal)))) (@Monomial.Proof.dist (rab ^ m * raf) (rad) (raa ^ 53) (rad * raf * rab ^ m) (rab ^ m * raf * raa ^ 53) (@Monomial.Proof.join (rab ^ m *
       raf * rad) (rad * raf * rab ^ m) (rab ^ m * (rad * (raf * 1))) (@Monomial.Proof.merge (rab ^ m * raf) (rad) (rab ^ m * (raf * 1)) (rad * 1) (rab ^ m * (rad * (raf * 1))) wcY wcI (@Monomial.Proof.takeL (rab ^ m) (raf * 1) (rad * 1) (rad * (raf * 1))
       (@Monomial.Proof.takeR (rad) (raf * 1) 1 (raf * 1) (@Monomial.Proof.right (raf * 1))))) (@Monomial.Proof.merge (rad * raf) (rab ^ m) (rad * (raf * 1)) (rab ^ m * 1) (rab ^ m * (rad * (raf * 1))) wcW wcE (@Monomial.Proof.takeR (rab ^ m) (rad * (raf * 1))
       1 (rad * (raf * 1)) wcX))) (@Monomial.Proof.rfl' (rab ^ m * raf * raa ^ 53)) wcB)))) (@Monomial.Proof.dist (rab ^ m * raa ^ 53) (raf) (rad * rai) (rab ^ m * raf * raa ^ 53) (rab ^ m * raa ^ 53 * (rad * rai)) (@Monomial.Proof.join (rab ^ m * raa ^ 53 *
       raf) (rab ^ m * raf * raa ^ 53) (rab ^ m * (raf * (raa ^ 53 * 1))) (@Monomial.Proof.merge (rab ^ m * raa ^ 53) (raf) (rab ^ m * (raa ^ 53 * 1)) (raf * 1) (rab ^ m * (raf * (raa ^ 53 * 1))) (@Monomial.Proof.merge (rab ^ m) (raa ^ 53) (rab ^ m * 1) (raa ^
       53 * 1) (rab ^ m * (raa ^ 53 * 1)) wcE wcL (@Monomial.Proof.takeL (rab ^ m) 1 (raa ^ 53 * 1) (raa ^ 53 * 1) wcZ)) wcU (@Monomial.Proof.takeL (rab ^ m) (raa ^ 53 * 1) (raf * 1) (raf * (raa ^ 53 * 1)) (@Monomial.Proof.takeR (raf) (raa ^ 53 * 1) 1 (raa ^
       53 * 1) (@Monomial.Proof.right (raa ^ 53 * 1))))) (@Monomial.Proof.merge (rab ^ m * raf) (raa ^ 53) (rab ^ m * (raf * 1)) (raa ^ 53 * 1) (rab ^ m * (raf * (raa ^ 53 * 1))) wcY wcL (@Monomial.Proof.takeL (rab ^ m) (raf * 1) (raa ^ 53 * 1) (raf * (raa ^
       53 * 1)) (@Monomial.Proof.takeL (raf) 1 (raa ^ 53 * 1) (raa ^ 53 * 1) wcZ)))) (@Monomial.Proof.rfl' (rab ^ m * raa ^ 53 * (rad * rai))) (@Rules.nat_mul (z ^ 53) count9)));
    let wdb := @Rules.Scale.Kpower true 25 2 5 rfl;
    let wdc := @Rules.mul_rules true (rab ^ m) (raa ^ 53);
    let wdd := wdc.1 wak.1 (wcC.1 wbr);
    let wde := wdc.2.2.2.2.2.2.2.2.2.2.1 wdd;
    let wdf := @Rules.mul_rules true (rab ^ m) (raa ^ 44);
    let wdg := wdf.2.2.2.2.2.2.2.2.2.2.1 (wdf.1 wak.1 (wbh.1 wbr));
    let wdh := @Rules.mul_rules true (raa ^ 53) (rae * rac);
    let wdi := @Asym.costOf 1048576 wbk;
    let wdj := stack wdi (stack wbk wap);
    let wdk := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wdj;
    let wdl := step (start wdj);
    let wdm := @RealTerm.weaken wac wdi (endLT (Pack.zeroP wdk) (minusW (start wdj)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wdk) (plusW wdl) wbp)) (testLE (sM 1048576 (minusW wdl)) (plusW (start wdj)) ((@Asym.costSpecs wdi 1048576 wbk (@RealTerm.reflex
       wdi)).1))) rfl);
    let wdn := @chainWS wac wdi (rae) wdm (@Asym.wideHead true wdi 3 (rae) (id evt1513));
    let wdo := waG.1 wdn wam;
    let wdp := wdh.2.2.2.2.2.2.2.2.2.2.1 (wdh.1 (wcC.1 wbr) wdo);
    let wdq := @Rules.mul_rules true (rae * rab ^ m) (raa ^ 4);
    let wdr := @Rules.Scale.left (raq) (rad) false 8 1 (@Rules.Scale.nat 8);
    let wds := @RealTerm.eqGe (rad) (raa ^ 53) wcB;
    let wdt := @chainSW wac (raa ^ 53) (rad) (wcC.1 wbr) wds;
    let wdu := @Rules.mul_rules true (rab ^ m * raa ^ 53) (rad * rai);
    let wdv := wdu.2.2.2.2.2.2.2.2.2.2.1 (wdu.1 wdd ((@Rules.mul_rules true (rad) (rai)).1 wdt (@chainSW wac (rae * rac) (rai) wdo waM)));
    let wdw := @RealTerm.le ((rc count1)) wac;
    let wdx := stack wca (stack wcb (stack wcc waf));
    let wdy := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdx;
    let wdz := step (start wdx);
    let wdA := Pack.zeroM wdy;
    let wdB := stack wbV (stack wca (stack waX waf));
    let wdC := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdB;
    let wdD := step (start wdB);
    let wdE := Pack.zeroM wdC;
    let wdF := @RealTerm.eqGe waX (rae) wak.2;
    let wdG := stack wbV (stack wba (@Pack.Slots.nil 216));
    let wdH := Pack.Env.mk 216 (Pack.up 216 (Pack.up 216 1)) wdG;
    let wdI := step (start wdG);
    let wdJ := @Asym.wideTail true wbk 2 (raa) (id evt525);
    let wdK := @chainWS wac wbk wba wbq (@Asym.wideHead true wbk 2 wba wdJ);
    let wdL := endLT (Pack.zeroP wdH) (minusW (start wdG)) 0 (sumW (mulW 52 (testLT (Pack.zeroM wdH) (plusW wdI) wdK)) (testRev (sM 53 (minusW wdI)) (plusW (start wdG)) wcC.2.1)) rfl;
    let wdM := stack wbV (stack wbU (stack wbZ waf));
    let wdN := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdM;
    let wdO := step (start wdM);
    let wdP := Pack.zeroM wdN;
    let wdQ := @Rules.L true (rae);
    let wdR := @Rules.L true (rac);
    let wdS := stack wdQ (stack wbZ (stack wdR waf));
    let wdT := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdS;
    let wdU := step (start wdS);
    let wdV := Pack.zeroM wdT;
    let wdW := @RealTerm.notLe ((rc count1)) wac (@revEq wdw wbY wac (@skipGuard wdw (@RealTerm.le wac ((rc count1))) (@RealTerm.eq wbY wac) ((@Rules.log_rules true ((rc count1))).1) wbK) (@chainSW wac wbX wbY (@chainSW wac wcb wbX (endLT (Pack.zeroP wdy)
       (minusW wdz) 0 (sumW (testLT wdA (plusW (start wdx)) (endLT (Pack.zeroP wdC) (minusW wdD) 0 (sumW (testLT wdE (plusW (step wdD)) (@chainSW wac (rae) waX wdn wdF)) (sumW (testLE wdE (plusW (start wdB)) (@RealTerm.weaken wac wbV wdL)) (testRev (aM (minusW
       (step wdD)) (minusW (start wdB))) (plusW wdD) wde))) rfl)) (sumW (testLE wdA (plusW (step wdz)) (@RealTerm.weaken wac wcc (@chainSW wac wbU wcc (endLT (Pack.zeroP wdN) (minusW wdO) 0 (sumW (testLT wdP (plusW (start wdM)) wdL) (sumW (testLE wdP (plusW
       (step wdO)) (@RealTerm.weaken wac wbZ (endLT (Pack.zeroP wdT) (minusW wdU) 0 (sumW (testLT wdV (plusW (start wdS)) (@chainWS wac wdi wdQ wdm (@Asym.wideHead true wdi 2 wdQ (@Asym.wideTail true wdi 2 (rae) (id evt1513))))) (sumW (testLE wdV (plusW (step
       wdU)) (@chainWW wac waX wdR (@chainWW wac (rae) waX ((@Rules.nat_rules m).1) wdF) (@RealTerm.eqGe wdR waX (@Rules.compareEq true (rac) (rab ^ m) wal)))) (testRev (aM (minusW (start wdS)) (minusW (step wdU))) (plusW wdU) (waG.2.2.2.2.2.2.2.2.2.2.1
       wdo)))) rfl))) (testRev (aM (minusW (start wdM)) (minusW (step wdO))) (plusW wdO) wdp))) rfl) (@RealTerm.eqGe wcc wbU wcM)))) (testRev (aM (minusW (start wdx)) (minusW (step wdz))) (plusW wdz) wdv))) rfl) (@RealTerm.eqGe wbX wcb wda)) (@RealTerm.eqGe
       wbY wbX wcz)));
    let wdX := stack (rap) (stack (rao) (stack (ram) waf));
    let wdY := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdX;
    let wdZ := step (start wdX);
    let wea := Pack.zeroM wdY;
    let web := start (stack (rap) (stack (rao) (stack (ram) (@Pack.Slots.nil 16))));
    let wec := step (step web);
    let wed := plusW (step web);
    let wee := stack (rap) (stack (rao) (stack 1 (@Pack.Slots.nil kQ1)));
    let wef := step (start wee);
    let weg := plusW (step wef);
    let weh := start (stack (raq * rad) (stack (rad) (stack 1 (@Pack.Slots.nil 2322953949492580129439780))));
    let wei := step (step weh);
    let wej := start (stack wbV (stack (raa ^ 53) (stack 1 (@Pack.Slots.nil 290369243686572520636420))));
    let wek := step (step wej);
    let wel := start (stack wbV (stack wba (stack 1 (@Pack.Slots.nil 4430683039651070168))));
    let wem := step (step wel);
    let wen := start (stack wbb (stack wba (stack 1 (@Pack.Slots.nil 83597793205420036))));
    let weo := step (step wen);
    let wep := @Rules.L true wbb;
    let weq := start (stack wep (stack wbb (stack 1 (@Pack.Slots.nil 1275605549060))));
    let wer := step (step weq);
    let wes := start (stack wbi (stack wbk (stack 1 (@Pack.Slots.nil 1514144000))));
    let wet := step (step wes);
    let weu := start (stack wbW (stack wbi (stack 1 (@Pack.Slots.nil 3912))));
    let wev := step (step weu);
    let wew := start (stack wbW (stack wby (stack 1 (@Pack.Slots.nil 5776))));
    let wex := step (step wew);
    let wey := @Asym.wideTail true wbk 1 wba wdJ;
    let wez := @chainWS (@RealTerm.scale 4866048 1) wbk wep (endLE (sP 4866048 (plusW wet)) (minusW (step wes)) 63 (sumW (mulW 1048575 (testLE (sM 297 (minusW wet)) (sP 64 (plusW wes)) (endLE (sP 297 (plusW wev)) (sM 64 (minusW (step weu))) 1 (sumW (mulW 1
       (testLE (sM 297 (minusW wev)) (sP 128 (plusW weu)) (endLE (sP 297 (plusW wex)) (sM 128 (minusW wew)) 1 (sumW (mulW 593 (testLE (minusW wex) (plusW (step wew)) (@RealTerm.eqGe wby 1 wcy))) (testLE (sM 594 (minusW (step wew))) (sP 256 (plusW wew)) wcw))
       rfl))) (mulW 127 (testRev (sM 2 (minusW weu)) (plusW (step weu)) wdb))) rfl))) (mulW 63 (testLE (sM 1048576 (minusW wes)) (plusW (step wes)) ((@Asym.costSpecs wbk 1048576 wbi (@Asym.envelopeRight wbk wao wbj wbo)).1)))) rfl) (@Asym.wideHead true wbk 0
       wep (@Asym.wideTail true wbk 0 wbb wey));
    let weA := @chainWS wac wbk wbb wbq (@Asym.wideHead true wbk 1 wbb wey);
    let weB := ((@Rules.log_rules true wba).2).1 (@RealTerm.weaken wac wba wdK);
    let weC := step (step wbg);
    let weD := @Rules.mul_rules true (rab ^ m) (raa ^ 40);
    let weE := @RealTerm.scale kQ2 1;
    let weF := @Rules.L true 1;
    let weG := stack wep (stack wby (stack weF (stack 1 (@Pack.Slots.nil 19464456))));
    let weH := step (start weG);
    let weI := Pack.Env.mk 19464456 (Pack.up 19464456 (Pack.up 19464456 (Pack.up 19464456 (Pack.up 19464456 1)))) weG;
    let weJ := step (step weH);
    And.intro (Classical.byContradiction (fun hB384 => endW (sumW (testLE (minusW (start waa)) (Pack.zeroP wab) (@chainWW (rag * (ran * ram)) (rag * rak) wac (@RealTerm.eqGe (rag * rak) (rag * (ran * ram)) (@Monomial.Proof.dist (rag) (rak) (ran * ram) (rag *
       rak) (rag * (ran * ram)) (@Monomial.Proof.rfl' (rag * rak)) (@Monomial.Proof.rfl' (rag * (ran * ram))) wad)) (@chainWW (rag * rak) ((rc (count0 * count3))) wac (@RealTerm.eqGe ((rc (count0 * count3))) (rag * rak) wae) (@chainWW ((rc (count0 * count3)))
       ((rc 0)) wac (@Asym.natNLt 0 (count0 * count3) hB384) (@RealTerm.eqLe ((rc 0)) wac (@Rules.Scale.zeroLinear ((rc 0)) 1 false 1 (@Rules.Scale.nat 0))))))) (testLT (Pack.zeroM wab) (plusW (start waa)) ((@Rules.mul_rules true (rag) (ran * ram)).1 (endLT
       (Pack.zeroP wah) (minusW (step wai)) 0 (sumW (testLT waj (plusW wai) (@chainSW wac (raj * rac) ((rc count8)) (@chainSW wac (rac * raa ^ 40) (raj * rac) ((@Rules.mul_rules true (rac) (raa ^ 40)).1 wam (wan.1 wav)) (@RealTerm.eqGe (raj * rac) (rac * raa ^
       40) (@Monomial.Proof.dist (rac) (raj) (raa ^ 40) (raj * rac) (rac * raa ^ 40) (@Monomial.Proof.join (rac * raj) (raj * rac) (raj * (rac * 1)) (@Monomial.Proof.merge (rac) (raj) (rac * 1) (raj * 1) (raj * (rac * 1)) waw wax (@Monomial.Proof.takeR (raj)
       (rac * 1) 1 (rac * 1) way)) (@Monomial.Proof.merge (raj) (rac) (raj * 1) (rac * 1) (raj * (rac * 1)) wax waw (@Monomial.Proof.takeL (raj) 1 (rac * 1) (rac * 1) waz))) (@Monomial.Proof.rfl' (rac * raa ^ 40)) waA))) (@RealTerm.eqGe ((rc count8)) (raj *
       rac) waB))) (sumW (testLE waj (plusW (start wag)) ((@Rules.nat_rules count7).1)) (testRev (aM (minusW wai) (minusW (start wag))) (plusW (step wai)) waC))) rfl) (waD.1 (@chainSW wac (rah * rai) (ran) ((@Rules.mul_rules true (rah) (rai)).1 (@chainSW wac
       (raa ^ 4) (rah) (waE.1 wav) (@RealTerm.eqGe (rah) (raa ^ 4) waF)) (@chainSW wac (rae * rac) (rai) (waG.1 (@chainWS wac waH (rae) (@RealTerm.weaken wac waH (endLT (Pack.zeroP waJ) (minusW (start waI)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waJ) (plusW
       waK) wau)) (testLE (sM 1048576 (minusW waK)) (plusW (start waI)) ((@Asym.costSpecs waH 1048576 wao (@RealTerm.reflex waH)).1))) rfl)) (@Asym.wideHead true waH 3 (rae) (id evt330))) wam) waM)) (@RealTerm.eqGe (ran) (rah * rai) waN)) (endLT (Pack.zeroP
       waP) (minusW (start waO)) 0 (sumW (testLE waQ (plusW (step waR)) waS) (sumW (testLT waQ (plusW waR) waU) (testRev (aM (minusW (step waR)) (minusW waR)) (plusW (start waO)) waV))) rfl))))) rfl)) (Classical.byContradiction (fun hB2497 =>
    let weK := @Asym.realNLe ((rc (count0 * count3)) * raa ^ 5) (100 * (rc count1)) hB2497;
    let weL := @chainSW wac (raa ^ 5 * (rag * rak)) (raa ^ 5 * rag * (ran * ram)) (@chainSW wac ((rc (count0 * count3)) * raa ^ 5) (raa ^ 5 * (rag * rak)) (@chainWS wac (100 * (rc count1)) ((rc (count0 * count3)) * raa ^ 5) (endLE wbG wbH 0 (sumW (mulW 99
       (testLE wbI (plusW wbJ) wbK)) wbM) rfl) weK) (@RealTerm.eqLe ((rc (count0 * count3)) * raa ^ 5) (raa ^ 5 * (rag * rak)) wbP)) (@RealTerm.eqLe (raa ^ 5 * (rag * rak)) (raa ^ 5 * rag * (ran * ram)) wbT);
    let weM := @RealTerm.notLe (raa ^ 5 * rag) wac (@revLe wbC (raa ^ 5 * rag * (ran * ram)) wac (@skipGuard wbC (@RealTerm.le wac (ran * ram)) (@RealTerm.le (raa ^ 5 * rag * (ran * ram)) wac) wbD.2.1 (@chainWW wac (rak) (ran * ram) ((@Rules.nat_rules
       count3).1) (@RealTerm.eqLe (rak) (ran * ram) wad))) weL);
    endW (sumW (sumW (sumW (testLE (minusW (step wbe)) (plusW (step wbg)) (@Rules.compareLe true false false 0 0 (ral * rac) (raj * rac) ((@Rules.mul_rules true (ral) (rac)).1 (@chainSW wac (raa ^ 44) (ral) (wbh.1 wbr) (@RealTerm.eqGe (ral) (raa ^ 44) wbs))
       wam) (endLE (plusW wbt) (minusW wbu) 0 (sumW (sumW (testEq (minusW (step wbt)) (aP (plusW wbv) (plusW (step wbu))) waC) (testEq (minusW wbv) (plusW wbu) waB)) (sumW (testEq (minusW (step wbu)) (plusW wbt) (@Rules.nat_mul (z ^ 44) (2 ^ m))) (testLT (sM 2
       (minusW wbt)) (plusW (step wbt)) (@RealTerm.notLe (rag) wbw (@revLe (@RealTerm.le (rag) wbw) wbx (@RealTerm.add waZ (@RealTerm.scale 1 wby)) (@Rules.compareLe true false false 0 1 (rag) (ral * rac) (@RealTerm.notLe (rag) wac (@revLe (@RealTerm.le (rag)
       wac) (raa ^ 5 * rag) wac (wbz.2.1 wbB) weM))) (endLT (aP (plusW wcf) (sP 1 wcv)) (minusW wck) 127 (sumW (sumW (sumW (sumW (sumW (testLE (sM 594 (minusW (step wcu))) (sP 256 (plusW (step wck))) wcw) (mulW 209 (testLT (Pack.zeroM (Pack.Env.mk 49808
       (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up
       49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808
       (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 (Pack.up 49808 1))))))))))))))))))))))))))))))))))))) wcd)) (plusW (step wcx)) wat))) (sumW (mulW 209 (testRev (minusW (step wcx)) wcv wcy)) (mulW 127 (testRev (minusW (step wcl)) (plusW (step wcp)) wcz))))
       (sumW (sumW (mulW 127 (testEq (minusW wco) (sP 5 wcA) wbA.2.2.1)) (mulW 127 (testEq (minusW wcj) (plusW wce) (@Rules.compareEq true (rad) (raa ^ 53) wcB)))) (sumW (mulW 127 (testEq (minusW wch) (plusW wcu) (@Rules.compareEq true (ran) (rah * rai) waN)))
       (mulW 127 (testRev (sM 53 (minusW (step wct))) (plusW wce) wcC.2.1))))) (sumW (sumW (sumW (mulW 127 (testEq (minusW (step wco)) (plusW (step wcn)) (@Rules.compareEq true (rao) (raq * rad) wcD))) (mulW 127 (testEq (minusW (step wcs)) (sP 44 wcA)
       wbh.2.1))) (sumW (mulW 127 (testEq (minusW (step wcq)) (sP 4 wcA) waE.2.1)) (mulW 127 (testEq (minusW wcp) (plusW (step wcj)) (@Rules.compareEq true ((rc (count0 * count3)) * raa ^ 5) (raa ^ 5 * (rag * rak)) wbP))))) (sumW (sumW (mulW 127 (testRev
       (minusW (step wch)) (plusW wcr) (@Rules.compareEq true (rae * rac) (rae * rab ^ m) (@Monomial.Proof.dist (rae) (rac) (rab ^ m) (rae * rac) (rae * rab ^ m) (@Monomial.Proof.rfl' (rae * rac)) (@Monomial.Proof.rfl' (rae * rab ^ m)) wal)))) (mulW 127
       (testEq (minusW (step wcj)) (plusW wcg) (@Rules.compareEq true (raa ^ 5 * (rag * rak)) (raa ^ 5 * rag * (ran * ram)) wbT)))) (sumW (mulW 127 (testEq (minusW wcf) (plusW (step wce)) wcG)) (sumW (mulW 127 (testRev (minusW (start wcd)) (plusW wcx) wcM))
       (mulW 127 (testEq (minusW wcu) (plusW wct) (@Rules.compareEq true (rah * rai) (rae * rab ^ m * raa ^ 4) (@eqComp (rah * rai) (rae * rah * rab ^ m) (rae * rab ^ m * raa ^ 4) (@eqFlip (rae * rah * rab ^ m) (rah * rai) (@eqFlip (rah * rai) (rae * rah * rab
       ^ m) (@eqComp (rah * rai) (rah * (rae * rac)) (rae * rah * rab ^ m) (@eqFlip (rah * (rae * rac)) (rah * rai) (@eqFlip (rah * rai) (rah * (rae * rac)) (@Monomial.Proof.dist (rah) (rai) (rae * rac) (rah * rai) (rah * (rae * rac)) (@Monomial.Proof.rfl'
       (rah * rai)) (@Monomial.Proof.rfl' (rah * (rae * rac))) waL))) (@Monomial.Proof.dist (rae * rah) (rac) (rab ^ m) (rah * (rae * rac)) (rae * rah * rab ^ m) (@Monomial.Proof.join (rae * rah * rac) (rah * (rae * rac)) (rae * (rac * (rah * 1)))
       (@Monomial.Proof.merge (rae * rah) (rac) (rae * (rah * 1)) (rac * 1) (rae * (rac * (rah * 1))) wcQ waw (@Monomial.Proof.takeL (rae) (rah * 1) (rac * 1) (rac * (rah * 1)) wcS)) (@Monomial.Proof.merge (rah) (rae * rac) (rah * 1) (rae * (rac * 1)) (rae *
       (rac * (rah * 1))) wcO (@Monomial.Proof.merge (rae) (rac) (rae * 1) (rac * 1) (rae * (rac * 1)) wcN waw (@Monomial.Proof.takeL (rae) 1 (rac * 1) (rac * 1) waz)) (@Monomial.Proof.takeR (rae) (rah * 1) (rac * 1) (rac * (rah * 1)) wcS)))
       (@Monomial.Proof.rfl' (rae * rah * rab ^ m)) wal)))) (@Monomial.Proof.dist (rae * rab ^ m) (rah) (raa ^ 4) (rae * rah * rab ^ m) (rae * rab ^ m * raa ^ 4) (@Monomial.Proof.join (rae * rab ^ m * rah) (rae * rah * rab ^ m) (rae * (rab ^ m * (rah * 1)))
       (@Monomial.Proof.merge (rae * rab ^ m) (rah) (rae * (rab ^ m * 1)) (rah * 1) (rae * (rab ^ m * (rah * 1))) (@Monomial.Proof.merge (rae) (rab ^ m) (rae * 1) (rab ^ m * 1) (rae * (rab ^ m * 1)) wcN wcE (@Monomial.Proof.takeL (rae) 1 (rab ^ m * 1) (rab ^ m
       * 1) (@Monomial.Proof.left (rab ^ m * 1)))) wcO (@Monomial.Proof.takeL (rae) (rab ^ m * 1) (rah * 1) (rab ^ m * (rah * 1)) (@Monomial.Proof.takeL (rab ^ m) 1 (rah * 1) (rah * 1) wcP))) (@Monomial.Proof.merge (rae * rah) (rab ^ m) (rae * (rah * 1)) (rab
       ^ m * 1) (rae * (rab ^ m * (rah * 1))) wcQ wcE (@Monomial.Proof.takeL (rae) (rah * 1) (rab ^ m * 1) (rab ^ m * (rah * 1)) (@Monomial.Proof.takeR (rab ^ m) (rah * 1) 1 (rah * 1) wcR)))) (@Monomial.Proof.rfl' (rae * rab ^ m * raa ^ 4)) waF)))))))))) (sumW
       (sumW (sumW (sumW (mulW 127 (testRev (minusW wcs) (plusW (step wcl)) wda)) (mulW 127 (testRev (aM (sM 2 (minusW wcm)) (minusW wcl)) (plusW wcn) (@Rules.Scale.Kproduct true 100 2 2 25 rfl rfl)))) (sumW (mulW 127 (testEq (minusW (step wcm)) (sP 3 (plusW
       wcm)) (@Rules.Scale.Kpower true 8 3 2 rfl))) (mulW 127 (testEq (minusW wcm) wcv (@Rules.Scale.K2 true))))) (sumW (sumW (mulW 127 (testRev (sM 2 (minusW (step wck))) (plusW wcl) wdb)) (mulW 127 (testRev (aM (minusW (step wci)) (minusW wce)) (plusW (step
       wcr)) wde))) (sumW (mulW 127 (testEq (minusW wcg) (aP (plusW (step wcf)) (plusW wci)) (wbD.2.2.2.2.2.1 weL))) (mulW 127 (testEq (minusW (step wce)) (aP (plusW (step wci)) (plusW (step wcs))) wdg))))) (sumW (sumW (sumW (mulW 127 (testRev (aM (minusW wce)
       (minusW wcr)) (plusW (start wcd)) wdp)) (mulW 127 (testEq (minusW wct) (aP (plusW (step wch)) (plusW (step wcq))) (wdq.2.2.2.2.2.2.2.2.2.2.1 (wdq.1 ((@Rules.mul_rules true (rae) (rab ^ m)).1 wdn wak.1) (waE.1 wbr)))))) (sumW (mulW 127 (testEq (minusW
       (step wcf)) (aP (plusW wco) (plusW wck)) (wbz.2.2.2.2.2.2.1 weM))) (mulW 127 (testEq (minusW wci) (aP (plusW wch) (plusW (step wcg))) (waD.2.2.2.2.2.2.2.2.2.2.1 (@RealTerm.notLe (ran * ram) wac (@revLe (@RealTerm.le (ran * ram) wac) (raa ^ 5 * rag *
       (ran * ram)) wac (wbD.1 (wbz.1 wbB ((@Rules.nat_rules count0).1))) weL))))))) (sumW (sumW (mulW 127 (testEq (minusW (step wcn)) (aP (plusW wcj) (plusW (step wcm))) ((@Rules.Scale.lift true (raq * rad) (rad) false 8 1 wdr rfl).1 wdt))) (mulW 127 (testRev
       (aM (minusW (step wcr)) (minusW wcx)) (plusW wcs) wdv))) (sumW (mulW 127 (testRev (aM (minusW (step wcp)) (minusW wcn)) (plusW wcq) ((@Rules.Scale.lift true (100 * (rc count1)) ((rc count1)) false 100 1 wbL rfl).1 wdW))) (sumW (mulW 127 (testLT (minusW
       wcq) (plusW wcp) (@liftLt true (100 * (rc count1)) ((rc (count0 * count3)) * raa ^ 5) weK (endLT wbG wbH 0 (sumW (mulW 99 (testLT wbI (plusW wbJ) wdW)) wbM) rfl)))) (mulW 127 (testLE (minusW (step wcg)) (aP (plusW (step wco)) (sP 1 wcv))
       (@Rules.compareLe true false false 0 1 (ram) (rao) (endLT (Pack.zeroP wdY) (minusW (step wdZ)) 0 (sumW (testLE wea (plusW wdZ) waS) (sumW (testLT wea (plusW (start wdX)) waU) (testRev (aM (minusW wdZ) (minusW (start wdX))) (plusW (step wdZ)) waV))) rfl)
       (endLE (plusW wec) (sM 2 (minusW (step web))) 0 (sumW (testEq (minusW wec) (aP wed (plusW web)) waV) (testLE (minusW web) wed (endLE (plusW (start wee)) (minusW wef) 0 (sumW (testLE (minusW (start wee)) weg (@RealTerm.eqLe (rap) 1 waT)) (sumW (testLT
       (sM kQ3 (minusW (step wef))) (plusW wef) (@chainSW (@RealTerm.scale kQ3 1) (raq * rad) (rao) (endLT (sP kQ3 (plusW wei)) (minusW weh) 0 (sumW (mulW 7 (testLT (sM kQ4 (minusW wei)) (plusW (step weh)) (@chainSW (@RealTerm.scale kQ4 1) (raa ^ 53) (rad)
       (endLT (sP kQ4 (plusW wek)) (minusW (step wej)) 0 (sumW (mulW 65535 (testLT (sM kQ5 (minusW wek)) (plusW wej) (endLT (sP kQ5 (plusW wem)) (minusW wel) 0 (sumW (mulW 52 (testLT (sM kQ6 (minusW wem)) (plusW (step wel)) (endLT (sP kQ6 (plusW weo)) (minusW
       (step wen)) 0 (sumW (mulW 65535 (testLT (sM kQ7 (minusW weo)) (plusW wen) (endLT (sP kQ7 (plusW wer)) (minusW (step weq)) 0 (sumW (mulW 65535 (testLT (sM 4866048 (minusW wer)) (plusW weq) wez)) (testLT (sM 65536 (minusW weq)) (aP (plusW (step weq)) (sP
       1048576 (plusW wer))) (((@Rules.log_rules true wbb).2).1 (@RealTerm.weaken wac wbb weA)))) rfl))) (testLT (sM 65536 (minusW wen)) (aP (plusW (step wen)) (sP 1048576 (plusW weo))) weB)) rfl))) (testRev (sM 53 (minusW (step wel))) (plusW wel) wcC.2.1))
       rfl))) (testLT (sM 65536 (minusW wej)) (aP (plusW (step wej)) (sP 1048576 (plusW wek))) (((@Rules.log_rules true (raa ^ 53)).2).1 (@chainWW wac (rad) (raa ^ 53) ((@Rules.nat_rules (z ^ 53)).1) (@RealTerm.eqLe (rad) (raa ^ 53) wcB))))) rfl) wds)))
       (testRev (sM 8 (minusW (step weh))) (plusW weh) (@Rules.Scale.linear (raq * rad) (rad) false 8 0 wdr))) rfl) (@RealTerm.eqGe (rao) (raq * rad) wcD))) (mulW 580738487373145032359934 (testLT (Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up
       kQ1 1))) wee)) weg wat)))) rfl))) rfl)))))))))) rfl)))))) rfl))) (mulW 4835703278458516694630399 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 1)))))))))) wbc)) (plusW weC) wat))) (sumW (testEq (minusW wbf) (sP 40 (plusW wbg)) wan.2.1) (sumW (testRev (sM 44 (minusW wbg)) (plusW wbe) wbh.2.1) (testEq (minusW (step wbg)) (plusW wbd) (@Rules.compareEq true (raj * rac) (rab ^ m * raa
       ^ 40) (@eqComp (raj * rac) (raj * rab ^ m) (rab ^ m * raa ^ 40) (@eqFlip (raj * rab ^ m) (raj * rac) (@eqFlip (raj * rac) (raj * rab ^ m) (@Monomial.Proof.dist (raj) (rac) (rab ^ m) (raj * rac) (raj * rab ^ m) (@Monomial.Proof.rfl' (raj * rac))
       (@Monomial.Proof.rfl' (raj * rab ^ m)) wal))) (@Monomial.Proof.dist (rab ^ m) (raj) (raa ^ 40) (raj * rab ^ m) (rab ^ m * raa ^ 40) (@Monomial.Proof.join (rab ^ m * raj) (raj * rab ^ m) (rab ^ m * (raj * 1)) (@Monomial.Proof.merge (rab ^ m) (raj) (rab ^
       m * 1) (raj * 1) (rab ^ m * (raj * 1)) wcE wax (@Monomial.Proof.takeL (rab ^ m) 1 (raj * 1) (raj * 1) (@Monomial.Proof.left (raj * 1)))) (@Monomial.Proof.merge (raj) (rab ^ m) (raj * 1) (rab ^ m * 1) (rab ^ m * (raj * 1)) wax wcE (@Monomial.Proof.takeR
       (rab ^ m) (raj * 1) 1 (raj * 1) (@Monomial.Proof.right (raj * 1))))) (@Monomial.Proof.rfl' (rab ^ m * raa ^ 40)) waA))))))) (sumW (sumW (testRev (minusW (start wbc)) (plusW (step wbe)) wcG) (mulW 3 (testLT (sM 65536 (minusW (step wbf))) (aP (plusW wbg)
       (sP 1048576 (plusW weC))) weB))) (sumW (testEq (minusW wbd) (aP (plusW (step wbd)) (plusW wbf)) (weD.2.2.2.2.2.2.2.2.2.2.1 (weD.1 wak.1 (wan.1 wbr)))) (sumW (testRev (aM (minusW (step wbd)) (minusW wbe)) (plusW (start wbc)) wdg) (mulW 262143 (testLT (sM
       kQ2 (minusW weC)) (plusW (step wbf)) (@RealTerm.notLe wbb weE (@revLe (@RealTerm.le wbb weE) wep (@RealTerm.add weF (@RealTerm.scale 64 wby)) (@Rules.compareLe true false false 0 64 wbb 1 weA) (endLT (aP (plusW (step weH)) (sP 64 (plusW weH))) (minusW
       (start weG)) 0 (sumW (sumW (testLE (minusW (step weH)) (Pack.zeroP weI) (@RealTerm.eqLe weF wac (@Rules.log_one_rule true))) (mulW 63 (testLE (minusW weH) (plusW weJ) (@RealTerm.eqLe wby 1 wcy)))) (sumW (testLT (sM 4866048 (minusW weJ)) (plusW (start
       weG)) wez) (mulW 4865983 (testLT (Pack.zeroM weI) (plusW weJ) wat)))) rfl))))))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

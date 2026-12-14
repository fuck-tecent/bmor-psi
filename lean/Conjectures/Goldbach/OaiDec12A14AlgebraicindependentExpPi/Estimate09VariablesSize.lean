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
-- Arithmetic certificate for variablesSize. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 29046920275541477807421306217154341438895551410976
private abbrev kQ1 : ℕ := 147571700755502989311

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_variablesSize
    (z : ℕ)
    (m : ℕ)
    (evt139 : Asym.Wide true (@Asym.costOf 1048576 1) 3 (rc z))
    (evt181 : Asym.Wide true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 (rc m))
    (evt759 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))))) 3 (rc z))
    (evt776 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))))) (@Asym.costOf 1048576 ((Nat.cast (z ^ 53) : ℝ)))) 3 (rc m)) :
    0 < z ^ 53 * (z ^ 53 * (m * 2 ^ m)) * 2 ^ m ∧ (rc (z ^ 53 * (z ^ 53 * (m * 2 ^ m)) * 2 ^ m)) ≤ Real.exp ((rc z) * (rc (m * 2 ^ m))) := by
  exact (
    let count1 : ℕ := z ^ 53 * (z ^ 53 * (m * 2 ^ m)) * 2 ^ m;
    let count2 : ℕ := z ^ 53 * (z ^ 53 * (m * 2 ^ m));
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc (z ^ 53 * count9));
    let rab := (rc z);
    let rac := (rc (z ^ 53));
    let rad := (rc 2);
    let rae := (rc (2 ^ m));
    let raf := (rc count9);
    let rag := (rc m);
    let waa := stack (rab ^ 53 * (rag * rae)) (stack (raf * rab ^ 53) (@Pack.Slots.nil 8));
    let wab := Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) waa;
    let wac := @RealTerm.zero;
    let wad := @Asym.costOf 1048576 1;
    let wae := @Pack.Slots.nil 4194308;
    let waf := stack wad (stack 1 wae);
    let wag := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waf;
    let wah := step (start waf);
    let wai := @Rules.one_rule;
    let waj := endLT (Pack.zeroP wag) (minusW (start waf)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wag) (plusW wah) wai)) (testLE (sM 1048576 (minusW wah)) (plusW (start waf)) ((@Asym.costSpecs wad 1048576 1 (@RealTerm.reflex wad)).1))) rfl;
    let wak := ((@Rules.npowLit true (rab) 53 rfl).2).1 (@chainWS wac wad (rab) (@RealTerm.weaken wac wad waj) (@Asym.wideHead true wad 3 (rab) (id evt139)));
    let wal := @Asym.costOf 1048576 wad;
    let wam := stack wal (stack wad wae);
    let wan := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wam;
    let wao := step (start wam);
    let wap := (@Rules.npowTwo (rad) m (Eq.refl rad)).1;
    let waq := @Rules.nat_pow 2 m;
    let war := step (start waa);
    let was := @Monomial.Proof.single (raf);
    let wat := @Monomial.Proof.single (rac);
    let wau := @Monomial.Proof.right (raf * 1);
    let wav := @Monomial.Proof.left (raf * 1);
    let waw := @Rules.nat_pow z 53;
    let wax := @Monomial.Proof.single (rad ^ m);
    let way := @Monomial.Proof.single (rab ^ 53);
    let waz := @Monomial.Proof.left (rab ^ 53 * 1);
    let waA := @Monomial.Proof.single (raa);
    let waB := @Monomial.Proof.left (raa * 1);
    let waC := @Monomial.Proof.merge (rad ^ m) (raa) (rad ^ m * 1) (raa * 1) (rad ^ m * (raa * 1)) wax waA (@Monomial.Proof.takeL (rad ^ m) 1 (raa * 1) (raa * 1) waB);
    let waD := @Rules.nat_mul (z ^ 53) count9;
    let waE := @Monomial.Proof.dist (rad ^ m * rab ^ 53) (raa) (rac * raf) (rad ^ m * raa * rab ^ 53) (rad ^ m * rab ^ 53 * (rac * raf)) (@Monomial.Proof.join (rad ^ m * rab ^ 53 * raa) (rad ^ m * raa * rab ^ 53) (rad ^ m * (raa * (rab ^ 53 * 1)))
       (@Monomial.Proof.merge (rad ^ m * rab ^ 53) (raa) (rad ^ m * (rab ^ 53 * 1)) (raa * 1) (rad ^ m * (raa * (rab ^ 53 * 1))) (@Monomial.Proof.merge (rad ^ m) (rab ^ 53) (rad ^ m * 1) (rab ^ 53 * 1) (rad ^ m * (rab ^ 53 * 1)) wax way (@Monomial.Proof.takeL
       (rad ^ m) 1 (rab ^ 53 * 1) (rab ^ 53 * 1) waz)) waA (@Monomial.Proof.takeL (rad ^ m) (rab ^ 53 * 1) (raa * 1) (raa * (rab ^ 53 * 1)) (@Monomial.Proof.takeR (raa) (rab ^ 53 * 1) 1 (rab ^ 53 * 1) (@Monomial.Proof.right (rab ^ 53 * 1)))))
       (@Monomial.Proof.merge (rad ^ m * raa) (rab ^ 53) (rad ^ m * (raa * 1)) (rab ^ 53 * 1) (rad ^ m * (raa * (rab ^ 53 * 1))) waC way (@Monomial.Proof.takeL (rad ^ m) (raa * 1) (rab ^ 53 * 1) (raa * (rab ^ 53 * 1)) (@Monomial.Proof.takeL (raa) 1 (rab ^ 53 *
       1) (rab ^ 53 * 1) waz)))) (@Monomial.Proof.rfl' (rad ^ m * rab ^ 53 * (rac * raf))) waD;
    let waF := @Monomial.Proof.merge (rac) (raa) (rac * 1) (raa * 1) (rac * (raa * 1)) wat waA (@Monomial.Proof.takeL (rac) 1 (raa * 1) (raa * 1) waB);
    let waG := @Monomial.Proof.right (rac * (raa * 1));
    let waH := @Monomial.Proof.dist (rad ^ m * raa) (rac) (rab ^ 53) (rac * raa * rad ^ m) (rad ^ m * raa * rab ^ 53) (@Monomial.Proof.join (rad ^ m * raa * rac) (rac * raa * rad ^ m) (rad ^ m * (rac * (raa * 1))) (@Monomial.Proof.merge (rad ^ m * raa) (rac)
       (rad ^ m * (raa * 1)) (rac * 1) (rad ^ m * (rac * (raa * 1))) waC wat (@Monomial.Proof.takeL (rad ^ m) (raa * 1) (rac * 1) (rac * (raa * 1)) (@Monomial.Proof.takeR (rac) (raa * 1) 1 (raa * 1) (@Monomial.Proof.right (raa * 1))))) (@Monomial.Proof.merge
       (rac * raa) (rad ^ m) (rac * (raa * 1)) (rad ^ m * 1) (rad ^ m * (rac * (raa * 1))) waF wax (@Monomial.Proof.takeR (rad ^ m) (rac * (raa * 1)) 1 (rac * (raa * 1)) waG))) (@Monomial.Proof.rfl' (rad ^ m * raa * rab ^ 53)) waw;
    let waI := @Monomial.Proof.single (rae);
    let waJ := @Monomial.Proof.dist (rac * raa) (rae) (rad ^ m) (rae * (rac * raa)) (rac * raa * rad ^ m) (@Monomial.Proof.join (rac * raa * rae) (rae * (rac * raa)) (rae * (rac * (raa * 1))) (@Monomial.Proof.merge (rac * raa) (rae) (rac * (raa * 1)) (rae * 1)
       (rae * (rac * (raa * 1))) waF waI (@Monomial.Proof.takeR (rae) (rac * (raa * 1)) 1 (rac * (raa * 1)) waG)) (@Monomial.Proof.merge (rae) (rac * raa) (rae * 1) (rac * (raa * 1)) (rae * (rac * (raa * 1))) waI waF (@Monomial.Proof.takeL (rae) 1 (rac * (raa
       * 1)) (rac * (raa * 1)) (@Monomial.Proof.left (rac * (raa * 1)))))) (@Monomial.Proof.rfl' (rac * raa * rad ^ m)) waq;
    let waK := @Monomial.Proof.single ((rc count2));
    let waL := @Monomial.Proof.dist (rae) ((rc count2)) (rac * raa) ((rc count2) * rae) (rae * (rac * raa)) (@Monomial.Proof.join (rae * (rc count2)) ((rc count2) * rae) ((rc count2) * (rae * 1)) (@Monomial.Proof.merge (rae) ((rc count2)) (rae * 1) ((rc
       count2) * 1) ((rc count2) * (rae * 1)) waI waK (@Monomial.Proof.takeR ((rc count2)) (rae * 1) 1 (rae * 1) (@Monomial.Proof.right (rae * 1)))) (@Monomial.Proof.merge ((rc count2)) (rae) ((rc count2) * 1) (rae * 1) ((rc count2) * (rae * 1)) waK waI
       (@Monomial.Proof.takeL ((rc count2)) 1 (rae * 1) (rae * 1) (@Monomial.Proof.left (rae * 1))))) (@Monomial.Proof.rfl' (rae * (rac * raa))) (@Rules.nat_mul (z ^ 53) (z ^ 53 * count9));
    let waM := @Rules.nat_mul count2 (2 ^ m);
    let waN := @Rules.nat_mul m (2 ^ m);
    let waO := @Rules.L false 2;
    let waP := @Rules.L false waO;
    let waQ := @Rules.L false (rag);
    let waR := @Rules.L false waQ;
    let waS := @Rules.L false waR;
    let waT := @Asym.costOf 1048576 2;
    let waU := @Asym.costOf 1048576 waP;
    let waV := @Asym.envelope waT waU;
    let waW := @Asym.envelope wad waV;
    let waX := @Asym.costOf 1048576 waW;
    let waY := @Asym.costOf 1048576 (rac);
    let waZ := @Asym.envelope waX waY;
    let wba := @Rules.L false (rab);
    let wbb := @Rules.L false wba;
    let wbc := @Rules.L false wbb;
    let wbd := stack (@Rules.L false (rab * (rag * rae))) (stack (@Rules.L false (rac * raf)) (stack (@Rules.L false (rab ^ 53)) (stack waP (stack (@Rules.L false (rag * Rules.L false rad)) (stack (rag * Rules.L false rad) (stack (@Rules.L false (rad ^ m))
       (stack (@Rules.L false (raa)) (stack (@Rules.L false (rac)) (stack (rac) (stack (@Rules.L false (rag * rae)) (stack (@Rules.L false (rae)) (stack (@Rules.L false ((rc count2) * rae)) (stack (@Rules.L false (raf)) (stack (@Rules.L false (rab * raf))
       (stack (rab * raf) (stack (@Rules.L false (Real.exp (rab * raf))) (stack (@Rules.L false ((rc count1))) (stack waS (stack waR (stack waQ (stack waZ (stack wbc (stack wbb (stack wba (stack (@Rules.L false (rad ^ m * raa)) (stack (@Rules.L false (rad ^ m
       * raa * rab ^ 53)) (stack waW (stack 2 (stack 1 (@Pack.Slots.nil kQ0))))))))))))))))))))))))))))));
    let wbe := step (start wbd);
    let wbf := step (step wbe);
    let wbg := step (step wbf);
    let wbh := step (step wbg);
    let wbi := plusW (step wbh);
    let wbj := step (step wbh);
    let wbk := step (step wbj);
    let wbl := step (step wbk);
    let wbm := (@Rules.nat_rules (z ^ 53)).1;
    let wbn := @chainWW wac (rac) (rab ^ 53) wbm (@RealTerm.eqLe (rac) (rab ^ 53) waw);
    let wbo := @Rules.exp_false (rab * raf);
    let wbp := step (step wbl);
    let wbq := step (step wbp);
    let wbr := step (step wbq);
    let wbs := step (step wbr);
    let wbt := step (step wbs);
    let wbu := step (step wbt);
    let wbv := step (step wbu);
    let wbw := step (step wbv);
    let wbx := @Asym.wideTail false waW 2 (rab) (id evt759);
    let wby := @Asym.wideTail false waW 1 wba wbx;
    let wbz := @Asym.wideTail false waZ 2 (rag) (id evt776);
    let wbA := @Asym.wideTail false waZ 1 waQ wbz;
    let wbB := plusW (step wbj);
    let wbC := plusW (step wbg);
    let wbD := minusW (step wbt);
    let wbE := plusW (step wbe);
    let wbF := @RealTerm.reflex waW;
    let wbG := @Asym.envelopeRight waW wad waV wbF;
    let wbH := @RealTerm.reflex waZ;
    let wbI := sP 1048576 (plusW wbw);
    let wbJ := stack waW (stack 1 wae);
    let wbK := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbJ;
    let wbL := step (start wbJ);
    let wbM := endLT (Pack.zeroP wbK) (minusW (start wbJ)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbK) (plusW wbL) wai)) (testLE (sM 1048576 (minusW wbL)) (plusW (start wbJ)) ((@Asym.costSpecs waW 1048576 1 (@Asym.envelopeLeft waW wad waV wbF)).1))) rfl;
    let wbN := @RealTerm.weaken wac waW wbM;
    let wbO := stack waZ (stack waW wae);
    let wbP := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbO;
    let wbQ := step (start wbO);
    let wbR := @RealTerm.weaken wac waZ (endLT (Pack.zeroP wbP) (minusW (start wbO)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbP) (plusW wbQ) wbM)) (testLE (sM 1048576 (minusW wbQ)) (plusW (start wbO)) ((@Asym.costSpecs waZ 1048576 waW (@Asym.envelopeLeft
       waZ waX waY wbH)).1))) rfl);
    let wbS := minusW (step wbr);
    let wbT := @Rules.mul_rules false (rag) (rae);
    let wbU := @chainWS wac waZ (rag) wbR (@Asym.wideHead false waZ 3 (rag) (id evt776));
    let wbV := @Rules.mul_rules false (rag) (@Rules.L false (rad));
    let wbW := wbV.2.2.2.2;
    let wbX := stack waO (stack 1 (@Pack.Slots.nil 676));
    let wbY := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wbX;
    let wbZ := step (start wbX);
    let wca := endLT (Pack.zeroP wbY) (minusW (start wbX)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wbY) (plusW wbZ) (@RealTerm.weaken wac 1 wai))) (testLT (sM 69 (minusW wbZ)) (sP 100 (plusW (start wbX))) @Rules.log_two_false.1)) rfl;
    let wcb := @Rules.mul_rules false (rab) (rag * rae);
    let wcc := ((((((@Rules.mul_rules false (rad ^ m * raa) (rab ^ 53)).2).2).2).2).2).2;
    let wcd := @RealTerm.le (rad ^ m * raa) wac;
    And.intro (Classical.byContradiction (fun hB339 => endW (sumW (testLT (Pack.zeroM wab) (plusW (start waa)) ((@Rules.mul_rules true (rab ^ 53) (rag * rae)).1 wak ((@Rules.mul_rules true (rag) (rae)).1 (@chainWS wac wal (rag) (@RealTerm.weaken wac wal (endLT
       (Pack.zeroP wan) (minusW (start wam)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wan) (plusW wao) waj)) (testLE (sM 1048576 (minusW wao)) (plusW (start wam)) ((@Asym.costSpecs wal 1048576 wad (@RealTerm.reflex wal)).1))) rfl)) (@Asym.wideHead true wal 3
       (rag) (id evt181))) (@chainSW wac (rad ^ m) (rae) wap (@RealTerm.eqGe (rae) (rad ^ m) waq))))) (sumW (testLE (minusW war) (Pack.zeroP wab) (@chainWW (raf * rab ^ 53) (rac * raf) wac (@RealTerm.eqGe (rac * raf) (raf * rab ^ 53) (@Monomial.Proof.dist
       (raf) (rac) (rab ^ 53) (rac * raf) (raf * rab ^ 53) (@Monomial.Proof.join (raf * rac) (rac * raf) (rac * (raf * 1)) (@Monomial.Proof.merge (raf) (rac) (raf * 1) (rac * 1) (rac * (raf * 1)) was wat (@Monomial.Proof.takeR (rac) (raf * 1) 1 (raf * 1) wau))
       (@Monomial.Proof.merge (rac) (raf) (rac * 1) (raf * 1) (rac * (raf * 1)) wat was (@Monomial.Proof.takeL (rac) 1 (raf * 1) (raf * 1) wav))) (@Monomial.Proof.rfl' (raf * rab ^ 53)) waw)) (@RealTerm.notLt wac (rac * raf) (@revLt (@RealTerm.lt wac (rac *
       raf)) wac (rad ^ m * rab ^ 53 * (rac * raf)) ((@Rules.mul_rules true (rad ^ m * rab ^ 53) (rac * raf)).1 ((@Rules.mul_rules true (rad ^ m) (rab ^ 53)).1 wap wak)) (@chainWW (rad ^ m * rab ^ 53 * (rac * raf)) (rad ^ m * raa * rab ^ 53) wac
       (@RealTerm.eqGe (rad ^ m * raa * rab ^ 53) (rad ^ m * rab ^ 53 * (rac * raf)) waE) (@chainWW (rad ^ m * raa * rab ^ 53) (rac * raa * rad ^ m) wac (@RealTerm.eqGe (rac * raa * rad ^ m) (rad ^ m * raa * rab ^ 53) waH) (@chainWW (rac * raa * rad ^ m) (rae
       * (rac * raa)) wac (@RealTerm.eqGe (rae * (rac * raa)) (rac * raa * rad ^ m) waJ) (@chainWW (rae * (rac * raa)) ((rc count2) * rae) wac (@RealTerm.eqGe ((rc count2) * rae) (rae * (rac * raa)) waL) (@chainWW ((rc count2) * rae) ((rc count1)) wac
       (@RealTerm.eqGe ((rc count1)) ((rc count2) * rae) waM) (@chainWW ((rc count1)) ((rc 0)) wac (@Asym.natNLt 0 count1 hB339) (@RealTerm.eqLe ((rc 0)) wac (@Rules.Scale.zeroLinear ((rc 0)) 1 false 1 (@Rules.Scale.nat 0))))))))))))) (testRev (minusW (start
       waa)) (plusW war) (@Monomial.Proof.dist (rab ^ 53) (raf) (rag * rae) (raf * rab ^ 53) (rab ^ 53 * (rag * rae)) (@Monomial.Proof.join (rab ^ 53 * raf) (raf * rab ^ 53) (rab ^ 53 * (raf * 1)) (@Monomial.Proof.merge (rab ^ 53) (raf) (rab ^ 53 * 1) (raf *
       1) (rab ^ 53 * (raf * 1)) way was (@Monomial.Proof.takeL (rab ^ 53) 1 (raf * 1) (raf * 1) wav)) (@Monomial.Proof.merge (raf) (rab ^ 53) (raf * 1) (rab ^ 53 * 1) (rab ^ 53 * (raf * 1)) was way (@Monomial.Proof.takeR (rab ^ 53) (raf * 1) 1 (raf * 1)
       wau))) (@Monomial.Proof.rfl' (rab ^ 53 * (rag * rae))) waN)))) rfl)) (Classical.byContradiction (fun hB1227 =>
    let wce := @Asym.realNLe ((rc count1)) (Real.exp (rab * raf)) hB1227;
    let wcf := @chainSW wac ((rc count1)) ((rc count2) * rae) (@chainWS wac (Real.exp (rab * raf)) ((rc count1)) (@RealTerm.weaken wac (Real.exp (rab * raf)) wbo.1) wce) (@RealTerm.eqLe ((rc count1)) ((rc count2) * rae) waM);
    let wcg := @chainSW wac (rac * raa * rad ^ m) (rad ^ m * raa * rab ^ 53) (@chainSW wac (rae * (rac * raa)) (rac * raa * rad ^ m) (@chainSW wac ((rc count2) * rae) (rae * (rac * raa)) wcf (@RealTerm.eqLe ((rc count2) * rae) (rae * (rac * raa)) waL))
       (@RealTerm.eqLe (rae * (rac * raa)) (rac * raa * rad ^ m) waJ)) (@RealTerm.eqLe (rac * raa * rad ^ m) (rad ^ m * raa * rab ^ 53) waH);
    let wch := wbT.1 wbU (@RealTerm.notLe (rae) wac (@revLe (@RealTerm.le (rae) wac) ((rc count2) * rae) wac (((((((@Rules.mul_rules false ((rc count2)) (rae)).2).2).2).2).2).1 ((@Rules.nat_rules count2).1)) wcf));
    endW (sumW (sumW (sumW (sumW (mulW 7 (testEq (minusW wbe) (aP wbi (plusW wbl)) ((((((((((((@Rules.mul_rules false (rac) (raf)).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe (rac * raf) wac (@revLe (@RealTerm.le (rac * raf) wac) (rad ^ m * rab ^ 53 *
       (rac * raf)) wac (((((((@Rules.mul_rules false (rad ^ m * rab ^ 53) (rac * raf)).2).2).2).2).2).1 ((((((@Rules.mul_rules false (rad ^ m) (rab ^ 53)).2).2).2).2).1 (@chainWW wac (rae) (rad ^ m) ((@Rules.nat_rules (2 ^ m)).1) (@RealTerm.eqLe (rae) (rad ^
       m) waq)) wbn)) (@chainSW wac (rad ^ m * raa * rab ^ 53) (rad ^ m * rab ^ 53 * (rac * raf)) wcg (@RealTerm.eqLe (rad ^ m * raa * rab ^ 53) (rad ^ m * rab ^ 53 * (rac * raf)) waE))))))) (sumW (mulW 4841113365703742414448127474328510108159747031039 (testLT
       (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))))))))))))))))))))) wbd)) (plusW wbw) wai)) (mulW
       2308440352112274381368132121943573639725055 (testLT (minusW wbv) (plusW (step wbs)) (@Asym.wideHead false waW 0 wbc (@Asym.wideTail false waW 0 wbb wby)))))) (sumW (sumW (mulW kQ1 (testLT (minusW wbs) (plusW (step wbq)) (@Asym.wideHead false waZ 0 waS
       (@Asym.wideTail false waZ 0 waR wbA)))) (mulW 2420575150656480221717470507899104672813981630463 (testRev (sM 2 (minusW wbw)) (plusW (step wbv)) (@Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))))) (sumW (mulW 7 (testRev (minusW wbp) (plusW (step
       wbp)) wbo.2)) (mulW 7 (testEq (minusW wbq) (plusW (step wbk)) (@Rules.compareEq false ((rc count1)) ((rc count2) * rae) waM)))))) (sumW (sumW (sumW (mulW 7 (testEq (minusW wbl) wbB (@Rules.compareEq false (raf) (rag * rae) waN))) (mulW 524279 (testRev
       (minusW (step wbg)) (plusW wbk) (@Rules.compareEq false (rae) (rad ^ m) waq)))) (sumW (mulW 524271 (testRev (minusW wbg) wbC ((((@Rules.pow_rules false (rad) m).2).2).1))) (mulW 10141050056959741298004440645623 (testRev (minusW (step wbe)) wbi
       (@Rules.compareEq false (rac) (rab ^ 53) waw))))) (sumW (sumW (mulW 7 (testEq (minusW wbh) (plusW wbe) (@Rules.compareEq false (raa) (rac * raf) waD))) (mulW 10141050056959741298004440645615 (testRev (sM 53 wbD) wbE ((((@Rules.npowLit false (rab) 53
       rfl).2).2).1)))) (sumW (mulW 524287 (testRev (minusW (start wbd)) (plusW (step wbl)) (@Rules.compareEq false (rab * raf) (rab * (rag * rae)) (@Monomial.Proof.dist (rab) (raf) (rag * rae) (rab * raf) (rab * (rag * rae)) (@Monomial.Proof.rfl' (rab * raf))
       (@Monomial.Proof.rfl' (rab * (rag * rae))) waN)))) (mulW 7 (testEq (minusW (step wbk)) (plusW (step wbu)) (@Rules.compareEq false ((rc count2) * rae) (rad ^ m * raa * rab ^ 53) (@eqComp ((rc count2) * rae) (rac * raa * rad ^ m) (rad ^ m * raa * rab ^
       53) (@eqFlip (rac * raa * rad ^ m) ((rc count2) * rae) (@eqFlip ((rc count2) * rae) (rac * raa * rad ^ m) (@eqComp ((rc count2) * rae) (rae * (rac * raa)) (rac * raa * rad ^ m) (@eqFlip (rae * (rac * raa)) ((rc count2) * rae) (@eqFlip ((rc count2) *
       rae) (rae * (rac * raa)) waL)) waJ))) waH)))))))) (sumW (sumW (sumW (sumW (mulW 2308440352112274381368132121943573639692288 (testLE (sM 1048576 (minusW (step wbv))) (plusW wbv) ((@Asym.costSpecs waW 1048576 2 (@Asym.envelopeLeft waW waT waU wbG)).1)))
       (mulW 32766 (testLE (sM 1048576 (nM (plusW wbf))) (plusW wbv) ((@Asym.costSpecs waW 1048576 waP (@Asym.envelopeRight waW waT waU wbG)).2)))) (sumW (mulW kQ1 (testLE (sM 1048576 (minusW wbj)) (plusW wbs) ((@Asym.costSpecs waZ 1048576 (rac)
       (@Asym.envelopeRight waZ waX waY wbH)).1))) (mulW 7 (testLT (minusW (step wbp)) (plusW wbq) (@liftLt false (Real.exp (rab * raf)) ((rc count1)) wce wbo.1))))) (sumW (sumW (mulW 154740143691402302520819711 (testLT (sM 65536 (minusW (step wbh))) (aP
       (plusW wbj) wbI) (((@Rules.log_rules false (rac)).2).1 wbm))) (mulW 537475653018866288794235354741935 (testLT (sM 65536 (minusW wbt)) (aP (plusW (step wbt)) wbI) (((@Rules.log_rules false wba).2).1 (@RealTerm.weaken wac wba (@chainWS wac waW wba wbN
       (@Asym.wideHead false waW 2 wba wbx))))))) (sumW (mulW 35224004396244421102419008208367517695 (testLT (sM 65536 (minusW (step wbs))) (aP (plusW wbt) wbI) (((@Rules.log_rules false wbb).2).1 (@RealTerm.weaken wac wbb (@chainWS wac waW wbb wbN
       (@Asym.wideHead false waW 1 wbb wby)))))) (mulW 34359214071 (testLT (sM 65536 (minusW wbr)) (aP (plusW (step wbr)) wbI) (((@Rules.log_rules false waQ).2).1 (@RealTerm.weaken wac waQ (@chainWS wac waZ waQ wbR (@Asym.wideHead false waZ 2 waQ wbz)))))))))
       (sumW (sumW (sumW (mulW 2251765453422591 (testLT (sM 65536 (minusW (step wbq))) (aP (plusW wbr) wbI) (((@Rules.log_rules false waR).2).1 (@RealTerm.weaken wac waR (@chainWS wac waZ waR wbR (@Asym.wideHead false waZ 1 waR wbA)))))) (mulW 7 (testLT (sM
       65536 (minusW (step wbl))) (aP (plusW wbp) wbI) (((@Rules.log_rules false (rab * raf)).2).1 ((((((@Rules.mul_rules false (rab) (raf)).2).2).2).2).1 ((@Rules.nat_rules z).1) ((@Rules.nat_rules count9).1)))))) (sumW (mulW 524279 (testRev (aM wbS (minusW
       wbk)) wbB (wbT.2.2.2.2.2.2.2.2.2.2.1 wch))) (mulW 34358689791 (testRev (aM wbS (minusW wbf)) (plusW (step wbf)) (wbW.2.2.2.2.2.2.1 (wbV.1 wbU wca)))))) (sumW (sumW (mulW 524271 (testLT (sM 65536 (minusW (step wbf))) (aP (plusW wbg) wbI)
       (((@Rules.log_rules false (rag * Rules.L false rad)).2).1 (wbW.1 ((@Rules.nat_rules m).1) (@RealTerm.weaken wac waO wca))))) (mulW 524287 (testRev (aM wbD (minusW (step wbj))) (plusW (start wbd)) (wcb.2.2.2.2.2.2.2.2.2.2.1 (wcb.1 (@chainWS wac waW (rab)
       wbN (@Asym.wideHead false waW 3 (rab) (id evt759))) wch))))) (sumW (mulW 7 (testEq (minusW (step wbu)) (aP (plusW wbu) wbE) (wcc.2.2.2.2.1 wcg))) (mulW 7 (testEq (minusW wbu) (aP wbC (plusW wbh)) ((((((((((((@Rules.mul_rules false (rad ^ m)
       (raa)).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe (rad ^ m * raa) wac (@revLe wcd (rad ^ m * raa * rab ^ 53) wac (@skipGuard wcd (@RealTerm.le wac (rab ^ 53)) (@RealTerm.le (rad ^ m * raa * rab ^ 53) wac) wcc.1 wbn) wcg)))))))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

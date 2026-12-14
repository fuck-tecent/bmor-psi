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
-- Arithmetic certificate for baseSize. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 967140655691703339817371800
private abbrev kQ1 : ℕ := 79228162514264337597839048712400
private abbrev kQ2 : ℕ := 18446744073709551616
private abbrev kQ3 : ℕ := 1547413243010373634656043008
private abbrev kQ4 : ℕ := 5902913066903585947648
private abbrev kQ5 : ℕ := 180142610684313612
private abbrev kQ6 : ℕ := 386853310752593408664010751
private abbrev kQ7 : ℕ := 386853310752593408664010752
private abbrev kQ8 : ℕ := 2951456533451792973824
private abbrev kQ9 : ℕ := 45035652671078400
private abbrev kQ10 : ℕ := 9007130534215680
private abbrev kQ11 : ℕ := 137437904896

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_baseSize
    (A : ℝ)
    (z : ℕ)
    (m : ℕ)
    (K : ℝ)
    (he : 0 < entryBound (z, m) A K ∧ entryBound (z, m) A K ≤ Real.exp ((rc z) ^ 5 * (rc (k (z, m)))))
    (nv : 0 < nvar (z, m) ∧ (rc (nvar (z, m))) ≤ Real.exp ((rc z) * (rc (k (z, m)))))
    (kh : 1 ≤ k (z, m))
    (evt348 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 (rc z)) :
    0 ≤ 4 * ((rc (nvar (z, m))) * (entryBound (z, m) A K * Real.exp ((rc z) * (rc (k (z, m)))))) + 1 ∧ 4 * ((rc (nvar (z, m))) * (entryBound (z, m) A K * Real.exp ((rc z) * (rc (k (z, m)))))) + 1 ≤ Real.exp (2 * (rc z) ^ 5 * (rc (k (z, m)))) := by
  exact (
    let raa := (rc z);
    let rab := (rc (k (z, m)));
    let rac := (rc (nvar (z, m)));
    let rad := (rc 1);
    let waa := stack (entryBound (z, m) A K * Real.exp (raa * rab)) (@Pack.Slots.nil 4);
    let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
    let wac := @RealTerm.zero;
    let wad := @Rules.mul_rules false (rac) (entryBound (z, m) A K * Real.exp (raa * rab));
    let wae := stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) (stack (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) (@Pack.Slots.nil 20));
    let waf := step (start wae);
    let wag := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) wae;
    let wah := stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) (stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) (stack 1 (@Pack.Slots.nil 12)));
    let wai := step (start wah);
    let waj := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wah;
    let wak := Pack.zeroM waj;
    let wal := @Rules.one_rule;
    let wam := @Rules.add_rule (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) 1;
    let wan := @Rules.Scale.left 4 (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) false 4 1 (@Rules.Scale.nat 4);
    let wao := @Rules.mul_rules false (entryBound (z, m) A K) (Real.exp (raa * rab));
    let wap := @Rules.exp_false (raa * rab);
    let waq := wao.1 he.1 wap.1;
    let war := @Rules.L false (raa ^ 5 * rab);
    let was := @Rules.L false (raa);
    let wat := @Rules.L false 2;
    let wau := @Rules.L false (rab);
    let wav := @Rules.L false (raa ^ 5);
    let waw := @Rules.L false was;
    let wax := stack war (stack was (stack wat (stack (@Rules.L false (raa * rab)) (stack wau (stack 1 (stack wav (stack waw (@Pack.Slots.nil kQ0))))))));
    let way := step (start wax);
    let waz := step (step way);
    let waA := @Rules.mul_rules false (raa ^ 5) (rab);
    let waB := @Rules.npowLit false (raa) 5 rfl;
    let waC := @Asym.costOf 1048576 1;
    let waD := @Asym.costOf 1048576 2;
    let waE := @Asym.envelope waC waD;
    let waF := stack waE (stack 1 (@Pack.Slots.nil 4194308));
    let waG := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waF;
    let waH := step (start waF);
    let waI := @RealTerm.reflex waE;
    let waJ := @RealTerm.weaken wac waE (endLT (Pack.zeroP waG) (minusW (start waF)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waG) (plusW waH) wal)) (testLE (sM 1048576 (minusW waH)) (plusW (start waF)) ((@Asym.costSpecs waE 1048576 1 (@Asym.envelopeLeft waE
       waC waD waI)).1))) rfl);
    let waK := @chainWS wac waE (raa) waJ (@Asym.wideHead false waE 3 (raa) (id evt348));
    let waL := @Rules.Scale.linear (rad) 1 false 1 0 (@Rules.Scale.nat 1);
    let waM := @chainSW wac 1 (rad) wal (@RealTerm.eqGe (rad) 1 waL);
    let waN := @Asym.natLe 1 (k (z, m)) kh;
    let waO := @chainSW wac (rad) (rab) waM waN;
    let waP := waA.1 (waB.2.1 waK) waO;
    let waQ := @Rules.L false (Real.exp (2 * raa ^ 5 * rab));
    let waR := @Rules.L false (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1);
    let waS := @Rules.L false (rad);
    let waT := @Rules.L false 1;
    let waU := stack war (stack (2 * raa ^ 5 * rab) (stack waQ (stack (raa * rab) (stack (@Rules.L false (Real.exp (raa * rab))) (stack (raa ^ 5 * rab) (stack (@Rules.L false (Real.exp (raa ^ 5 * rab))) (stack (@Rules.Scale.K false 4 1) (stack waw (stack
       (@Rules.L false (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))))) (stack was (stack waR (stack waS (stack (@Rules.L false (entryBound (z, m) A K)) (stack (@Rules.L false (entryBound (z, m) A K * Real.exp (raa * rab))) (stack (@Rules.L false
       (rac)) (stack (@Rules.L false (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) (stack (@Rules.Scale.K false 2 1) (stack wat (stack waT (stack wau (stack wav (stack 1 (@Pack.Slots.nil kQ1)))))))))))))))))))))));
    let waV := step (start waU);
    let waW := step (step waV);
    let waX := step (step waW);
    let waY := step (step waX);
    let waZ := step (step waY);
    let wba := step (step waZ);
    let wbb := step (step wba);
    let wbc := step (step wbb);
    let wbd := plusW (step waW);
    let wbe := @chainWS wac ((rc 0)) (rac) (@RealTerm.eqGe ((rc 0)) wac (@Rules.Scale.zeroLinear ((rc 0)) 1 false 1 (@Rules.Scale.nat 0))) ((@Asym.natLt 0 (nvar (z, m)) nv.1).1);
    let wbf := Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up
       kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 1))))))))))))))))))))))) waU);
    let wbg := step (step wbc);
    let wbh := step (step wbg);
    let wbi := step (step wbh);
    let wbj := plusW (step wbi);
    let wbk := @Rules.log_one_rule false;
    let wbl := @Rules.log_two_false.2;
    let wbm := @Rules.compareEq false (rad) 1 waL;
    let wbn := @Rules.exp_false (2 * raa ^ 5 * rab);
    let wbo := plusW (step wbg);
    let wbp := @Monomial.Proof.single (rab);
    let wbq := @Monomial.Proof.single (2 * raa ^ 5);
    let wbr := @Monomial.Proof.single (raa ^ 5);
    let wbs := @Rules.Scale.nat 2;
    let wbt := @Monomial.Proof.dist (rab) (2 * raa ^ 5) (@RealTerm.scale 2 (raa ^ 5)) (2 * raa ^ 5 * rab) (@RealTerm.scale 2 (raa ^ 5 * rab)) (@Monomial.Proof.join (rab * (2 * raa ^ 5)) (2 * raa ^ 5 * rab) (rab * (2 * raa ^ 5 * 1)) (@Monomial.Proof.merge (rab)
       (2 * raa ^ 5) (rab * 1) (2 * raa ^ 5 * 1) (rab * (2 * raa ^ 5 * 1)) wbp wbq (@Monomial.Proof.takeL (rab) 1 (2 * raa ^ 5 * 1) (2 * raa ^ 5 * 1) (@Monomial.Proof.left (2 * raa ^ 5 * 1)))) (@Monomial.Proof.merge (2 * raa ^ 5) (rab) (2 * raa ^ 5 * 1) (rab *
       1) (rab * (2 * raa ^ 5 * 1)) wbq wbp (@Monomial.Proof.takeR (rab) (2 * raa ^ 5 * 1) 1 (2 * raa ^ 5 * 1) (@Monomial.Proof.right (2 * raa ^ 5 * 1))))) (@Monomial.Proof.scale (rab) 2 (raa ^ 5) (raa ^ 5 * rab) (@Monomial.Proof.join (rab * raa ^ 5) (raa ^ 5
       * rab) (rab * (raa ^ 5 * 1)) (@Monomial.Proof.merge (rab) (raa ^ 5) (rab * 1) (raa ^ 5 * 1) (rab * (raa ^ 5 * 1)) wbp wbr (@Monomial.Proof.takeL (rab) 1 (raa ^ 5 * 1) (raa ^ 5 * 1) (@Monomial.Proof.left (raa ^ 5 * 1)))) (@Monomial.Proof.merge (raa ^ 5)
       (rab) (raa ^ 5 * 1) (rab * 1) (rab * (raa ^ 5 * 1)) wbr wbp (@Monomial.Proof.takeR (rab) (raa ^ 5 * 1) 1 (raa ^ 5 * 1) (@Monomial.Proof.right (raa ^ 5 * 1)))))) (@Rules.Scale.linear (2 * raa ^ 5) (raa ^ 5) false 2 0 (@Rules.Scale.left 2 (raa ^ 5) false
       2 1 wbs));
    let wbu := @liftLe false (rad) (rab) waN waM;
    let wbv := sP 1048576 wbj;
    let wbw := @Asym.wideTail false waE 2 (raa) (id evt348);
    let wbx := ((@Rules.log_rules false was).2).1 (@RealTerm.weaken wac was (@chainWS wac waE was waJ (@Asym.wideHead false waE 2 was wbw)));
    let wby := waA.2.2.2.2.2.2.2.2.2.2.1 waP;
    let wbz := ((@Rules.log_rules false (raa ^ 5 * rab)).2).1 (waA.2.2.2.2.1 (waB.1 ((@Rules.nat_rules z).1)) ((@Rules.nat_rules (k (z, m))).1));
    let wbA := wad.1 wbe waq;
    let wbB := @RealTerm.scale kQ2 1;
    let wbC := @Rules.L false waw;
    let wbD := @Asym.wideTail false waE 1 was wbw;
    let wbE := @chainWS wac waE waw waJ (@Asym.wideHead false waE 1 waw wbD);
    let wbF := stack wat (stack waT (stack wbC (stack 1 (@Pack.Slots.nil 83888720))));
    let wbG := step (start wbF);
    let wbH := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wbF;
    let wbI := step (step wbG);
    let wbJ := start (stack wat (stack 1 (@Pack.Slots.nil 680)));
    let wbK := start (stack waE (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wbL := step (step wbK);
    let wbM := @chainWS (@RealTerm.scale 2097152 1) waE wbC (endLE (sP 2097152 (plusW wbL)) (minusW wbK) 0 (sumW (mulW 1048575 (testLE (sM 2 (minusW wbL)) (plusW (step wbK)) (@RealTerm.eqGe 2 (@RealTerm.scale 2 1) (@Rules.Scale.linear 2 1 false 2 0 wbs))))
       (testLE (sM 1048576 (minusW (step wbK))) (plusW wbK) ((@Asym.costSpecs waE 1048576 2 (@Asym.envelopeRight waE waC waD waI)).1))) rfl) (@Asym.wideHead false waE 0 wbC (@Asym.wideTail false waE 0 waw wbD));
    let wbN := @RealTerm.notLe waw wbB (@revLe (@RealTerm.le waw wbB) wbC (@RealTerm.add waT (@RealTerm.scale 64 wat)) (@Rules.compareLe false false false 0 64 waw 1 wbE) (endLT (aP (plusW wbG) (sP 64 (plusW (start wbF)))) (minusW (step wbG)) 9 (sumW (sumW
       (mulW 9 (testLE (minusW wbG) (Pack.zeroP wbH) (@RealTerm.eqLe waT wac wbk))) (mulW 63 (testLT (sM 10 (minusW (start wbF))) (sP 7 (plusW wbI)) (endLT (sP 10 (plusW wbJ)) (sM 7 (minusW (step wbJ))) 9 (testLT (sM 100 (minusW wbJ)) (sP 70 (plusW (step
       wbJ))) wbl) rfl)))) (sumW (mulW 9 (testLT (sM 2097152 (minusW wbI)) (plusW (step wbG)) wbM)) (mulW 20971071 (testLT (Pack.zeroM wbH) (plusW wbI) wal)))) rfl));
    let wbO := start (stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) (stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) (stack 1 (@Pack.Slots.nil 16))));
    let wbP := step (step wbO);
    let wbQ := stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) (stack 1 (@Pack.Slots.nil kQ3));
    let wbR := step (start wbQ);
    let wbS := start (stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) (stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) (stack 1 (@Pack.Slots.nil 1547413243010373634656043016))));
    let wbT := step (step wbS);
    let wbU := start (stack waR (stack (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) (stack 1 (@Pack.Slots.nil 1547413243010373634660499460))));
    let wbV := step (step wbU);
    let wbW := @RealTerm.scale kQ4 1;
    let wbX := start (stack (2 * raa ^ 5 * rab) (stack (raa ^ 5 * rab) (stack 1 (@Pack.Slots.nil 23611652267614343790604))));
    let wbY := step (step wbX);
    let wbZ := start (stack war (stack (raa ^ 5 * rab) (stack 1 (@Pack.Slots.nil 11805826133807176351748))));
    let wca := step (step wbZ);
    let wcb := stack war (stack wau (stack wav (stack 1 (@Pack.Slots.nil kQ5))));
    let wcc := step (start wcb);
    let wcd := step (step wcc);
    let wce := start (stack was (stack 1 (stack wav (@Pack.Slots.nil 180142610684313624))));
    let wcf := step (step wce);
    let wcg := start (stack was (stack waw (stack 1 (@Pack.Slots.nil 36028522141319172))));
    let wch := step (step wcg);
    let wci := start (stack wbC (stack 1 (stack waw (@Pack.Slots.nil 549756076036))));
    let wcj := plusW (step wci);
    let wck := step (step wci);
    let wcl := step (step waz);
    let wcm := step (step wcl);
    let wcn := @Rules.mul_rules false (raa) (rab);
    And.intro (Classical.byContradiction (fun hB183 => endW (sumW (testLT (minusW (start waa)) (Pack.zeroP wab) (@RealTerm.notLe wac (entryBound (z, m) A K * Real.exp (raa * rab)) (@revLe (@RealTerm.le wac (entryBound (z, m) A K * Real.exp (raa * rab))) wac
       (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) (wad.2.2.2.2.1 ((@Rules.nat_rules (nvar (z, m))).1)) (endLT (plusW waf) (Pack.zeroM wag) 3 (sumW (testLT (minusW (start wae)) (Pack.zeroP wag) (endLT (plusW wai) wak 0 (sumW (testLT wak (plusW (step
       wai)) wal) (sumW (testLE (minusW (start wah)) (Pack.zeroP waj) (@RealTerm.weaken (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) wac (@Asym.realNLe 0 (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) hB183))) (testRev (aM
       (minusW wai) (minusW (step wai))) (plusW (start wah)) wam))) rfl)) (testRev (sM 4 (minusW waf)) (plusW (start wae)) (@Rules.Scale.linear (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))
       false 4 0 wan))) rfl)))) (testLT (Pack.zeroM wab) (plusW (start waa)) waq)) rfl)) (Classical.byContradiction (fun hB1526 =>
    let wco := @Asym.realNLe (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) (Real.exp (2 * raa ^ 5 * rab)) hB1526;
    let wcp := @liftLt false (Real.exp (2 * raa ^ 5 * rab)) (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) wco wbn.1;
    let wcq := @chainWS wac (Real.exp (2 * raa ^ 5 * rab)) (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) (@RealTerm.weaken wac (Real.exp (2 * raa ^ 5 * rab)) wbn.1) wco;
    endW (sumW (sumW (sumW (mulW 49 (testLE (minusW (start wax)) (aP (plusW waz) (sP 2 (plusW (step way)))) (@Rules.compareLe false false false 0 2 (raa ^ 5 * rab) (raa * rab) waP (endLE (plusW waX) (sM 4 (minusW waW)) 49 (sumW (sumW (sumW (sumW (mulW 99
       (testLE (minusW wbc) wbd (@liftLe false (rac) (Real.exp (raa * rab)) nv.2 wbe))) (mulW 19807040628566084381206065970989 (testLT wbf wbj wal))) (sumW (mulW 3276799 (testRev wbf (plusW wbh) wbk)) (sumW (mulW 2 (testLT (sM 100 (minusW (step wbg))) (sP 70
       wbj) wbl)) (mulW 99 (testEq (minusW (step waX)) (plusW waX) ((@Rules.exp_false (raa ^ 5 * rab)).2)))))) (sumW (sumW (mulW 199 (testEq (minusW (step waW)) (plusW waW) wap.2)) (sumW (mulW 3276799 (testRev (minusW wbh) (plusW (step wba)) wbm)) (mulW 99
       (testRev (minusW waV) (plusW (step waV)) wbn.2)))) (sumW (mulW 3276799 (testRev (sM 5 (minusW (step waZ))) (plusW wbi) waB.2.2.1)) (sumW (mulW 199 (testEq (minusW wbg) wbo (@Rules.Scale.K2 false))) (mulW 99 (testRev (sM 2 (minusW waX)) (plusW waV)
       wbt)))))) (sumW (sumW (sumW (mulW 99 (testEq (minusW waY) (sP 2 (plusW wbg)) (@Rules.Scale.Kpower false 4 2 2 rfl))) (sumW (mulW 99 (testLE (minusW wbb) (plusW (step waX)) (@liftLe false (entryBound (z, m) A K) (Real.exp (raa ^ 5 * rab)) he.2 he.1)))
       (mulW 3276799 (testLE (minusW (step wba)) (plusW (step wbh)) wbu)))) (sumW (mulW 99 (testLT (minusW (step waV)) (plusW wba) wcp)) (sumW (mulW 16383999 (testLT (sM 65536 (minusW (step waY))) (aP (plusW (step waZ)) wbv) wbx)) (mulW 99 (testEq (minusW
       (step wbb)) (aP (plusW wbb) wbd) (wao.2.2.2.2.2.2.2.2.2.2.1 waq)))))) (sumW (sumW (mulW 3276799 (testRev (aM (minusW wbi) (minusW (step wbh))) (plusW (start waU)) wby)) (sumW (mulW 49 (testLT (sM 65536 (minusW (start waU))) (aP (plusW waX) wbv) wbz))
       (mulW 99 (testEq (minusW (step wbc)) (aP (plusW wbc) (plusW (step wbb))) (wad.2.2.2.2.2.2.2.2.2.2.1 wbA))))) (sumW (mulW 99 (testEq (minusW waZ) (aP (plusW (step wbc)) (plusW waY)) ((@Rules.Scale.lift false (4 * (rac * (entryBound (z, m) A K * Real.exp
       (raa * rab)))) (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) false 4 1 wan rfl).1 wbA))) (sumW (mulW 1073741823999 (testLT (sM kQ2 (minusW (step wbi))) (plusW (step waY)) wbN)) (mulW 99 (testLE (minusW wba) (aP (plusW waZ) (sP 1 wbo))
       (@Rules.compareLe false false false 0 1 (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab)))) wcq (endLE (plusW (step wbO)) (sM 2 (minusW wbO)) 0 (sumW (testEq (minusW (step wbO))
       (aP (plusW wbO) (plusW wbP)) wam) (testLE (minusW wbP) (plusW wbO) (endLE (plusW wbR) (minusW (start wbQ)) 0 (sumW (testLT (sM kQ6 (minusW wbR)) (plusW (start wbQ)) (endLT (sP kQ6 (plusW wbT)) (minusW wbS) 0 (sumW (testLT (sM kQ7 (minusW wbT)) (plusW
       (step wbS)) (endLT (sP kQ7 (plusW wbV)) (minusW (step wbU)) 0 (sumW (mulW 65535 (testLT (sM kQ4 (minusW wbV)) (plusW wbU) (@chainSW wbW waQ waR (@chainSW wbW (2 * raa ^ 5 * rab) waQ (endLT (sP kQ4 (plusW wbY)) (minusW wbX) 0 (sumW (mulW 1 (testLT (sM
       kQ8 (minusW wbY)) (plusW (step wbX)) (endLT (sP kQ8 (plusW wca)) (minusW (step wbZ)) 0 (sumW (mulW 65535 (testLT (sM kQ9 (minusW wca)) (plusW wbZ) (endLT (sP kQ9 (plusW wcd)) (minusW (start wcb)) 0 (sumW (testLT (sM kQ9 (minusW wcd)) (plusW (step wcc))
       (endLT (sP kQ9 (plusW (step wce))) (minusW wcf) 0 (sumW (mulW 4 (testLT (sM kQ10 (minusW (step wce))) (plusW wce) (endLT (sP kQ10 (plusW wch)) (minusW wcg) 0 (sumW (mulW 65535 (testLT (sM kQ11 (minusW wch)) (plusW (step wcg)) (endLT (sP kQ11 wcj)
       (minusW wck) 0 (sumW (mulW 65535 (testLT (sM 2097152 (minusW (step wci))) (plusW wci) wbM)) (testLT (sM 65536 (minusW wci)) (aP (plusW wck) (sP 1048576 wcj)) (((@Rules.log_rules false waw).2).1 (@RealTerm.weaken wac waw wbE)))) rfl))) (testLT (sM 65536
       (minusW (step wcg))) (aP (plusW wcg) (sP 1048576 (plusW wch))) wbx)) rfl))) (testRev (sM 5 (minusW wce)) (plusW wcf) waB.2.2.1)) rfl)) (sumW (testLE (Pack.zeroM (Pack.Env.mk kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 1)))) wcb)) (plusW wcc)
       (@chainWW wac waS wau (@chainWW wac waT waS (@RealTerm.eqGe waT wac wbk) (@RealTerm.eqGe waS waT wbm)) wbu)) (testRev (aM (minusW (step wcc)) (minusW wcc)) (plusW (start wcb)) wby))) rfl))) (testLT (sM 65536 (minusW wbZ)) (aP (plusW (step wbZ)) (sP
       1048576 (plusW wca))) wbz)) rfl))) (testRev (sM 2 (minusW (step wbX))) (plusW wbX) wbt)) rfl) (@RealTerm.eqGe waQ (2 * raa ^ 5 * rab) wbn.2)) (@RealTerm.weaken waQ waR wcp)))) (testLT (sM 65536 (minusW wbU)) (aP (plusW (step wbU)) (sP 1048576 (plusW
       wbV))) (((@Rules.log_rules false (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1)).2).1 (@RealTerm.weaken wac (4 * (rac * (entryBound (z, m) A K * Real.exp (raa * rab))) + 1) wcq)))) rfl)) (testEq (minusW (step wbS)) (aP (plusW wbS)
       (plusW wbT)) wam)) rfl)) (mulW 386853310752593408664010749 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 1)) wbQ)) (plusW wbR) wal))) rfl))) rfl))))))))) rfl)))) (mulW 241785163922925834731519929 (testLT (Pack.zeroM (Pack.Env.mk kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))) wax)) (plusW wcl) wal))) (sumW (testLT (sM 100 (minusW (step way))) (sP 70 (plusW wcl)) wbl) (mulW 49 (testRev (sM 5 (minusW way)) (plusW
       (step wcl)) waB.2.2.1)))) (sumW (sumW (mulW 199 (testLT (sM 65536 (minusW wcm)) (aP (plusW way) (sP 1048576 (plusW wcl))) wbx)) (mulW 49 (testEq (minusW waz) (aP (plusW way) (plusW (step waz))) (wcn.2.2.2.2.2.2.2.2.2.2.1 (wcn.1 waK waO))))) (sumW (mulW
       49 (testRev (aM (minusW (step wcl)) (minusW (step waz))) (plusW (start wax)) wby)) (mulW 13107199 (testLT (sM kQ2 (minusW wcl)) (plusW wcm) wbN))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

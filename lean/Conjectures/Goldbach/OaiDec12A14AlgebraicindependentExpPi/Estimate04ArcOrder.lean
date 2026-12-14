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
-- Arithmetic certificate for arcOrder. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 270216149448786028
private abbrev kQ1 : ℕ := 21474836479

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_arcOrder
    (z : ℕ)
    (m : ℕ)
    (evt455 : Asym.Wide true (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))) 3 (rc m))
    (evt482 : Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 (rc z)) :
    (rc ((z ^ 40) ^ 2 * (m * 2 ^ m))) * ((rc (z ^ 40)))⁻¹ ^ 2 ≤ Real.sqrt (rc z) * (rc z) ^ 2 * (rc (m * 2 ^ m)) := by
  exact (
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc m);
    let rac := (rc ((z ^ 40) ^ 2));
    let rad := (rc 2);
    let rae := (rc (2 ^ m));
    let raf := (rc (z ^ 40));
    let rag := (rc count9);
    let rah := (rc ((z ^ 40) ^ 2 * count9));
    let waa := @Rules.L true (max 0 raa);
    let wab := @Rules.L true (raa);
    let wac := @Rules.L true wab;
    let wad := @Rules.L true wac;
    let wae := @Asym.costOf 1048576 1;
    let waf := @Asym.costOf 1048576 2;
    let wag := @Asym.envelope wae waf;
    let wah := @Rules.L true 2;
    let wai := stack (@Rules.L true (raf ^ 2)) (stack waa (stack (1 / 2 * Rules.L true (max 0 raa)) (stack (@Rules.L true (max 0 raa ^ (1 / 2))) (stack (@Rules.L true (raf)) (stack (@Rules.L true (rac * rag)) (stack (@Rules.L true (rab * rae)) (stack (@Rules.L
       true ((raf)⁻¹)) (stack (@Rules.L true (raa ^ 2)) (stack (@Rules.L true ((raf)⁻¹ ^ 2)) (stack (@Rules.L true (rah)) (stack (@Rules.L true (rah * (raf)⁻¹ ^ 2)) (stack (@Rules.L true (rag)) (stack (@Rules.L true (√raa * raa ^ 2)) (stack (@Rules.L true
       (√raa * raa ^ 2 * rag)) (stack (@Rules.Scale.K true 2 1) (stack (@Rules.Scale.K true 1 2) (stack (@Rules.L true waa) (stack wad (stack (@Rules.L true (1 / 2 * Rules.L true (max 0 raa))) (stack wac (stack (@Rules.L true (rab * rad ^ m * raf ^ 2)) (stack
       wab (stack wag (stack wah (stack 2 (stack (@Rules.L true (rab * rad ^ m)) (stack (@Rules.L true (raa ^ 2 * max 0 raa ^ (1 / 2))) (stack 1 (@Pack.Slots.nil kQ0)))))))))))))))))))))))))))));
    let waj := step (start wai);
    let wak := step (step waj);
    let wal := step (step wak);
    let wam := step (step wal);
    let wan := step (step wam);
    let wao := step (step wan);
    let wap := step (step wao);
    let waq := step (step wap);
    let war := step (step waq);
    let was := step (step war);
    let wat := step (step was);
    let wau := step (step wat);
    let wav := step (step wau);
    let waw := @Rules.mul_rules true (rab * rad ^ m) (raf ^ 2);
    let wax := @RealTerm.zero;
    let way := @Asym.costOf 1048576 wag;
    let waz := @Pack.Slots.nil 4194308;
    let waA := stack way (stack wag waz);
    let waB := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waA;
    let waC := step (start waA);
    let waD := stack wag (stack 1 waz);
    let waE := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waD;
    let waF := step (start waD);
    let waG := @Rules.one_rule;
    let waH := @RealTerm.reflex wag;
    let waI := endLT (Pack.zeroP waE) (minusW (start waD)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waE) (plusW waF) waG)) (testLE (sM 1048576 (minusW waF)) (plusW (start waD)) ((@Asym.costSpecs wag 1048576 1 (@Asym.envelopeLeft wag wae waf waH)).1))) rfl;
    let waJ := @chainWS wax way (rab) (@RealTerm.weaken wax way (endLT (Pack.zeroP waB) (minusW (start waA)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waB) (plusW waC) waI)) (testLE (sM 1048576 (minusW waC)) (plusW (start waA)) ((@Asym.costSpecs way 1048576
       wag (@RealTerm.reflex way)).1))) rfl)) (@Asym.wideHead true way 3 (rab) (id evt455));
    let waK := (@Rules.npowTwo (rad) m (Eq.refl rad)).1;
    let waL := (@Rules.npowLit true (raf) 2 rfl).2;
    let waM := @RealTerm.weaken wax wag waI;
    let waN := @chainWS wax wag (raa) waM (@Asym.wideHead true wag 3 (raa) (id evt482));
    let waO := step (step wav);
    let waP := plusW (step waO);
    let waQ := @Asym.wideTail true wag 2 (raa) (id evt482);
    let waR := @Asym.wideTail true wag 1 wab waQ;
    let waS := @Rules.Scale.nat 2;
    let waT := @Rules.nat_mul m (2 ^ m);
    let waU := (@Rules.npowLit true (raa) 2 rfl).2;
    let waV := minusW (step waj);
    let waW := @Rules.Scale.left (1 / 2) waa false 1 2 (@Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one waS);
    let waX := @Rules.Scale.linear (1 / 2 * Rules.L true (max 0 raa)) waa false 1 1 waW;
    let waY := @Monomial.Proof.single (raa ^ 2);
    let waZ := @Monomial.Proof.single (√raa);
    let wba := @Monomial.Proof.dist (raa ^ 2) (√raa) (max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) (@Monomial.Proof.join (raa ^ 2 * √raa) (√raa * raa ^ 2) (√raa * (raa ^ 2 * 1)) (@Monomial.Proof.merge (raa ^ 2) (√raa) (raa ^ 2 * 1)
       (√raa * 1) (√raa * (raa ^ 2 * 1)) waY waZ (@Monomial.Proof.takeR (√raa) (raa ^ 2 * 1) 1 (raa ^ 2 * 1) (@Monomial.Proof.right (raa ^ 2 * 1)))) (@Monomial.Proof.merge (√raa) (raa ^ 2) (√raa * 1) (raa ^ 2 * 1) (√raa * (raa ^ 2 * 1)) waZ waY
       (@Monomial.Proof.takeL (√raa) 1 (raa ^ 2 * 1) (raa ^ 2 * 1) (@Monomial.Proof.left (raa ^ 2 * 1))))) (@Monomial.Proof.rfl' (raa ^ 2 * max 0 raa ^ (1 / 2))) (@Rules.sqrt_rule (raa));
    let wbb := @Rules.nat_pow 2 m;
    let wbc := @Monomial.Proof.single (rab);
    let wbd := @Monomial.Proof.single (rac);
    let wbe := @Monomial.Proof.merge (rab) (rac) (rab * 1) (rac * 1) (rab * (rac * 1)) wbc wbd (@Monomial.Proof.takeL (rab) 1 (rac * 1) (rac * 1) (@Monomial.Proof.left (rac * 1)));
    let wbf := @Monomial.Proof.single (rae);
    let wbg := @Monomial.Proof.takeR (rae) (rac * 1) 1 (rac * 1) (@Monomial.Proof.right (rac * 1));
    let wbh := @Monomial.Proof.single (rad ^ m);
    let wbi := @Monomial.Proof.left (rad ^ m * 1);
    let wbj := @Rules.rpow_rules true (max 0 raa) (1 / 2);
    let wbk := @Rules.max_rules 0 (raa);
    let wbl := @Rules.compareEq true (max 0 raa) (raa) (wbk.2.2.1 ((@Rules.nat_rules z).1));
    let wbm := sP 1048576 waP;
    let wbn := @Rules.mul_rules true (raa ^ 2) (max 0 raa ^ (1 / 2));
    let wbo := wbn.1 (waU.1 waN) (wbj.2.1 (@chainSW wax (raa) (max 0 raa) waN wbk.2.1));
    let wbp := @chainSW wax wab waa (@chainWS wax wag wab waM (@Asym.wideHead true wag 2 wab waQ)) (@RealTerm.eqGe waa wab wbl);
    let wbq := stack (1 / 2 * Rules.L true (max 0 raa)) (stack waa (@Pack.Slots.nil 12));
    let wbr := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbq;
    let wbs := step (start wbq);
    let wbt := @Rules.mul_rules true (√raa * raa ^ 2) (rag);
    let wbu := @RealTerm.eqGe (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) wba;
    let wbv := wbt.1 (@chainSW wax (raa ^ 2 * max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) wbo wbu) (@chainSW wax (rab * rae) (rag) ((@Rules.mul_rules true (rab) (rae)).1 waJ (@chainSW wax (rad ^ m) (rae) waK (@RealTerm.eqGe (rae) (rad ^ m) wbb))) (@RealTerm.eqGe
       (rag) (rab * rae) waT));
    Classical.byContradiction (fun hB886 =>
    let wbw := @Asym.realNLe (rah * (raf)⁻¹ ^ 2) (√raa * raa ^ 2 * rag) hB886;
    endW (sumW (sumW (sumW (sumW (testEq (minusW wat) (aP (plusW (step wav)) (plusW (start wai))) (waw.2.2.2.2.2.2.2.2.2.2.1 (waw.1 ((@Rules.mul_rules true (rab) (rad ^ m)).1 waJ waK) (waL.1 (@chainSW wax (raa ^ 40) (raf) (((@Rules.npowLit true (raa) 40
       rfl).2).1 waN) (@RealTerm.eqGe (raf) (raa ^ 40) (@Rules.nat_pow z 40))))))) (sumW (mulW 45035652670750719 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))))))))))))))))) wai)) waP waG)) (mulW kQ1 (testLT (minusW wau) (plusW (step war)) (@Asym.wideHead true wag 0 wad (@Asym.wideTail true wag 0 wac waR)))))) (sumW (sumW (mulW 22517998136852479 (testRev (sM 2 (minusW
       (step waO))) (plusW wav) (@Rules.Scale.linear 2 1 false 2 0 waS))) (mulW 327679 (testEq (minusW (step wau)) waP (@Rules.Scale.linear wah 1 false 1 0 @Rules.Scale.logTwo)))) (sumW (testRev (minusW (step wal)) (plusW (step wao)) (@Rules.compareEq true
       (rag) (rab * rae) waT)) (testEq (minusW (step wan)) (plusW wal) (@Rules.compareEq true (rah) (rac * rag) (@Rules.nat_mul ((z ^ 40) ^ 2) count9)))))) (sumW (sumW (testEq (minusW wan) (sP 2 (plusW wam)) ((((@Rules.npowLit true ((raf)⁻¹) 2 rfl).2).2).1))
       (sumW (testRev (sM 2 (minusW (step wat))) (plusW (step wam)) waU.2.1) (mulW 1 (testEq (minusW wam) (minusW (step wak)) ((@Rules.inv_rules true (raf)).1))))) (sumW (sumW (mulW 1 (testEq (sM 2 waV) (plusW waj) waX)) (testEq (minusW (start wai)) (sP 2
       (plusW (step wak))) waL.2.1)) (sumW (testRev (minusW waO) (plusW wap) (@Rules.compareEq true (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) wba)) (testRev (minusW (step wav)) (plusW (step wal)) (@Rules.compareEq true (rab * rae) (rab * rad ^ m)
       (@Monomial.Proof.dist (rab) (rae) (rad ^ m) (rab * rae) (rab * rad ^ m) (@Monomial.Proof.rfl' (rab * rae)) (@Monomial.Proof.rfl' (rab * rad ^ m)) wbb))))))) (sumW (sumW (sumW (testEq (minusW wal) (plusW wat) (@Rules.compareEq true (rac * rag) (rab * rad
       ^ m * raf ^ 2) (@eqComp (rac * rag) (rab * rac * rad ^ m) (rab * rad ^ m * raf ^ 2) (@eqFlip (rab * rac * rad ^ m) (rac * rag) (@eqFlip (rac * rag) (rab * rac * rad ^ m) (@eqComp (rac * rag) (rac * (rab * rae)) (rab * rac * rad ^ m) (@eqFlip (rac * (rab
       * rae)) (rac * rag) (@eqFlip (rac * rag) (rac * (rab * rae)) (@Monomial.Proof.dist (rac) (rag) (rab * rae) (rac * rag) (rac * (rab * rae)) (@Monomial.Proof.rfl' (rac * rag)) (@Monomial.Proof.rfl' (rac * (rab * rae))) waT))) (@Monomial.Proof.dist (rab *
       rac) (rae) (rad ^ m) (rac * (rab * rae)) (rab * rac * rad ^ m) (@Monomial.Proof.join (rab * rac * rae) (rac * (rab * rae)) (rab * (rae * (rac * 1))) (@Monomial.Proof.merge (rab * rac) (rae) (rab * (rac * 1)) (rae * 1) (rab * (rae * (rac * 1))) wbe wbf
       (@Monomial.Proof.takeL (rab) (rac * 1) (rae * 1) (rae * (rac * 1)) wbg)) (@Monomial.Proof.merge (rac) (rab * rae) (rac * 1) (rab * (rae * 1)) (rab * (rae * (rac * 1))) wbd (@Monomial.Proof.merge (rab) (rae) (rab * 1) (rae * 1) (rab * (rae * 1)) wbc wbf
       (@Monomial.Proof.takeL (rab) 1 (rae * 1) (rae * 1) (@Monomial.Proof.left (rae * 1)))) (@Monomial.Proof.takeR (rab) (rac * 1) (rae * 1) (rae * (rac * 1)) wbg))) (@Monomial.Proof.rfl' (rab * rac * rad ^ m)) wbb)))) (@Monomial.Proof.dist (rab * rad ^ m)
       (rac) (raf ^ 2) (rab * rac * rad ^ m) (rab * rad ^ m * raf ^ 2) (@Monomial.Proof.join (rab * rad ^ m * rac) (rab * rac * rad ^ m) (rab * (rac * (rad ^ m * 1))) (@Monomial.Proof.merge (rab * rad ^ m) (rac) (rab * (rad ^ m * 1)) (rac * 1) (rab * (rac *
       (rad ^ m * 1))) (@Monomial.Proof.merge (rab) (rad ^ m) (rab * 1) (rad ^ m * 1) (rab * (rad ^ m * 1)) wbc wbh (@Monomial.Proof.takeL (rab) 1 (rad ^ m * 1) (rad ^ m * 1) wbi)) wbd (@Monomial.Proof.takeL (rab) (rad ^ m * 1) (rac * 1) (rac * (rad ^ m * 1))
       (@Monomial.Proof.takeR (rac) (rad ^ m * 1) 1 (rad ^ m * 1) (@Monomial.Proof.right (rad ^ m * 1))))) (@Monomial.Proof.merge (rab * rac) (rad ^ m) (rab * (rac * 1)) (rad ^ m * 1) (rab * (rac * (rad ^ m * 1))) wbe wbh (@Monomial.Proof.takeL (rab) (rac * 1)
       (rad ^ m * 1) (rac * (rad ^ m * 1)) (@Monomial.Proof.takeL (rac) 1 (rad ^ m * 1) (rad ^ m * 1) wbi)))) (@Monomial.Proof.rfl' (rab * rad ^ m * raf ^ 2)) (@Rules.nat_pow (z ^ 40) 2))))) (sumW (mulW 327679 (testRev (nM (plusW waq)) (plusW (step waq))
       (@Rules.Scale.Kinv true 2))) (mulW 327679 (testEq (minusW waq) (plusW (step wau)) (@Rules.Scale.K2 true))))) (sumW (sumW (mulW kQ1 (testLE (sM 1048576 (minusW wav)) (plusW wau) ((@Asym.costSpecs wag 1048576 2 (@Asym.envelopeRight wag wae waf waH)).1)))
       (testRev waV (plusW wak) (wbj.2.2.1 wbk.1))) (sumW (mulW 1 (testEq (minusW waj) (plusW (step wat)) wbl)) (mulW 327679 (testRev (minusW (step was)) (plusW war) (@Rules.compareEq true waa wab wbl)))))) (sumW (sumW (mulW 327679 (testLT (sM 65536 (minusW
       (step war))) (aP (plusW (step was)) wbm) (((@Rules.log_rules true wac).2).1 (@RealTerm.weaken wax wac (@chainWS wax wag wac waM (@Asym.wideHead true wag 1 wac waR)))))) (sumW (testRev (aM (minusW (step wam)) (minusW wak)) (plusW waO)
       (wbn.2.2.2.2.2.2.2.2.2.2.1 wbo)) (mulW 327679 (testRev (aM (minusW war) (minusW (step waq))) (plusW was) ((@Rules.Scale.lift true (1 / 2 * Rules.L true (max 0 raa)) waa false 1 2 waW rfl).1 wbp))))) (sumW (sumW (mulW 4 (testLT (sM 65536 (minusW was))
       (aP (plusW (step waj)) wbm) (((@Rules.log_rules true (1 / 2 * Rules.L true (max 0 raa))).2).1 (@RealTerm.weaken wax (1 / 2 * Rules.L true (max 0 raa)) (endLT (Pack.zeroP wbr) (minusW (start wbq)) 1 (sumW (testLT (Pack.zeroM wbr) (plusW wbs) wbp)
       (testRev (minusW wbs) (sP 2 (plusW (start wbq))) waX)) rfl))))) (testRev (aM (minusW wap) (minusW (step wao))) (plusW (step wap)) (wbt.2.2.2.2.2.2.2.2.2.2.1 wbv))) (sumW (testLT (minusW (step wap)) (plusW wao) (@liftLt true (√raa * raa ^ 2 * rag) (rah *
       (raf)⁻¹ ^ 2) wbw wbv)) (testEq (minusW wao) (aP (plusW (step wan)) (plusW wan)) ((((((((((((@Rules.mul_rules true (rah) ((raf)⁻¹ ^ 2)).2).2).2).2).2).2).2).2).2).2).1 (@chainWS wax (√raa * raa ^ 2 * rag) (rah * (raf)⁻¹ ^ 2) (wbt.2.2.2.2.1 (@chainWW wax
       (raa ^ 2 * max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) (wbn.2.2.2.2.1 ((@Rules.powEvenRules (raa) 2 (@Rules.powEven 1)).1) (wbj.1 wbk.1)) wbu) ((@Rules.nat_rules count9).1)) wbw)))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

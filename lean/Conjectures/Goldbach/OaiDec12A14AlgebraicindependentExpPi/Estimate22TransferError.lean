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
-- Arithmetic certificate for transferError. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 20309953769525770136164783600
private abbrev kQ1 : ℕ := 77974166302399272236594884293198049403744178734314401294240
private abbrev kQ2 : ℕ := 18446744073709551616
private abbrev kQ3 : ℕ := 515393454079
private abbrev kQ4 : ℕ := 2213631806757383700479
private abbrev kQ5 : ℕ := 152119619446533676801360952033259

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_transferError
    (V : ℕ → ℝ)
    (a0 : ℝ)
    (z : ℕ)
    (m : ℕ)
    (he : 0 < jetErr (a0 * ((rc (D (z, m))) + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) ∧ jetErr (a0 * ((rc (D (z, m))) + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) ^ 2)
    (ho : 0 < outer (z, m) (V z) ∧ outer (z, m) (V z) ≤ Real.exp ((rc z) * (rc (m * 2 ^ m))))
    (evt306 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 (rc z))
    (evt354 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))) (@Asym.costOf 1048576 ((Nat.cast (z ^ 53) : ℝ) * (Nat.cast z : ℝ) ^ 53))) 3 (rc m)) :
    (rc (z ^ 53 * (z ^ 53 * (m * 2 ^ m)) * 2 ^ m)) * (Real.exp ((rc z) * (rc (m * 2 ^ m))) * jetErr (a0 * ((rc (D (z, m))) + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z)) ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) / 2 := by
  exact (
    let count1 : ℕ := z ^ 53 * (z ^ 53 * (m * 2 ^ m)) * 2 ^ m;
    let count2 : ℕ := z ^ 53 * (z ^ 53 * (m * 2 ^ m));
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc count9);
    let rac := (rc (z ^ 53));
    let rad := (rc m);
    let rae := (rc (2 ^ m));
    let raf := (rc (z ^ 53 * count9));
    let rag := (rc 2);
    let rah := (rc (D (z, m)));
    let waa := @Rules.L false (raa * rab);
    let wab := @Rules.L false (rag ^ m);
    let wac := @Rules.L false (raa * rad);
    let wad := @Rules.L false (raa * rad * rag ^ m);
    let wae := @Rules.L false (rad * rag ^ m);
    let waf := @Rules.L false (rad);
    let wag := @Rules.L false (rad * rae);
    let wah := @Rules.L false (raa);
    let wai := @Rules.L false wah;
    let waj := @Rules.L false 2;
    let wak := stack waa (stack wab (stack wac (stack wad (stack (@Rules.L false (raa ^ 43 * (rad * rae))) (stack wae (stack (@Rules.L false (raa ^ 43)) (stack waf (stack wag (stack wai (stack wah (stack waj (stack 1 (@Pack.Slots.nil kQ0)))))))))))));
    let wal := step (start wak);
    let wam := step (step wal);
    let wan := step (step wam);
    let wao := step (step wan);
    let wap := step (step wao);
    let waq := step (step wap);
    let war := @Rules.mul_rules false (raa ^ 43) (rad * rae);
    let was := (@Rules.npowLit false (raa) 43 rfl).2;
    let wat := @RealTerm.zero;
    let wau := @Asym.costOf 1048576 1;
    let wav := @Asym.costOf 1048576 2;
    let waw := @Asym.envelope wau wav;
    let wax := @Pack.Slots.nil 4194308;
    let way := stack waw (stack 1 wax);
    let waz := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) way;
    let waA := step (start way);
    let waB := @Rules.one_rule;
    let waC := @RealTerm.reflex waw;
    let waD := endLT (Pack.zeroP waz) (minusW (start way)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waz) (plusW waA) waB)) (testLE (sM 1048576 (minusW waA)) (plusW (start way)) ((@Asym.costSpecs waw 1048576 1 (@Asym.envelopeLeft waw wau wav waC)).1))) rfl;
    let waE := @RealTerm.weaken wat waw waD;
    let waF := @chainWS wat waw (raa) waE (@Asym.wideHead false waw 3 (raa) (id evt306));
    let waG := @Asym.costOf 1048576 waw;
    let waH := @Asym.costOf 1048576 (rac * raa ^ 53);
    let waI := @Asym.envelope waG waH;
    let waJ := stack waI (stack waw wax);
    let waK := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waJ;
    let waL := step (start waJ);
    let waM := @RealTerm.reflex waI;
    let waN := @RealTerm.weaken wat waI (endLT (Pack.zeroP waK) (minusW (start waJ)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waK) (plusW waL) waD)) (testLE (sM 1048576 (minusW waL)) (plusW (start waJ)) ((@Asym.costSpecs waI 1048576 waw (@Asym.envelopeLeft
       waI waG waH waM)).1))) rfl);
    let waO := @chainWS wat waI (rad) waN (@Asym.wideHead false waI 3 (rad) (id evt354));
    let waP := (@Rules.pow_rules false (rag) m).2;
    let waQ := @Pack.Slots.nil 12;
    let waR := stack 2 (stack 1 waQ);
    let waS := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waR;
    let waT := step (start waR);
    let waU := @Rules.Scale.nat 2;
    let waV := @Rules.Scale.linear 2 1 false 2 0 waU;
    let waW := waP.1 (endLT (Pack.zeroP waS) (minusW (start waR)) 0 (sumW (mulW 1 (testLT (Pack.zeroM waS) (plusW waT) waB)) (testRev (sM 2 (minusW waT)) (plusW (start waR)) waV)) rfl);
    let waX := @Rules.nat_pow 2 m;
    let waY := (@Rules.mul_rules false (rad) (rae)).1 waO (@chainSW wat (rag ^ m) (rae) waW (@RealTerm.eqGe (rae) (rag ^ m) waX));
    let waZ := war.1 (was.1 waF) waY;
    let wba := @Rules.L false waf;
    let wbb := @Rules.L false wba;
    let wbc := @Rules.L false 1;
    let wbd := stack (@Rules.L false waj) (stack (@Rules.L false (rad * Rules.L false rag)) (stack (rad * Rules.L false rag) (stack wab (stack (@Rules.L false (rac)) (stack (@Rules.L false (rac * raf)) (stack wag (stack (@Rules.L false (jetErr (a0 * (rah + 1))
       (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m))) (stack (@Rules.L false (rae)) (stack (@Rules.Scale.K false 2 1) (stack (@Rules.L false ((rc count2))) (stack (@Rules.Scale.K false 1 2) (stack (@Rules.L false ((rc count2) * rae)) (stack
       (@Rules.L false (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹)) (stack (raa ^ 43 * rab) (stack (@Rules.L false (rac * raa ^ 53)) (stack (@Rules.L false (rac * raa ^ 53 * (rad * rae))) (stack (@Rules.L false (outer (z, m) (V z))) (stack (rac * raa ^ 53) (stack
       (@Rules.L false (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m))) (stack (-(raa ^ 43 * rab)) (stack waa (stack (@Rules.L false (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z,
       m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z))) (stack (@Rules.L false ((rc count1))) (stack (@Rules.L false ((rc count1) * (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m))
       (2 ^ m) * outer (z, m) (V z)))) (stack wac (stack (@Rules.L false (Real.exp (-(raa ^ 43 * rab)))) (stack wad (stack (@Rules.L false (Real.exp (-(raa ^ 43 * rab)) ^ 2)) (stack (raa * rab) (stack (@Rules.L false (Real.exp (raa * rab))) (stack wae (stack
       wbb (stack wba (stack waf (stack waI (stack wai (stack wah (stack (raa ^ 43 * (rad * rae)) (stack waj (stack wbc (stack (@Rules.L false (raa ^ 53)) (stack 1 (@Pack.Slots.nil kQ1)))))))))))))))))))))))))))))))))))))))))));
    let wbe := step (start wbd);
    let wbf := step (step wbe);
    let wbg := step (step wbf);
    let wbh := step (step wbg);
    let wbi := step (step wbh);
    let wbj := step (step wbi);
    let wbk := step (step wbj);
    let wbl := step (step wbk);
    let wbm := step (step wbl);
    let wbn := step (step wbm);
    let wbo := step (step wbn);
    let wbp := step (step wbo);
    let wbq := step (step wbp);
    let wbr := step (step wbq);
    let wbs := step (step wbr);
    let wbt := step (step wbs);
    let wbu := step (step wbt);
    let wbv := step (step wbu);
    let wbw := step (step wbv);
    let wbx := plusW (step wbs);
    let wby := Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up
       kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1
       (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 1))))))))))))))))))))))))))))))))))))))))))) wbd);
    let wbz := step (step wbw);
    let wbA := step (step wbz);
    let wbB := plusW (step wbA);
    let wbC := @Rules.log_one_rule false;
    let wbD := @Rules.log_two_false;
    let wbE := @Asym.wideTail false waI 2 (rad) (id evt354);
    let wbF := @Asym.wideTail false waI 1 waf wbE;
    let wbG := @Rules.exp_false (raa * rab);
    let wbH := minusW (step wbq);
    let wbI := @Rules.exp_false (-(raa ^ 43 * rab));
    let wbJ := @Rules.nat_mul count2 (2 ^ m);
    let wbK := @Rules.nat_pow z 53;
    let wbL := (@Rules.npowLit false (raa) 53 rfl).2;
    let wbM := @Rules.compareEq false (rad * rae) (rad * rag ^ m) (@Monomial.Proof.dist (rad) (rae) (rag ^ m) (rad * rae) (rad * rag ^ m) (@Monomial.Proof.rfl' (rad * rae)) (@Monomial.Proof.rfl' (rad * rag ^ m)) waX);
    let wbN := @Rules.nat_mul m (2 ^ m);
    let wbO := @Monomial.Proof.single (raa);
    let wbP := @Monomial.Proof.single (rad);
    let wbQ := @Monomial.Proof.single (rae);
    let wbR := @Monomial.Proof.takeL (rad) 1 (rae * 1) (rae * 1) (@Monomial.Proof.left (rae * 1));
    let wbS := @Rules.compareEq false (raa * rab) (raa * rad * rag ^ m) (@eqComp (raa * rab) (raa * (rad * rae)) (raa * rad * rag ^ m) (@eqFlip (raa * (rad * rae)) (raa * rab) (@eqFlip (raa * rab) (raa * (rad * rae)) (@Monomial.Proof.dist (raa) (rab) (rad *
       rae) (raa * rab) (raa * (rad * rae)) (@Monomial.Proof.rfl' (raa * rab)) (@Monomial.Proof.rfl' (raa * (rad * rae))) wbN))) (@Monomial.Proof.dist (raa * rad) (rae) (rag ^ m) (raa * (rad * rae)) (raa * rad * rag ^ m) (@Monomial.Proof.join (raa * rad * rae)
       (raa * (rad * rae)) (raa * (rad * (rae * 1))) (@Monomial.Proof.merge (raa * rad) (rae) (raa * (rad * 1)) (rae * 1) (raa * (rad * (rae * 1))) (@Monomial.Proof.merge (raa) (rad) (raa * 1) (rad * 1) (raa * (rad * 1)) wbO wbP (@Monomial.Proof.takeL (raa) 1
       (rad * 1) (rad * 1) (@Monomial.Proof.left (rad * 1)))) wbQ (@Monomial.Proof.takeL (raa) (rad * 1) (rae * 1) (rad * (rae * 1)) wbR)) (@Monomial.Proof.merge (raa) (rad * rae) (raa * 1) (rad * (rae * 1)) (raa * (rad * (rae * 1))) wbO (@Monomial.Proof.merge
       (rad) (rae) (rad * 1) (rae * 1) (rad * (rae * 1)) wbP wbQ wbR) (@Monomial.Proof.takeL (raa) 1 (rad * (rae * 1)) (rad * (rae * 1)) (@Monomial.Proof.left (rad * (rae * 1)))))) (@Monomial.Proof.rfl' (raa * rad * rag ^ m)) waX));
    let wbT := @Monomial.Proof.single (raf);
    let wbU := @Monomial.Proof.single (rac);
    let wbV := @Monomial.Proof.single (raa ^ 53);
    let wbW := @Monomial.Proof.right (raa ^ 53 * 1);
    let wbX := @Monomial.Proof.left (raa ^ 53 * 1);
    let wbY := @Monomial.Proof.single (rab);
    let wbZ := @Rules.Scale.right (Real.exp (-(raa ^ 43 * rab))) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1 waU);
    let wca := stack (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (stack (Real.exp (-(raa ^ 43 * rab))) waQ);
    let wcb := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wca;
    let wcc := step (start wca);
    let wcd := endLT (Pack.zeroP wcb) (minusW (start wca)) 1 (sumW (testLT (Pack.zeroM wcb) (plusW wcc) wbI.1) (testRev (minusW wcc) (sP 2 (plusW (start wca))) (@Rules.Scale.linear (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (Real.exp (-(raa ^ 43 * rab))) false 1 1
       wbZ))) rfl;
    let wce := sP 1048576 wbB;
    let wcf := @Asym.wideTail false waw 2 (raa) (id evt306);
    let wcg := ((@Rules.log_rules false wah).2).1 (@RealTerm.weaken wat wah (@chainWS wat waw wah waE (@Asym.wideHead false waw 2 wah wcf)));
    let wch := plusW (step wbu);
    let wci := @Rules.mul_rules false (Real.exp (raa * rab)) (jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m));
    let wcj := wci.1 wbG.1 he.1;
    let wck := minusW (step wbu);
    let wcl := @Rules.mul_rules false (rad) (@Rules.L false (rag));
    let wcm := wcl.2.2.2.2;
    let wcn := stack waj (stack 1 (@Pack.Slots.nil 676));
    let wco := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wcn;
    let wcp := step (start wcn);
    let wcq := endLT (Pack.zeroP wco) (minusW (start wcn)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wco) (plusW wcp) (@RealTerm.weaken wat 1 waB))) (testLT (sM 69 (minusW wcp)) (sP 100 (plusW (start wcn))) wbD.1)) rfl;
    let wcr := @Rules.mul_rules false (rad) (rag ^ m);
    let wcs := wcr.2.2.2.2.2.2.2.2.2.2.1 (wcr.1 waO waW);
    let wct := @Rules.mul_rules false (raa) (rad);
    let wcu := wct.1 waF waO;
    let wcv := wct.2.2.2.2.2.2.2.2.2.2.1 wcu;
    let wcw := @Rules.mul_rules false (rac) (raa ^ 53);
    let wcx := wcw.2.2.2.2;
    let wcy := (@Rules.nat_rules (z ^ 53)).1;
    let wcz := ((((((@Rules.mul_rules false ((rc count1)) (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z))).2).2).2).2).2).2;
    let wcA := @Rules.mul_rules false (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m)) (outer (z, m) (V z));
    let wcB := wcA.1 wcj ho.1;
    let wcC := @Rules.mul_rules false (raa * rad) (rag ^ m);
    let wcD := wcC.2.2.2.2.2.2.2.2.2.2.1 (wcC.1 wcu waW);
    let wcE := wcw.1 (@chainSW wat (raa ^ 53) (rac) (wbL.1 waF) (@RealTerm.eqGe (rac) (raa ^ 53) wbK)) (wbL.1 waF);
    let wcF := @RealTerm.le ((rc count1)) wat;
    let wcG := @Rules.mul_rules false (rac * raa ^ 53) (rad * rae);
    let wcH := stack waj (stack 1 (@Pack.Slots.nil 1352));
    let wcI := step (start wcH);
    let wcJ := @RealTerm.scale kQ2 1;
    let wcK := @Rules.L false wai;
    let wcL := @Asym.wideTail false waw 1 wah wcf;
    let wcM := stack wcK (stack waj (stack wbc (stack 1 (@Pack.Slots.nil 83888720))));
    let wcN := step (start wcM);
    let wcO := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wcM;
    let wcP := step (step wcN);
    let wcQ := start (stack waj (stack 1 (@Pack.Slots.nil 680)));
    let wcR := start (stack waw (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wcS := step (step wcR);
    let wcT := @RealTerm.notLe wai wcJ (@revLe (@RealTerm.le wai wcJ) wcK (@RealTerm.add wbc (@RealTerm.scale 64 waj)) (@Rules.compareLe false false false 0 64 wai 1 (@chainWS wat waw wai waE (@Asym.wideHead false waw 1 wai wcL))) (endLT (aP (plusW (step wcN))
       (sP 64 (plusW wcN))) (minusW (start wcM)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step wcN)) (Pack.zeroP wcO) (@RealTerm.eqLe wbc wat wbC))) (mulW 63 (testLT (sM 10 (minusW wcN)) (sP 7 (plusW wcP)) (endLT (sP 10 (plusW wcQ)) (sM 7 (minusW (step wcQ))) 9
       (testLT (sM 100 (minusW wcQ)) (sP 70 (plusW (step wcQ))) wbD.2) rfl)))) (sumW (mulW 9 (testLT (sM 2097152 (minusW wcP)) (plusW (start wcM)) (@chainWS (@RealTerm.scale 2097152 1) waw wcK (endLE (sP 2097152 (plusW wcS)) (minusW wcR) 0 (sumW (mulW 1048575
       (testLE (sM 2 (minusW wcS)) (plusW (step wcR)) (@RealTerm.eqGe 2 (@RealTerm.scale 2 1) waV))) (testLE (sM 1048576 (minusW (step wcR))) (plusW wcR) ((@Asym.costSpecs waw 1048576 2 (@Asym.envelopeRight waw wau wav waC)).1))) rfl) (@Asym.wideHead false waw
       0 wcK (@Asym.wideTail false waw 0 wai wcL))))) (mulW 20971071 (testLT (Pack.zeroM wcO) (plusW wcP) waB)))) rfl));
    let wcU := plusW (step waq);
    let wcV := plusW (step wap);
    Classical.byContradiction (fun hB1822 =>
    let wcW := @Asym.realNLe ((rc count1) * (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z))) (Real.exp (-(raa ^ 43 * rab)) / 2) hB1822;
    let wcX := @chainWS wat (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) ((rc count1) * (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z))) (@RealTerm.weaken wat (Real.exp (-(raa ^ 43 *
       rab)) * 2⁻¹) wcd) wcW;
    endW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step wam)) (aP (plusW (start wak)) (sP 3 (plusW waq))) (@Rules.compareLe false false false 0 3 (raa ^ 43 * (rad * rae)) (raa * rab) waZ (endLE (plusW (step wbw)) (sM 8 (minusW wbs)) 19 (sumW (sumW (sumW
       (sumW (sumW (mulW 19 (testLE (minusW wbm) wbx (@liftLe false (outer (z, m) (V z)) (Real.exp (raa * rab)) ho.2 ho.1))) (mulW 19493541575599818041184002799378588947438526108237035208689 (testLT wby wbB waB))) (sumW (mulW kQ3 (testRev wby (plusW (step
       wbz)) wbC)) (sumW (mulW 5153934540 (testLT (sM 100 (minusW wbz)) (sP 70 wbB) wbD.2)) (mulW kQ4 (testLT (minusW wbv) (plusW (step wbt)) (@Asym.wideHead false waI 0 wbb (@Asym.wideTail false waI 0 wba wbF))))))) (sumW (sumW (mulW 39 (testEq (minusW (step
       wbs)) (plusW wbs) wbG.2)) (mulW 19 (testEq (minusW (step wbr)) (sP 2 (plusW (step wbq))) ((((@Rules.npowLit false (Real.exp (-(raa ^ 43 * rab))) 2 rfl).2).2).1)))) (sumW (mulW 19 (testEq wbH (plusW (step wbn)) wbI.2)) (sumW (mulW 19 (testEq (minusW wbp)
       (plusW (step wbj)) (@Rules.compareEq false ((rc count1)) ((rc count2) * rae) wbJ))) (mulW 19 (testEq (minusW (step wbn)) (minusW (step wbk)) (@Rules.neg_rule (raa ^ 43 * rab)))))))) (sumW (sumW (sumW (mulW 19 (testEq (minusW (step wbi)) (plusW wbg)
       (@Rules.compareEq false ((rc count2)) (rac * raf) (@Rules.nat_mul (z ^ 53) (z ^ 53 * count9))))) (mulW 19 (testEq (minusW (step wbh)) (plusW wbf) (@Rules.compareEq false (rae) (rag ^ m) waX)))) (sumW (mulW 7864279 (testRev (minusW (step wbe)) (plusW
       wbf) waP.2.1)) (sumW (mulW kQ5 (testRev (minusW wbA) (plusW (step wbf)) (@Rules.compareEq false (rac) (raa ^ 53) wbK))) (mulW 304239238893067353602721904066519 (testRev (sM 53 (minusW wbw)) (plusW wbA) wbL.2.1))))) (sumW (sumW (mulW 19 (testEq (minusW
       (step wbg)) (plusW wbt) wbM)) (sumW (mulW 19 (testRev (minusW (step wbw)) (plusW (step wbk)) (@Monomial.Proof.dist (raa ^ 43) (rab) (rad * rae) (raa ^ 43 * rab) (raa ^ 43 * (rad * rae)) (@Monomial.Proof.rfl' (raa ^ 43 * rab)) (@Monomial.Proof.rfl' (raa
       ^ 43 * (rad * rae))) wbN))) (mulW 7864319 (testRev (minusW wbr) (plusW wbo) wbS)))) (sumW (mulW 19 (testEq (minusW wbg) (plusW (step wbl)) (@Rules.compareEq false (rac * raf) (rac * raa ^ 53 * (rad * rae)) (@eqComp (rac * raf) (raa ^ 53 * (rac * rab))
       (rac * raa ^ 53 * (rad * rae)) (@eqFlip (raa ^ 53 * (rac * rab)) (rac * raf) (@eqFlip (rac * raf) (raa ^ 53 * (rac * rab)) (@eqComp (rac * raf) (raf * raa ^ 53) (raa ^ 53 * (rac * rab)) (@eqFlip (raf * raa ^ 53) (rac * raf) (@eqFlip (rac * raf) (raf *
       raa ^ 53) (@Monomial.Proof.dist (raf) (rac) (raa ^ 53) (rac * raf) (raf * raa ^ 53) (@Monomial.Proof.join (raf * rac) (rac * raf) (rac * (raf * 1)) (@Monomial.Proof.merge (raf) (rac) (raf * 1) (rac * 1) (rac * (raf * 1)) wbT wbU (@Monomial.Proof.takeR
       (rac) (raf * 1) 1 (raf * 1) (@Monomial.Proof.right (raf * 1)))) (@Monomial.Proof.merge (rac) (raf) (rac * 1) (raf * 1) (rac * (raf * 1)) wbU wbT (@Monomial.Proof.takeL (rac) 1 (raf * 1) (raf * 1) (@Monomial.Proof.left (raf * 1))))) (@Monomial.Proof.rfl'
       (raf * raa ^ 53)) wbK))) (@Monomial.Proof.dist (raa ^ 53) (raf) (rac * rab) (raf * raa ^ 53) (raa ^ 53 * (rac * rab)) (@Monomial.Proof.join (raa ^ 53 * raf) (raf * raa ^ 53) (raf * (raa ^ 53 * 1)) (@Monomial.Proof.merge (raa ^ 53) (raf) (raa ^ 53 * 1)
       (raf * 1) (raf * (raa ^ 53 * 1)) wbV wbT (@Monomial.Proof.takeR (raf) (raa ^ 53 * 1) 1 (raa ^ 53 * 1) wbW)) (@Monomial.Proof.merge (raf) (raa ^ 53) (raf * 1) (raa ^ 53 * 1) (raf * (raa ^ 53 * 1)) wbT wbV (@Monomial.Proof.takeL (raf) 1 (raa ^ 53 * 1)
       (raa ^ 53 * 1) wbX))) (@Monomial.Proof.rfl' (raa ^ 53 * (rac * rab))) (@Rules.nat_mul (z ^ 53) count9))))) (@Monomial.Proof.dist (rac * raa ^ 53) (rab) (rad * rae) (raa ^ 53 * (rac * rab)) (rac * raa ^ 53 * (rad * rae)) (@Monomial.Proof.join (rac * raa
       ^ 53 * rab) (raa ^ 53 * (rac * rab)) (rab * (rac * (raa ^ 53 * 1))) (@Monomial.Proof.merge (rac * raa ^ 53) (rab) (rac * (raa ^ 53 * 1)) (rab * 1) (rab * (rac * (raa ^ 53 * 1))) (@Monomial.Proof.merge (rac) (raa ^ 53) (rac * 1) (raa ^ 53 * 1) (rac *
       (raa ^ 53 * 1)) wbU wbV (@Monomial.Proof.takeL (rac) 1 (raa ^ 53 * 1) (raa ^ 53 * 1) wbX)) wbY (@Monomial.Proof.takeR (rab) (rac * (raa ^ 53 * 1)) 1 (rac * (raa ^ 53 * 1)) (@Monomial.Proof.right (rac * (raa ^ 53 * 1))))) (@Monomial.Proof.merge (raa ^
       53) (rac * rab) (raa ^ 53 * 1) (rab * (rac * 1)) (rab * (rac * (raa ^ 53 * 1))) wbV (@Monomial.Proof.merge (rac) (rab) (rac * 1) (rab * 1) (rab * (rac * 1)) wbU wbY (@Monomial.Proof.takeR (rab) (rac * 1) 1 (rac * 1) (@Monomial.Proof.right (rac * 1))))
       (@Monomial.Proof.takeR (rab) (raa ^ 53 * 1) (rac * 1) (rac * (raa ^ 53 * 1)) (@Monomial.Proof.takeR (rac) (raa ^ 53 * 1) 1 (raa ^ 53 * 1) wbW)))) (@Monomial.Proof.rfl' (rac * raa ^ 53 * (rad * rae))) wbN))))) (sumW (mulW 19 (testRev (nM (plusW wbi))
       (plusW wbj) (@Rules.Scale.Kinv false 2))) (mulW 19 (testEq (minusW wbi) (plusW wbz) (@Rules.Scale.K2 false)))))))) (sumW (sumW (sumW (sumW (mulW kQ4 (testLE (sM 1048576 (minusW (step wbm))) (plusW wbv) ((@Asym.costSpecs waI 1048576 (rac * raa ^ 53)
       (@Asym.envelopeRight waI waG waH waM)).1))) (mulW 19 (testLE (minusW wbh) (plusW (step wbr)) (@liftLe false (jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m)) (Real.exp (-(raa ^ 43 * rab)) ^ 2) he.2 he.1)))) (sumW
       (mulW 19 (testRev (aM wbH (minusW wbj)) (plusW wbk) ((@Rules.Scale.lift false (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) (Real.exp (-(raa ^ 43 * rab))) false 1 2 wbZ rfl).1 wbI.1))) (sumW (mulW 19 (testLT (minusW wbk) (plusW (step wbp)) (@liftLt false
       (Real.exp (-(raa ^ 43 * rab)) * 2⁻¹) ((rc count1) * (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z))) wcW wcd))) (mulW 16124679661332569740944260923389879 (testLT (sM
       65536 (minusW (step wbv))) (aP (plusW wbw) wce) wcg))))) (sumW (sumW (mulW 515401318379 (testLT (sM 65536 (minusW wbu)) (aP wch wce) (((@Rules.log_rules false waf).2).1 (@RealTerm.weaken wat waf (@chainWS wat waI waf waN (@Asym.wideHead false waI 2 waf
       wbE)))))) (sumW (mulW 33777340801351679 (testLT (sM 65536 (minusW (step wbt))) (aP (plusW wbu) wce) (((@Rules.log_rules false wba).2).1 (@RealTerm.weaken wat wba (@chainWS wat waI wba waN (@Asym.wideHead false waI 1 wba wbF)))))) (mulW 119 (testLT (sM
       65536 (minusW wbo)) (aP (plusW wbs) wce) (((@Rules.log_rules false (raa * rab)).2).1 ((((((@Rules.mul_rules false (raa) (rab)).2).2).2).2).1 ((@Rules.nat_rules z).1) ((@Rules.nat_rules count9).1))))))) (sumW (mulW 19 (testEq (minusW wbn) (aP wbx (plusW
       wbh)) (wci.2.2.2.2.2.2.2.2.2.2.1 wcj))) (sumW (mulW kQ3 (testRev (aM wck (minusW (start wbd))) (plusW wbe) (wcm.2.2.2.2.2.2.1 (wcl.1 waO wcq)))) (mulW 7864279 (testLT (sM 65536 (minusW wbe)) (aP (plusW (step wbe)) wce) (((@Rules.log_rules false (rad *
       Rules.L false rag)).2).1 (wcm.1 ((@Rules.nat_rules m).1) (@RealTerm.weaken wat waj wcq))))))))) (sumW (sumW (sumW (mulW 19 (testEq (minusW wbt) (aP wch (plusW wbf)) wcs)) (mulW 7864319 (testRev (aM (minusW wbw) wck) (plusW wbq) wcv))) (sumW (mulW
       2321161185402430371114516479 (testLT (sM 65536 (minusW wbl)) (aP (plusW (step wbm)) wce) (((@Rules.log_rules false (rac * raa ^ 53)).2).1 (wcx.1 wcy (@chainWW wat (rac) (raa ^ 53) wcy (@RealTerm.eqLe (rac) (raa ^ 53) wbK)))))) (sumW (mulW 19 (testEq
       (minusW (step wbp)) (aP (plusW wbp) (plusW (step wbo))) (wcz.2.2.2.2.1 wcX))) (mulW 19 (testEq (minusW (step wbo)) (aP (plusW wbn) (plusW wbm)) (wcA.2.2.2.2.2.2.2.2.2.2.1 wcB)))))) (sumW (sumW (mulW 7864319 (testRev (aM (minusW wbq) (minusW wbf)) (plusW
       wbr) wcD)) (sumW (mulW kQ5 (testRev (aM (minusW (step wbf)) (minusW wbA)) (plusW wbl) (wcx.2.2.2.2.2.2.1 wcE))) (mulW 19 (testEq (minusW (step wbj)) (aP (plusW (step wbi)) (plusW (step wbh))) ((((((((((((@Rules.mul_rules false ((rc count2))
       (rae)).2).2).2).2).2).2).2).2).2).2).1 (@chainSW wat ((rc count1)) ((rc count2) * rae) (@RealTerm.notLe ((rc count1)) wat (@revLe wcF ((rc count1) * (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m))
       (2 ^ m) * outer (z, m) (V z))) wat (@skipGuard wcF (@RealTerm.le wat (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z))) (@RealTerm.le ((rc count1) * (Real.exp (raa *
       rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z, m)) (2 ^ m) * outer (z, m) (V z))) wat) wcz.1 (@RealTerm.weaken wat (Real.exp (raa * rab) * jetErr (a0 * (rah + 1)) (precision (z, m)) (H (z, m)) (D (z, m)) (tests (z,
       m)) (2 ^ m) * outer (z, m) (V z)) wcB)) wcX)) (@RealTerm.eqLe ((rc count1)) ((rc count2) * rae) wbJ))))))) (sumW (mulW 19 (testEq (minusW (step wbl)) (aP (plusW wbl) (plusW (step wbg))) (wcG.2.2.2.2.2.2.2.2.2.2.1 (wcG.1 wcE waY)))) (sumW (mulW kQ3
       (testLT (minusW (step wbz)) (aP (plusW (start wbd)) (sP 1 (plusW wbz))) (@Rules.compareLt false false false 0 1 1 waj waB (endLT (plusW wcI) (sM 2 (minusW (start wcH))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wcI)) (sP 100 (plusW (start wcH))) wbD.1))
       (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wcH)) (plusW wcI) waB))) rfl)))) (mulW 1056747006285091290542523083875279175679 (testLT (sM kQ2 (minusW (step wbA))) (plusW (step wbv)) wcT)))))))) rfl)))) (sumW (mulW
       5077488442381442529361919789 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))))
       wak)) wcU waB)) (mulW 2 (testLT (sM 100 (minusW waq)) (sP 70 wcU) wbD.2)))) (sumW (mulW 99 (testRev (sM 43 (minusW (step wap))) (plusW (step wan)) was.2.1)) (sumW (mulW 99 (testRev (minusW wan) (plusW (step wao)) wbM)) (mulW 99 (testEq (minusW (start
       wak)) (plusW wam) wbS))))) (sumW (sumW (mulW 4199 (testLT (sM 65536 (minusW wap)) (aP wcV (sP 1048576 wcU)) wcg)) (sumW (mulW 99 (testRev (aM (minusW wao) (minusW wal)) (plusW wan) wcs)) (mulW 99 (testEq (minusW (step wal)) (aP wcV (plusW wao)) wcv))))
       (sumW (mulW 99 (testRev (aM (minusW (step wan)) (minusW (step wao))) (plusW (step wam)) (war.2.2.2.2.2.2.2.2.2.2.1 waZ))) (sumW (mulW 99 (testEq (minusW wam) (aP (plusW (step wal)) (plusW wal)) wcD)) (mulW 275251199 (testLT (sM kQ2 (minusW (step waq)))
       (plusW wap) wcT)))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

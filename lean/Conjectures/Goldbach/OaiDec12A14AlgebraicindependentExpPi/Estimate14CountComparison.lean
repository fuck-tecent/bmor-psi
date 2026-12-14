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
-- Arithmetic certificate for countComparison. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 364212551020393189343232
private abbrev kQ1 : ℕ := 4722366482869643116543

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_countComparison
    (da : ℕ)
    (dk : ℕ)
    (ha : 0 < da)
    (hk : 0 < dk)
    (z : ℕ)
    (m : ℕ)
    (ratio : 0 < nrow (z, m) ∧ (rc (nrow (z, m))) * (rc z) ^ 5 ≤ 100 * (rc (nvar (z, m))))
    (nv' : 0 < nvar (z, m))
    (kh : 0 < k (z, m))
    (evt510 : Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L true ((Nat.cast (da * dk) : ℝ)))) (@Asym.costOf 1048576 (@Rules.Scale.K true 100 1)))) 3 (rc z)) :
    (rc (2 * (nrow (z, m) * (da * dk)))) * (2 * (rc z) ^ 5 * (rc (k (z, m)))) < (rc (nvar (z, m))) * ((rc z) * (rc (k (z, m)))) := by
  exact (
    let raa := (rc z);
    let rab := (rc (k (z, m)));
    let rac := (rc (nrow (z, m)));
    let rad := (rc da);
    let rae := (rc dk);
    let raf := (rc (da * dk));
    let rag := (rc (nvar (z, m)));
    let rah := (rc 0);
    let rai := (rc (nrow (z, m) * (da * dk)));
    let waa := @Rules.L true (raf);
    let wab := @Rules.Scale.K true 100 1;
    let wac := @Rules.L true (raa);
    let wad := @Rules.L true wac;
    let wae := @Rules.L true wad;
    let waf := @Asym.costOf 1048576 1;
    let wag := @Asym.costOf 1048576 waa;
    let wah := @Asym.costOf 1048576 wab;
    let wai := @Asym.envelope wag wah;
    let waj := @Asym.envelope waf wai;
    let wak := @Rules.L true 2;
    let wal := stack (@Rules.L true (rad * rae)) (stack waa (stack (@Rules.L true (rac * raf)) (stack (@Rules.Scale.K true 2 1) (stack (@Rules.L true (2 * raa ^ 5)) (stack (@Rules.L true (rab)) (stack (@Rules.L true (2 * raa ^ 5 * rab)) (stack (@Rules.L true
       ((rc (2 * (nrow (z, m) * (da * dk)))))) (stack (@Rules.L true ((rc (2 * (nrow (z, m) * (da * dk)))) * (2 * raa ^ 5 * rab))) (stack (@Rules.Scale.K true 5 1) (stack (@Rules.L true (raa * rab)) (stack (@Rules.Scale.K true 25 1) (stack (@Rules.L true
       (rag)) (stack wab (stack (@Rules.L true (rag * (raa * rab))) (stack (@Rules.L true (raa ^ 5)) (stack (@Rules.L true (rac)) (stack (@Rules.L true (rac * raa ^ 5)) (stack (@Rules.L true (100 * rag)) (stack wae (stack wad (stack wac (stack waj (stack
       (@Rules.L true (rai)) (stack (@Rules.L true (rac * (rad * rae))) (stack (@Rules.L true ((rc 2) * rai)) (stack wak (stack 1 (@Pack.Slots.nil kQ0))))))))))))))))))))))))))));
    let wam := step (start wal);
    let wan := step (step wam);
    let wao := step (step wan);
    let wap := step (step wao);
    let waq := step (step wap);
    let war := step (step waq);
    let was := step (step war);
    let wat := step (step was);
    let wau := step (step wat);
    let wav := step (step wau);
    let waw := step (step wav);
    let wax := step (step waw);
    let way := step (step wax);
    let waz := @RealTerm.zero;
    let waA := @RealTerm.eqGe (rah) waz (@Rules.Scale.zeroLinear (rah) 1 false 1 (@Rules.Scale.nat 0));
    let waB := @chainWS waz (rah) (rac) waA ((@Asym.natLt 0 (nrow (z, m)) ratio.1).1);
    let waC := @Pack.Slots.nil 12;
    let waD := stack (rah) waC;
    let waE := stack (rad - rah) (stack (rad) waD);
    let waF := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waE;
    let waG := step (start waE);
    let waH := Pack.zeroM waF;
    let waI := stack (rae - rah) (stack (rae) waD);
    let waJ := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waI;
    let waK := step (start waI);
    let waL := Pack.zeroM waJ;
    let waM := (@Rules.mul_rules true (rad) (rae)).1 (endLT (Pack.zeroP waF) (minusW waG) 0 (sumW (testLE waH (plusW (step waG)) waA) (sumW (testLT waH (plusW (start waE)) (@Monomial.Proof.grew (rah) (rad) ((@Asym.natLt 0 da ha).1))) (testEq (minusW (start
       waE)) (aP (plusW waG) (minusW (step waG))) (@Rules.sub_rule (rad) (rah))))) rfl) (endLT (Pack.zeroP waJ) (minusW waK) 0 (sumW (testLE waL (plusW (step waK)) waA) (sumW (testLT waL (plusW (start waI)) (@Monomial.Proof.grew (rah) (rae) ((@Asym.natLt 0 dk
       hk).1))) (testEq (minusW (start waI)) (aP (plusW waK) (minusW (step waK))) (@Rules.sub_rule (rae) (rah))))) rfl);
    let waN := @Rules.nat_mul da dk;
    let waO := @Rules.nat_mul (nrow (z, m)) (da * dk);
    let waP := step (step way);
    let waQ := @Rules.one_rule;
    let waR := @Asym.wideTail true waj 2 (raa) (id evt510);
    let waS := @Asym.wideTail true waj 1 wac waR;
    let waT := minusW (step way);
    let waU := plusW (step waw);
    let waV := @RealTerm.reflex waj;
    let waW := @Asym.envelopeRight waj waf wai waV;
    let waX := sP 1048576 (plusW waP);
    let waY := stack waj (stack 1 (@Pack.Slots.nil 4194308));
    let waZ := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waY;
    let wba := step (start waY);
    let wbb := @RealTerm.weaken waz waj (endLT (Pack.zeroP waZ) (minusW (start waY)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waZ) (plusW wba) waQ)) (testLE (sM 1048576 (minusW wba)) (plusW (start waY)) ((@Asym.costSpecs waj 1048576 1 (@Asym.envelopeLeft waj
       waf wai waV)).1))) rfl);
    let wbc := @Rules.mul_rules true (raa) (rab);
    let wbd := @chainWS waz waj (raa) wbb (@Asym.wideHead true waj 3 (raa) (id evt510));
    let wbe := @chainWS waz (rah) (rab) waA ((@Asym.natLt 0 (k (z, m)) kh).1);
    let wbf := wbc.1 wbd wbe;
    let wbg := @Rules.Scale.left 2 (raa ^ 5) false 2 1 (@Rules.Scale.nat 2);
    let wbh := ((@Rules.npowLit true (raa) 5 rfl).2).1 wbd;
    let wbi := @chainWS waz (rah) (rag) waA ((@Asym.natLt 0 (nvar (z, m)) nv').1);
    let wbj := @Rules.mul_rules true (rac) (raa ^ 5);
    let wbk := wbj.1 waB wbh;
    let wbl := @Rules.mul_rules true (rag) (raa * rab);
    let wbm := wbl.1 wbi wbf;
    let wbn := @Rules.mul_rules true (rac) (rad * rae);
    let wbo := stack (rab * raa ^ 5) (stack (2 * raa ^ 5 * rab) waC);
    let wbp := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbo;
    let wbq := step (start wbo);
    let wbr := @Monomial.Proof.single (rab);
    let wbs := @Monomial.Proof.single (2 * raa ^ 5);
    Classical.byContradiction (fun hB900 =>
    let wbt := @Asym.realNLt ((rc (2 * (nrow (z, m) * (da * dk)))) * (2 * raa ^ 5 * rab)) (rag * (raa * rab)) hB900;
    endW (sumW (sumW (sumW (sumW (mulW 1048575 (testEq (minusW way) (aP (plusW wax) (plusW wan)) ((@Rules.Scale.lift true ((rc 2) * rai) (rai) false 2 1 (@Rules.Scale.left ((rc 2)) (rai) false 2 1 (@Rules.Scale.nat 2)) rfl).1 (@chainSW waz (rac * raf) (rai)
       ((@Rules.mul_rules true (rac) (raf)).1 waB (@chainSW waz (rad * rae) (raf) waM (@RealTerm.eqGe (raf) (rad * rae) waN))) (@RealTerm.eqGe (rai) (rac * raf) waO))))) (sumW (mulW 31359392866612672167935 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))))))))))))))))))) wal)) (plusW waP) waQ)) (mulW 4503599627370495 (testLT (minusW (step waw)) (plusW wav) (@Asym.wideHead true waj 0 wae
       (@Asym.wideTail true waj 0 wad waS)))))) (sumW (mulW 31359464925306221723647 (testRev (minusW waP) (plusW (step way)) (@Rules.Scale.linear wak 1 false 1 0 @Rules.Scale.logTwo))) (sumW (mulW 1048575 (testEq (minusW wap) (plusW way) (@Rules.compareEq true
       ((rc (2 * (nrow (z, m) * (da * dk))))) ((rc 2) * rai) (@Rules.nat_mul 2 (nrow (z, m) * (da * dk)))))) (mulW 1048575 (testEq (minusW wax) (plusW (step wam)) (@Rules.compareEq true (rai) (rac * raf) waO)))))) (sumW (sumW (mulW 9444732965739284135935
       (testRev waT (plusW wan) (@Rules.Scale.K2 true))) (sumW (mulW 1048575 (testRev (minusW (start wal)) (plusW wam) (@Rules.compareEq true (raf) (rad * rae) waN))) (mulW 1048575 (testEq (minusW (step wam)) (plusW (step wax)) (@Rules.compareEq true (rac *
       raf) (rac * (rad * rae)) (@Monomial.Proof.dist (rac) (raf) (rad * rae) (rac * raf) (rac * (rad * rae)) (@Monomial.Proof.rfl' (rac * raf)) (@Monomial.Proof.rfl' (rac * (rad * rae))) waN)))))) (sumW (sumW (mulW kQ1 (testRev (aM (sM 2 (minusW wan)) (minusW
       war)) (plusW was) (@Rules.Scale.Kproduct true 100 2 2 25 rfl rfl))) (mulW kQ1 (testRev (sM 2 (minusW waq)) (plusW war) (@Rules.Scale.Kpower true 25 2 5 rfl)))) (sumW (mulW 36893488147419086847 (testLE (sM 594 waT) (sP 256 (plusW waq))
       ((@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1))) (testLE (sM 1048576 (minusW wam)) waU ((@Asym.costSpecs waj 1048576 waa (@Asym.envelopeLeft waj wag wah waW)).1)))))) (sumW (sumW (sumW (mulW 4503599627370494 (testLE (sM 1048576 (minusW was)) waU
       ((@Asym.costSpecs waj 1048576 wab (@Asym.envelopeRight waj wag wah waW)).1))) (sumW (mulW 1048575 (testLT (sM 65536 (minusW (step wav))) (aP (plusW waw) waX) (((@Rules.log_rules true wac).2).1 (@RealTerm.weaken waz wac (@chainWS waz waj wac wbb
       (@Asym.wideHead true waj 2 wac waR)))))) (mulW 68719476735 (testLT (sM 65536 (minusW wav)) (aP (plusW (step wav)) waX) (((@Rules.log_rules true wad).2).1 (@RealTerm.weaken waz wad (@chainWS waz waj wad wbb (@Asym.wideHead true waj 1 wad waS))))))))
       (sumW (mulW 1048575 (testRev (aM (minusW waw) (minusW wao)) (plusW (step waq)) (wbc.2.2.2.2.2.2.2.2.2.2.1 wbf))) (sumW (mulW 1048575 (testEq (minusW (step wan)) (aP (plusW wat) (plusW wan)) ((@Rules.Scale.lift true (2 * raa ^ 5) (raa ^ 5) false 2 1 wbg
       rfl).1 wbh))) (mulW 1048575 (testEq (minusW (step wau)) (aP (plusW (step war)) (plusW was)) ((@Rules.Scale.lift true (100 * rag) (rag) false 100 1 (@Rules.Scale.left 100 (rag) false 100 1 (@Rules.Scale.nat 100)) rfl).1 wbi)))))) (sumW (sumW (mulW
       1048575 (testRev (aM (minusW (step wat)) (minusW wat)) (plusW wau) (wbj.2.2.2.2.2.2.2.2.2.2.1 wbk))) (sumW (mulW 1048575 (testRev (aM (minusW (step war)) (minusW (step waq))) (plusW (step was)) (wbl.2.2.2.2.2.2.2.2.2.2.1 wbm))) (mulW 1048575 (testEq
       (minusW (step wax)) (aP (plusW (step wat)) (plusW (start wal))) (wbn.2.2.2.2.2.2.2.2.2.2.1 (wbn.1 waB waM)))))) (sumW (sumW (mulW 1048575 (testLE (minusW wau) (plusW (step wau)) (@liftLe true (rac * raa ^ 5) (100 * rag) ratio.2 wbk))) (mulW 1048575
       (testLE (minusW (step was)) (plusW (step wap)) (@liftLe true (rag * (raa * rab)) ((rc (2 * (nrow (z, m) * (da * dk)))) * (2 * raa ^ 5 * rab)) wbt wbm)))) (sumW (mulW 1048575 (testEq (minusW (step wao)) (aP (plusW (step wan)) (plusW wao))
       ((((((((((((@Rules.mul_rules true (2 * raa ^ 5) (rab)).2).2).2).2).2).2).2).2).2).2).1 (endLT (Pack.zeroP wbp) (minusW wbq) 0 (sumW (mulW 1 (testLT (Pack.zeroM wbp) (plusW (start wbo)) ((@Rules.mul_rules true (rab) (raa ^ 5)).1 wbe wbh))) (testRev (sM 2
       (minusW (start wbo))) (plusW wbq) (@Monomial.Proof.dist (rab) (2 * raa ^ 5) (@RealTerm.scale 2 (raa ^ 5)) (2 * raa ^ 5 * rab) (@RealTerm.scale 2 (rab * raa ^ 5)) (@Monomial.Proof.join (rab * (2 * raa ^ 5)) (2 * raa ^ 5 * rab) (rab * (2 * raa ^ 5 * 1))
       (@Monomial.Proof.merge (rab) (2 * raa ^ 5) (rab * 1) (2 * raa ^ 5 * 1) (rab * (2 * raa ^ 5 * 1)) wbr wbs (@Monomial.Proof.takeL (rab) 1 (2 * raa ^ 5 * 1) (2 * raa ^ 5 * 1) (@Monomial.Proof.left (2 * raa ^ 5 * 1)))) (@Monomial.Proof.merge (2 * raa ^ 5)
       (rab) (2 * raa ^ 5 * 1) (rab * 1) (rab * (2 * raa ^ 5 * 1)) wbs wbr (@Monomial.Proof.takeR (rab) (2 * raa ^ 5 * 1) 1 (2 * raa ^ 5 * 1) (@Monomial.Proof.right (2 * raa ^ 5 * 1))))) (@Monomial.Proof.scale (rab) 2 (raa ^ 5) (rab * raa ^ 5)
       (@Monomial.Proof.rfl' (rab * raa ^ 5))) (@Rules.Scale.linear (2 * raa ^ 5) (raa ^ 5) false 2 0 wbg)))) rfl)))) (mulW 1048575 (testEq (minusW (step wap)) (aP (plusW wap) (plusW (step wao))) ((((((((((((@Rules.mul_rules true ((rc (2 * (nrow (z, m) * (da *
       dk))))) (2 * raa ^ 5 * rab)).2).2).2).2).2).2).2).2).2).2).1 (@chainSW waz (rag * (raa * rab)) ((rc (2 * (nrow (z, m) * (da * dk)))) * (2 * raa ^ 5 * rab)) wbm wbt))))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

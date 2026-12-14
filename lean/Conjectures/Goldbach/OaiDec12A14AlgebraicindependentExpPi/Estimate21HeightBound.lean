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
-- Arithmetic certificate for heightBound. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 101527848947409576234552016730929308695058229989270880256
private abbrev kQ1 : ℕ := 2420612086829307958274852892030139783151064449023
private abbrev kQ2 : ℕ := 7614587218677385264968036438340187559772231667099369471
private abbrev kQ3 : ℕ := 68719476735
private abbrev kQ4 : ℕ := 20282409603651670423947250237439
private abbrev kQ5 : ℕ := 162259276829213363391578001899519

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_heightBound
    (a0 : ℝ)
    (z : ℕ)
    (m : ℕ)
    (evt405 : Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 8 1))) 3 (rc z))
    (evt430 : Asym.Wide true (@Asym.envelope (@Asym.costOf 1048576 (2 * (a0 * ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))) (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 8 1)))) (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))) 3 (rc m)) :
    2 * (a0 * ((rc (8 * z ^ 53)) + 1)) ≤ (rc (z ^ 44 * 2 ^ m)) := by
  exact (
    let count7 : ℕ := z ^ 44 * 2 ^ m;
    let raa := (rc (2 ^ m));
    let rab := (rc (z ^ 44));
    let rac := (rc z);
    let rad := (rc (8 * z ^ 53));
    let rae := (rc (z ^ 53));
    let raf := (rc 2);
    let waa := @Rules.Scale.K true 8 1;
    let wab := @Rules.L true ((rc m));
    let wac := @Rules.L true wab;
    let wad := @Rules.L true wac;
    let wae := @Asym.costOf 1048576 (2 * (a0 * (rad + 1)));
    let waf := @Asym.costOf 1048576 1;
    let wag := @Asym.costOf 1048576 waa;
    let wah := @Asym.envelope waf wag;
    let wai := @Asym.costOf 1048576 wah;
    let waj := @Asym.costOf 1048576 (rad + 1);
    let wak := @Asym.envelope wai waj;
    let wal := @Asym.envelope wae wak;
    let wam := @Rules.L true (rac);
    let wan := @Rules.L true wam;
    let wao := @Rules.L true wan;
    let wap := @Rules.L true 2;
    let waq := stack (@Rules.Scale.K true 2 1) (stack waa (stack (@Rules.L true (raa * rac ^ 44)) (stack (@Rules.L true (rac ^ 53)) (stack (rac ^ 53) (stack (rae) (stack ((rc 8) * rae) (stack (@Rules.L true (raf ^ m)) (stack (@Rules.L true (rac ^ 44)) (stack
       (rad) (stack (rad + 1) (stack (@Rules.L true (raa)) (stack (@Rules.L true (rab * raa)) (stack (rab * raa) (stack wad (stack wac (stack wab (stack ((rc m)) (stack wal (stack wao (stack wan (stack wam (stack wah (stack (2 * (a0 * (rad + 1))) (stack ((rc
       count7)) (stack wap (stack 1 (@Pack.Slots.nil kQ0)))))))))))))))))))))))))));
    let war := step (start waq);
    let was := step (step war);
    let wat := step (step was);
    let wau := step (step wat);
    let wav := step (step wau);
    let waw := step (step wav);
    let wax := step (step waw);
    let way := step (step wax);
    let waz := step (step way);
    let waA := step (step waz);
    let waB := step (step waA);
    let waC := step (step waB);
    let waD := step (step waC);
    let waE := plusW (step waD);
    let waF := @Rules.one_rule;
    let waG := @Asym.wideTail true wah 2 (rac) (id evt405);
    let waH := @Asym.wideTail true wah 1 wam waG;
    let waI := @Asym.wideTail true wal 2 ((rc m)) (id evt430);
    let waJ := @Asym.wideTail true wal 1 wab waI;
    let waK := minusW (step waD);
    let waL := @Rules.nat_mul (z ^ 44) (2 ^ m);
    let waM := @Rules.nat_pow 2 m;
    let waN := (@Rules.npowLit true (rac) 44 rfl).2;
    let waO := @Rules.npowTwo (raf) m (Eq.refl raf);
    let waP := @Rules.nat_pow z 53;
    let waQ := @Monomial.Proof.single (raa);
    let waR := @Monomial.Proof.single (rab);
    let waS := @RealTerm.reflex wah;
    let waT := plusW (step waz);
    let waU := @RealTerm.reflex wal;
    let waV := @Asym.envelopeRight wal wae wak waU;
    let waW := sP 1048576 waE;
    let waX := @RealTerm.zero;
    let waY := @Pack.Slots.nil 4194308;
    let waZ := stack wah (stack 1 waY);
    let wba := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waZ;
    let wbb := step (start waZ);
    let wbc := endLT (Pack.zeroP wba) (minusW (start waZ)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wba) (plusW wbb) waF)) (testLE (sM 1048576 (minusW wbb)) (plusW (start waZ)) ((@Asym.costSpecs wah 1048576 1 (@Asym.envelopeLeft wah waf wag waS)).1))) rfl;
    let wbd := @RealTerm.weaken waX wah wbc;
    let wbe := stack wal (stack wah waY);
    let wbf := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbe;
    let wbg := step (start wbe);
    let wbh := @RealTerm.weaken waX wal (endLT (Pack.zeroP wbf) (minusW (start wbe)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbf) (plusW wbg) wbc)) (testLE (sM 1048576 (minusW wbg)) (plusW (start wbe)) ((@Asym.costSpecs wal 1048576 wah (@Asym.envelopeLeft
       wal wai waj waV)).1))) rfl);
    let wbi := @Rules.mul_rules true (raa) (rac ^ 44);
    Classical.byContradiction (fun hB779 => endW (sumW (sumW (sumW (sumW (mulW 1048575 (testLT (minusW (step waC)) (plusW waC) (@Asym.realNLe (2 * (a0 * (rad + 1))) ((rc count7)) hB779))) (sumW (mulW 7614548488293026078138479349074100758415647800111923199
       (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up
       kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))))))))))))))) waq)) waE waF)) (mulW kQ1 (testLT (minusW (step waB)) (plusW waA) (@Asym.wideHead true wah
       0 wao (@Asym.wideTail true wah 0 wan waH)))))) (sumW (sumW (mulW 19342813113834066795298815 (testLT (minusW (step waz)) (plusW (step wax)) (@Asym.wideHead true wal 0 wad (@Asym.wideTail true wal 0 wac waJ)))) (mulW kQ2 (testRev waK (plusW waD)
       (@Rules.Scale.linear wap 1 false 1 0 @Rules.Scale.logTwo)))) (sumW (mulW 1048575 (testRev (minusW wax) (plusW (step waC)) waL)) (mulW kQ3 (testRev (minusW wau) (plusW waw) (@Rules.compareEq true (raa) (raf ^ m) waM)))))) (sumW (sumW (mulW kQ4 (testRev
       (aM (minusW wav) waK) (plusW (step wav)) (@Rules.add_rule (rad) 1))) (sumW (mulW kQ3 (testRev (sM 44 (minusW waB)) (plusW (step wau)) waN.2.1)) (mulW kQ3 (testRev (minusW waz) (plusW wau) waO.2)))) (sumW (sumW (mulW kQ4 (testRev (minusW (step wat))
       (plusW wav) (@Rules.nat_mul 8 (z ^ 53)))) (mulW kQ4 (testRev (sM 8 (minusW wat)) (plusW (step wat)) (@Rules.Scale.linear ((rc 8) * rae) (rae) false 8 0 (@Rules.Scale.left ((rc 8)) (rae) false 8 1 (@Rules.Scale.nat 8)))))) (sumW (mulW kQ5 (testRev
       (minusW (step was)) (plusW wat) waP)) (mulW 10633823966279326983230455932486942719 (testRev (sM 53 (minusW waB)) (plusW was) ((((@Rules.npowLit true (rac) 53 rfl).2).2).1))))))) (sumW (sumW (sumW (mulW kQ3 (testRev (minusW (step war)) (plusW (step waw))
       (@Rules.compareEq true (rab * raa) (raa * rac ^ 44) (@Monomial.Proof.dist (raa) (rab) (rac ^ 44) (rab * raa) (raa * rac ^ 44) (@Monomial.Proof.join (raa * rab) (rab * raa) (rab * (raa * 1)) (@Monomial.Proof.merge (raa) (rab) (raa * 1) (rab * 1) (rab *
       (raa * 1)) waQ waR (@Monomial.Proof.takeR (rab) (raa * 1) 1 (raa * 1) (@Monomial.Proof.right (raa * 1)))) (@Monomial.Proof.merge (rab) (raa) (rab * 1) (raa * 1) (rab * (raa * 1)) waR waQ (@Monomial.Proof.takeL (rab) 1 (raa * 1) (raa * 1)
       (@Monomial.Proof.left (raa * 1))))) (@Monomial.Proof.rfl' (raa * rac ^ 44)) (@Rules.nat_pow z 44))))) (sumW (mulW 2538195739559128421656012146113395853257410555699789823 (testRev (sM 3 (minusW (start waq))) (plusW war) (@Rules.Scale.Kpower true 8 3 2
       rfl))) (mulW kQ2 (testRev (minusW waD) (plusW (start waq)) (@Rules.Scale.K2 true))))) (sumW (sumW (mulW kQ1 (testLE (sM 1048576 (minusW war)) (plusW (step waB)) ((@Asym.costSpecs wah 1048576 waa (@Asym.envelopeRight wah waf wag waS)).1))) (testLE (sM
       1048576 (minusW waC)) waT ((@Asym.costSpecs wal 1048576 (2 * (a0 * (rad + 1))) (@Asym.envelopeLeft wal wae wak waU)).1))) (sumW (mulW 19342813113834066795298814 (testLE (sM 1048576 (minusW (step wav))) waT ((@Asym.costSpecs wal 1048576 (rad + 1)
       (@Asym.envelopeRight wal wai waj waV)).1))) (mulW kQ3 (testLT (sM 65536 (minusW (step way))) (aP (plusW waz) waW) (((@Rules.log_rules true ((rc m))).2).1 ((@Rules.nat_rules m).1))))))) (sumW (sumW (mulW 1048575 (testLT (sM 65536 (minusW (step waw))) (aP
       (plusW wax) waW) (((@Rules.log_rules true (rab * raa)).2).1 (@chainWW waX ((rc count7)) (rab * raa) ((@Rules.nat_rules count7).1) (@RealTerm.eqLe ((rc count7)) (rab * raa) waL))))) (sumW (mulW kQ5 (testLT (sM 65536 (minusW was)) (aP (plusW (step was))
       waW) (((@Rules.log_rules true (rac ^ 53)).2).1 (@chainWW waX (rae) (rac ^ 53) ((@Rules.nat_rules (z ^ 53)).1) (@RealTerm.eqLe (rae) (rac ^ 53) waP))))) (mulW 563592670212804330111214167445464940543 (testLT (sM 65536 (minusW (step waA))) (aP (plusW waB)
       waW) (((@Rules.log_rules true wam).2).1 (@RealTerm.weaken waX wam (@chainWS waX wah wam wbd (@Asym.wideHead true wah 2 wam waG)))))))) (sumW (sumW (mulW 36935609235066344578168531677705990343491583 (testLT (sM 65536 (minusW waA)) (aP (plusW (step waA))
       waW) (((@Rules.log_rules true wan).2).1 (@RealTerm.weaken waX wan (@chainWS waX wah wan wbd (@Asym.wideHead true wah 1 wan waH)))))) (mulW 4503599627370495 (testLT (sM 65536 (minusW way)) (aP (plusW (step way)) waW) (((@Rules.log_rules true wab).2).1
       (@RealTerm.weaken waX wab (@chainWS waX wal wab wbh (@Asym.wideHead true wal 2 wab waI))))))) (sumW (mulW 295147905179352825855 (testLT (sM 65536 (minusW (step wax))) (aP (plusW way) waW) (((@Rules.log_rules true wac).2).1 (@RealTerm.weaken waX wac
       (@chainWS waX wal wac wbh (@Asym.wideHead true wal 1 wac waJ)))))) (mulW kQ3 (testRev (aM (minusW waw) (minusW (step wau))) (plusW (step war)) (wbi.2.2.2.2.2.2.2.2.2.2.1 (wbi.1 (@chainSW waX (raf ^ m) (raa) waO.1 (@RealTerm.eqGe (raa) (raf ^ m) waM))
       (waN.1 (@chainWS waX wah (rac) wbd (@Asym.wideHead true wah 3 (rac) (id evt405))))))))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

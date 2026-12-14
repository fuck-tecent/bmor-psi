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
-- Arithmetic certificate for arcOuter. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 483570327845851670039762000
private abbrev kQ1 : ℕ := 17997977972627700852589071912629453675412596401713369602222192679662387200
private abbrev kQ2 : ℕ := 18446744073709551616
private abbrev kQ3 : ℕ := 2971056094284912660724285184000
private abbrev kQ4 : ℕ := 8279279600162254836963643761093509080
private abbrev kQ5 : ℕ := 11258997350439321599
private abbrev kQ6 : ℕ := 171798691839999
private abbrev kQ7 : ℕ := 3323120188418321594898283291711687884799999999
private abbrev kQ8 : ℕ := 1860947305514260093143038643358545215485221273599
private abbrev kQ9 : ℕ := 171798665625599
private abbrev kQ10 : ℕ := 243918085228365098928444361062291238484078922773299199
private abbrev kQ11 : ℕ := 46523682637856502328575966083963630387199999999
private abbrev kQ12 : ℕ := 40265318399
private abbrev kQ13 : ℕ := 343597383679
private abbrev kQ14 : ℕ := 684258754554
private abbrev kQ15 : ℕ := 112205161613885439

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_arcOuter
    (z : ℕ)
    (m : ℕ)
    (evt368 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1))) 3 (rc z))
    (evt1056 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)))) (@Asym.envelope (@Asym.costOf 1048576 (10 ^ 6 * ((((Nat.cast (z ^ 40) : ℝ))⁻¹ ^ 2) ^ 7)⁻¹)) (@Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((((Nat.cast (z ^ 40) : ℝ))⁻¹ ^ 2) ^ 7)⁻¹) * (Nat.cast (8 * z ^ 53) : ℝ))))) 3 (rc m)) :
    (rc (z ^ 53)) * ((rc (z ^ 53)) * (rc (m * 2 ^ m))) * (Real.exp ((rc z) ^ 2 * (rc (m * 2 ^ m))) * (10 ^ 6 / (((rc (z ^ 40)))⁻¹ ^ 2) ^ 7) ^ (12 * (m * 2 ^ m) + 8 * z ^ 53)) ≤ Real.exp (Real.sqrt (rc z) * (rc z) ^ 2 * (rc (m * 2 ^ m))) := by
  rw [div_eq_mul_inv]
  exact (
    let count4 : ℕ := 12 * (m * 2 ^ m) + 8 * z ^ 53;
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc count9);
    let rac := (rc (z ^ 40));
    let rad := (rc m);
    let rae := (rc (2 ^ m));
    let raf := (rc (z ^ 53));
    let rag := (rc count4);
    let rah := (rc 2);
    let rai := (rc (8 * z ^ 53));
    let raj := (rc 12);
    let rak := (rc (12 * count9));
    let waa := @Rules.L false (max 0 raa ^ (1 / 2));
    let wab := @Rules.L false (√raa * raa ^ 2);
    let wac := @Rules.L false (√raa * raa ^ 2 * rab);
    let wad := @Rules.L false (raa ^ 2 * max 0 raa ^ (1 / 2));
    let wae := @Rules.L false (√raa * raa ^ 2 * (rad * rae));
    let waf := @Rules.L false (rad * rae);
    let wag := @Rules.Scale.K false 1 2;
    let wah := @Rules.Scale.K false 2 1;
    let wai := @Rules.L false (max 0 raa);
    let waj := @Rules.L false wai;
    let wak := @Rules.L false (raa);
    let wal := @Rules.L false wak;
    let wam := @Rules.L false (raa ^ 2);
    let wan := @Rules.L false (1 / 2 * Rules.L false (max 0 raa));
    let wao := @Rules.L false 2;
    let wap := stack (1 / 2 * Rules.L false (max 0 raa)) (stack waa (stack wab (stack (@Rules.L false (raa ^ 2 * (rad * rae))) (stack wac (stack wad (stack (@Rules.L false (raa ^ 2 * rab)) (stack wae (stack waf (stack wag (stack wah (stack waj (stack wal
       (stack wam (stack wan (stack wao (stack 1 (@Pack.Slots.nil kQ0)))))))))))))))));
    let waq := step (start wap);
    let war := step (step waq);
    let was := step (step war);
    let wat := step (step was);
    let wau := step (step wat);
    let wav := step (step wau);
    let waw := step (step wav);
    let wax := step (step waw);
    let way := @RealTerm.zero;
    let waz := @Rules.mul_rules false (raa ^ 2) (max 0 raa ^ (1 / 2));
    let waA := (@Rules.npowLit false (raa) 2 rfl).2;
    let waB := @Asym.costOf 1048576 1;
    let waC := @Rules.Scale.K false 1000000 1;
    let waD := @Asym.costOf 1048576 waC;
    let waE := @Asym.envelope waB waD;
    let waF := @Pack.Slots.nil 4194308;
    let waG := stack waE (stack 1 waF);
    let waH := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waG;
    let waI := step (start waG);
    let waJ := @Rules.one_rule;
    let waK := @RealTerm.reflex waE;
    let waL := endLT (Pack.zeroP waH) (minusW (start waG)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waH) (plusW waI) waJ)) (testLE (sM 1048576 (minusW waI)) (plusW (start waG)) ((@Asym.costSpecs waE 1048576 1 (@Asym.envelopeLeft waE waB waD waK)).1))) rfl;
    let waM := @RealTerm.weaken way waE waL;
    let waN := @chainWS way waE (raa) waM (@Asym.wideHead false waE 3 (raa) (id evt368));
    let waO := (@Rules.rpow_rules false (max 0 raa) (1 / 2)).2;
    let waP := @Rules.max_rules 0 (raa);
    let waQ := waz.1 (waA.1 waN) (waO.1 (@chainSW way (raa) (max 0 raa) waN waP.2.1));
    let waR := @Monomial.Proof.single (raa ^ 2);
    let waS := @Monomial.Proof.single (√raa);
    let waT := @Monomial.Proof.dist (raa ^ 2) (√raa) (max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) (@Monomial.Proof.join (raa ^ 2 * √raa) (√raa * raa ^ 2) (√raa * (raa ^ 2 * 1)) (@Monomial.Proof.merge (raa ^ 2) (√raa) (raa ^ 2 * 1)
       (√raa * 1) (√raa * (raa ^ 2 * 1)) waR waS (@Monomial.Proof.takeR (√raa) (raa ^ 2 * 1) 1 (raa ^ 2 * 1) (@Monomial.Proof.right (raa ^ 2 * 1)))) (@Monomial.Proof.merge (√raa) (raa ^ 2) (√raa * 1) (raa ^ 2 * 1) (√raa * (raa ^ 2 * 1)) waS waR
       (@Monomial.Proof.takeL (√raa) 1 (raa ^ 2 * 1) (raa ^ 2 * 1) (@Monomial.Proof.left (raa ^ 2 * 1))))) (@Monomial.Proof.rfl' (raa ^ 2 * max 0 raa ^ (1 / 2))) (@Rules.sqrt_rule (raa));
    let waU := @chainSW way (raa ^ 2 * max 0 raa ^ (1 / 2)) (√raa * raa ^ 2) waQ (@RealTerm.eqGe (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) waT);
    let waV := ((((@Rules.mul_rules false (raf) (rab)).2).2).2).2;
    let waW := (@Rules.nat_rules (z ^ 53)).1;
    let waX := ((((@Rules.mul_rules false (raf) (raf * rab)).2).2).2).2;
    let waY := @RealTerm.le (raf * (raf * rab)) way;
    let waZ := (((((@Rules.mul_rules false (raf * (raf * rab)) (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)).2).2).2).2).2;
    let wba := @Rules.exp_false (√raa * raa ^ 2 * rab);
    let wbb := @Rules.L false (raa ^ 40);
    let wbc := @Rules.L false (rac);
    let wbd := @Rules.L false ((rac)⁻¹);
    let wbe := @Rules.L false ((rac)⁻¹ ^ 2);
    let wbf := @Rules.L false (((rac)⁻¹ ^ 2) ^ 7);
    let wbg := @Rules.L false ((((rac)⁻¹ ^ 2) ^ 7)⁻¹);
    let wbh := @Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹);
    let wbi := @Rules.L false wbh;
    let wbj := @Rules.L false (rab);
    let wbk := @Rules.L false (rad);
    let wbl := @Rules.L false wbk;
    let wbm := @Rules.L false wbl;
    let wbn := @Asym.costOf 1048576 waE;
    let wbo := @Asym.costOf 1048576 (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹);
    let wbp := @Asym.costOf 1048576 (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rai);
    let wbq := @Asym.envelope wbo wbp;
    let wbr := @Asym.envelope wbn wbq;
    let wbs := @Rules.L false (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab);
    let wbt := @Rules.L false 1;
    let wbu := stack (@Rules.L false (rad * rae * raa ^ 53)) (stack (@Rules.L false (rad * rah ^ m)) (stack (@Rules.L false (raf * (rad * rae))) (stack (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (rad * rae)) (stack (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^
       2) ^ 7)⁻¹) * rab) (stack (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (raj * rab)) (stack (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rai) (stack (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rak) (stack wbb (stack wbc (stack wbd (stack
       (@Rules.L false wao) (stack (@Rules.L false (rad * Rules.L false rah)) (stack wah (stack wbe (stack (rad * Rules.L false rah) (stack (@Rules.L false (rah ^ m)) (stack wai (stack wbf (stack wbg (stack (1 / 2 * Rules.L false (max 0 raa)) (stack wbi (stack
       ((((rac)⁻¹ ^ 2) ^ 7)⁻¹) (stack (@Rules.L false (raa ^ 53)) (stack waf (stack wag (stack (rag * Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹)) (stack waj (stack (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) (stack (raa ^ 2 * rab) (stack wan (stack (@Rules.L false
       ((10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)) (stack (@Rules.L false (Real.exp (raa ^ 2 * rab))) (stack (@Rules.L false (raf * rab)) (stack (@Rules.L false (raf)) (stack wbj (stack (@Rules.L false (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^
       7)⁻¹) ^ count4)) (stack (@Rules.L false (raf * (raf * rab))) (stack (@Rules.L false (raf * (raf * rab) * (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4))) (stack (√raa * raa ^ 2 * rab) (stack (@Rules.L false (Real.exp (√raa * raa
       ^ 2 * rab))) (stack wbm (stack wbl (stack wbk (stack wbr (stack wal (stack wbs (stack wak (stack wao (stack wbt (stack 1 (@Pack.Slots.nil kQ1)))))))))))))))))))))))))))))))))))))))))))))))))));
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
    let wbI := step (step wbH);
    let wbJ := step (step wbI);
    let wbK := step (step wbJ);
    let wbL := step (step wbK);
    let wbM := step (step wbL);
    let wbN := step (step wbM);
    let wbO := step (step wbN);
    let wbP := step (step wbO);
    let wbQ := step (step wbP);
    let wbR := plusW (step wbQ);
    let wbS := @RealTerm.reflex wbr;
    let wbT := @Asym.envelopeRight wbr wbn wbq wbS;
    let wbU := Pack.zeroM (Pack.Env.mk kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up
       kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1
       (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 (Pack.up kQ1 1))))))))))))))))))))))))))))))))))))))))))))))))))) wbu);
    let wbV := step (step wbQ);
    let wbW := step (step wbV);
    let wbX := step (step wbW);
    let wbY := plusW (step wbX);
    let wbZ := @Rules.log_one_rule false;
    let wca := minusW (step wbW);
    let wcb := @Rules.log_two_false;
    let wcc := @Asym.wideTail false wbr 2 (rad) (id evt1056);
    let wcd := @Asym.wideTail false wbr 1 wbk wcc;
    let wce := @Rules.nat_mul m (2 ^ m);
    let wcf := @Rules.compareEq false (rab) (rad * rae) wce;
    let wcg := @Rules.nat_pow z 53;
    let wch := (@Rules.npowLit false (raa) 53 rfl).2;
    let wci := @Rules.Scale.left (10 ^ 6) ((((rac)⁻¹ ^ 2) ^ 7)⁻¹) false 1000000 1 (@Rules.Scale.pow 10 6 10 1 (@Rules.Scale.nat 10));
    let wcj := @Rules.inv_rules false (((rac)⁻¹ ^ 2) ^ 7);
    let wck := @Rules.Scale.nat 2;
    let wcl := @Rules.Scale.left (1 / 2) wai false 1 2 (@Rules.Scale.div 1 2 false 1 1 false 2 1 @Rules.Scale.one wck);
    let wcm := @Rules.Scale.linear (1 / 2 * Rules.L false (max 0 raa)) wai false 1 1 wcl;
    let wcn := (@Rules.pow_rules false (rah) m).2;
    let wco := @Rules.npowLit false ((rac)⁻¹ ^ 2) 7 rfl;
    let wcp := (@Rules.npowLit false ((rac)⁻¹) 2 rfl).2;
    let wcq := plusW (step wbW);
    let wcr := @Rules.Scale.K2 false;
    let wcs := @Rules.inv_rules false (rac);
    let wct := @Rules.nat_pow z 40;
    let wcu := @Rules.compareEq false (rac) (raa ^ 40) wct;
    let wcv := (@Rules.npowLit false (raa) 40 rfl).2;
    let wcw := plusW (step wbG);
    let wcx := @Rules.nat_pow 2 m;
    let wcy := @Monomial.Proof.single wbh;
    let wcz := @Monomial.Proof.single (rag);
    let wcA := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rak);
    let wcB := @Monomial.Proof.left (rae * 1);
    let wcC := @Monomial.Proof.merge (rad) (rae) (rad * 1) (rae * 1) (rad * (rae * 1)) (@Monomial.Proof.single (rad)) (@Monomial.Proof.single (rae)) (@Monomial.Proof.takeL (rad) 1 (rae * 1) (rae * 1) wcB);
    let wcD := @Monomial.Proof.single (raf);
    let wcE := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (raj * rab));
    let wcF := plusW (step wbw);
    let wcG := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab);
    let wcH := @Monomial.Proof.dist wbh (rab) (rad * rae) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (rad * rae)) wcG (@Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (rad *
       rae))) wce;
    let wcI := @Rules.Scale.Kinv false 2;
    let wcJ := @Rules.compareEq false (max 0 raa) (raa) (waP.2.2.1 ((@Rules.nat_rules z).1));
    let wcK := @Rules.compareEq false wai wak wcJ;
    let wcL := sP 1048576 wbY;
    let wcM := stack wbr (stack waE waF);
    let wcN := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wcM;
    let wcO := step (start wcM);
    let wcP := @RealTerm.weaken way wbr (endLT (Pack.zeroP wcN) (minusW (start wcM)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wcN) (plusW wcO) waL)) (testLE (sM 1048576 (minusW wcO)) (plusW (start wcM)) ((@Asym.costSpecs wbr 1048576 waE (@Asym.envelopeLeft
       wbr wbn wbq wbS)).1))) rfl);
    let wcQ := @Rules.mul_rules false (rad) (@Rules.L false (rah));
    let wcR := wcQ.2.2.2.2;
    let wcS := @chainWS way wbr (rad) wcP (@Asym.wideHead false wbr 3 (rad) (id evt1056));
    let wcT := stack wao (stack 1 (@Pack.Slots.nil 676));
    let wcU := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wcT;
    let wcV := step (start wcT);
    let wcW := endLT (Pack.zeroP wcU) (minusW (start wcT)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wcU) (plusW wcV) (@RealTerm.weaken way 1 waJ))) (testLT (sM 69 (minusW wcV)) (sP 100 (plusW (start wcT))) wcb.1)) rfl;
    let wcX := @Rules.mul_rules false (rad) (rah ^ m);
    let wcY := @Pack.Slots.nil 12;
    let wcZ := stack 2 (stack 1 wcY);
    let wda := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wcZ;
    let wdb := step (start wcZ);
    let wdc := wcn.1 (endLT (Pack.zeroP wda) (minusW (start wcZ)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wda) (plusW wdb) waJ)) (testRev (sM 2 (minusW wdb)) (plusW (start wcZ)) (@Rules.Scale.linear 2 1 false 2 0 wck))) rfl);
    let wdd := @Asym.wideTail false waE 2 (raa) (id evt368);
    let wde := @Asym.wideHead false waE 2 wak wdd;
    let wdf := @chainWS way waE wak waM wde;
    let wdg := @chainSW way wak wai wdf (@RealTerm.eqGe wai wak wcJ);
    let wdh := (@Rules.Scale.lift false (1 / 2 * Rules.L false (max 0 raa)) wai false 1 2 wcl rfl).1 wdg;
    let wdi := @Rules.mul_rules false (rad * rae) (raa ^ 53);
    let wdj := (@Rules.mul_rules false (rad) (rae)).1 wcS (@chainSW way (rah ^ m) (rae) wdc (@RealTerm.eqGe (rae) (rah ^ m) wcx));
    let wdk := stack (1 / 2 * Rules.L false (max 0 raa)) (stack wai wcY);
    let wdl := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wdk;
    let wdm := step (start wdk);
    let wdn := ((@Rules.log_rules false (1 / 2 * Rules.L false (max 0 raa))).2).1 (@RealTerm.weaken way (1 / 2 * Rules.L false (max 0 raa)) (endLT (Pack.zeroP wdl) (minusW (start wdk)) 1 (sumW (testLT (Pack.zeroM wdl) (plusW wdm) wdg) (testRev (minusW wdm) (sP
       2 (plusW (start wdk))) wcm)) rfl));
    let wdo := @Rules.mul_rules false wbh (rab);
    let wdp := stack wbh (stack waC (stack wbg wcY));
    let wdq := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdp;
    let wdr := Pack.zeroM wdq;
    let wds := step (start wdp);
    let wdt := @Pack.Slots.nil 8;
    let wdu := stack wbf (stack wbg wdt);
    let wdv := Pack.zeroP (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wdu);
    let wdw := step (start wdu);
    let wdx := @Pack.Slots.nil 32;
    let wdy := stack wbe (stack wbf wdx);
    let wdz := step (start wdy);
    let wdA := Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 1)) wdy;
    let wdB := stack wbe (stack wbd wcY);
    let wdC := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wdB;
    let wdD := step (start wdB);
    let wdE := stack wbc (stack wbd wdt);
    let wdF := step (start wdE);
    let wdG := Pack.zeroM (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) wdE);
    let wdH := stack wak (stack wbb (@Pack.Slots.nil 164));
    let wdI := Pack.Env.mk 164 (Pack.up 164 (Pack.up 164 1)) wdH;
    let wdJ := step (start wdH);
    let wdK := @Rules.Scale.K false 15625 1;
    let wdL := stack wdK (stack wah (stack waC wdx));
    let wdM := Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 1))) wdL;
    let wdN := step (start wdL);
    let wdO := Pack.zeroM wdM;
    let wdP := @Rules.Scale.K false 5 1;
    let wdQ := stack wdK (stack wdP (@Pack.Slots.nil 28));
    let wdR := Pack.Env.mk 28 (Pack.up 28 (Pack.up 28 1)) wdQ;
    let wdS := step (start wdQ);
    let wdT := stack wao (stack wdP (@Pack.Slots.nil 3400));
    let wdU := Pack.Env.mk 3400 (Pack.up 3400 (Pack.up 3400 1)) wdT;
    let wdV := step (start wdT);
    let wdW := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
    let wdX := @Rules.Scale.Kpower false 15625 6 5 rfl;
    let wdY := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
    let wdZ := (@Rules.Scale.lift false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ((((rac)⁻¹ ^ 2) ^ 7)⁻¹) false 1000000 1 wci rfl).1 (wcj.2.1 (wco.2.1 (wcp.1 (wcs.2.1 (@chainSW way (raa ^ 40) (rac) (wcv.1 waN) (@RealTerm.eqGe (rac) (raa ^ 40) wct))))));
    let wea := endLT (Pack.zeroP wdq) (minusW (start wdp)) 0 (sumW (testLT wdr (plusW (step wds)) (endLT wdv (minusW wdw) 0 (sumW (testLT (minusW (start wdu)) wdv (endLT (plusW wdz) (Pack.zeroM wdA) 0 (sumW (mulW 6 (testLT (minusW (start wdy)) (Pack.zeroP wdA)
       (endLT (plusW (start wdB)) (Pack.zeroM wdC) 0 (sumW (mulW 1 (testLT (minusW wdD) (Pack.zeroP wdC) (endLT (plusW wdF) wdG 0 (sumW (testLT wdG (plusW (start wdE)) (@chainSW way wbb wbc (endLT (Pack.zeroP wdI) (minusW wdJ) 0 (sumW (mulW 39 (testLT
       (Pack.zeroM wdI) (plusW (start wdH)) wdf)) (testRev (sM 40 (minusW (start wdH))) (plusW wdJ) wcv.2.1)) rfl) (@RealTerm.eqGe wbc wbb wcu))) (testEq (minusW wdF) (minusW (start wdE)) wcs.1)) rfl))) (testEq (minusW (start wdB)) (sP 2 (plusW wdD)) wcp.2.1))
       rfl))) (testEq (minusW wdz) (sP 7 (plusW (start wdy))) wco.2.2.1)) rfl)) (testRev (nM (plusW (start wdu))) (plusW wdw) wcj.1)) rfl)) (sumW (testLE wdr (plusW wds) (@RealTerm.weaken way waC (endLT (Pack.zeroP wdM) (minusW (step wdN)) 0 (sumW (mulW 5
       (testLT wdO (plusW wdN) (@chainSW way wao wah wcW (@RealTerm.eqGe wah wao wcr)))) (sumW (testLE wdO (plusW (start wdL)) (@RealTerm.weaken way wdK (endLT (Pack.zeroP wdR) (minusW (start wdQ)) 0 (sumW (mulW 5 (testLT (Pack.zeroM wdR) (plusW wdS) (endLT
       (Pack.zeroP wdU) (minusW wdV) 255 (sumW (mulW 593 (testLT (Pack.zeroM wdU) (plusW (start wdT)) wcW)) (testLE (sM 594 (minusW (start wdT))) (sP 256 (plusW wdV)) wdW)) rfl))) (testRev (sM 6 (minusW wdS)) (plusW (start wdQ)) wdX)) rfl))) (testRev (aM (sM 6
       (minusW wdN)) (minusW (start wdL))) (plusW (step wdN)) wdY))) rfl))) (testRev (aM (minusW (step wds)) (minusW wds)) (plusW (start wdp)) wdZ))) rfl;
    let web := stack wao (stack 1 (@Pack.Slots.nil 1352));
    let wec := step (start web);
    let wed := @RealTerm.scale kQ2 1;
    let wee := @Rules.L false wal;
    let wef := @Asym.wideTail false waE 1 wak wdd;
    let weg := stack wee (stack wao (stack wbt (stack 1 (@Pack.Slots.nil 576555600))));
    let weh := step (start weg);
    let wei := Pack.Env.mk 576555600 (Pack.up 576555600 (Pack.up 576555600 (Pack.up 576555600 (Pack.up 576555600 1)))) weg;
    let wej := step (step weh);
    let wek := start (stack wao (stack 1 (@Pack.Slots.nil 680)));
    let wel := start (stack waE (stack waC (stack 1 (@Pack.Slots.nil 15833498624))));
    let wem := step (step wel);
    let wen := start (stack wdK (stack wah (stack waC (stack 1 (@Pack.Slots.nil 55670000)))));
    let weo := step (step wen);
    let wep := minusW (step weo);
    let weq := start (stack wah (stack wao (stack 1 (@Pack.Slots.nil 1076))));
    let wer := step (step weq);
    let wes := start (stack wdK (stack wdP (stack 1 (@Pack.Slots.nil 850232))));
    let wet := step (step wes);
    let weu := start (stack wao (stack wdP (stack 1 (@Pack.Slots.nil 503944))));
    let wev := step (step weu);
    let wew := (@Asym.costSpecs waE 1048576 waC (@Asym.envelopeRight waE waB waD waK)).1;
    let wex := @RealTerm.notLe wal wed (@revLe (@RealTerm.le wal wed) wee (@RealTerm.add wbt (@RealTerm.scale 64 wao)) (@Rules.compareLe false false false 0 64 wal 1 (@chainWS way waE wal waM (@Asym.wideHead false waE 1 wal wef))) (endLT (aP (plusW (step weh))
       (sP 64 (plusW weh))) (minusW (start weg)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step weh)) (Pack.zeroP wei) (@RealTerm.eqLe wbt way wbZ))) (mulW 63 (testLT (sM 10 (minusW weh)) (sP 7 (plusW wej)) (endLT (sP 10 (plusW wek)) (sM 7 (minusW (step wek))) 9
       (testLT (sM 100 (minusW wek)) (sP 70 (plusW (step wek))) wcb.2) rfl)))) (sumW (mulW 9 (testLT (sM 14413824 (minusW wej)) (plusW (start weg)) (@chainSW (@RealTerm.scale 14413824 1) waE wee (endLT (sP 14413824 (plusW wem)) (minusW wel) 255 (sumW (mulW
       1048575 (testLT (sM 3519 (minusW wem)) (sP 256 (plusW (step wel))) (endLT (sP 3519 (plusW (step weo))) (sM 256 (minusW weo)) 2499 (sumW (mulW 38399 (testLT (sM 69 wep) (sP 100 (plusW (step wen))) (endLT (sP 69 (plusW wer)) (sM 100 (minusW weq)) 0 (sumW
       (testLT (sM 69 (minusW wer)) (sP 100 (plusW (step weq))) wcb.1) (mulW 99 (testRev (minusW (step weq)) (plusW weq) wcr))) rfl))) (sumW (mulW 99 (testLT (sM 61479 wep) (sP 6400 (plusW wen)) (endLT (sP 61479 (plusW wet)) (sM 6400 (minusW wes)) 1 (sumW
       (mulW 5 (testLT (sM 20493 (minusW wet)) (sP 12800 (plusW (step wes))) (endLT (sP 20493 (plusW wev)) (sM 12800 (minusW (step weu))) 1 (sumW (mulW 593 (testLT (sM 69 (minusW wev)) (sP 100 (plusW weu)) wcb.1)) (mulW 99 (testLE (sM 594 (minusW weu)) (sP 256
       (plusW (step weu))) wdW))) rfl))) (mulW 12799 (testRev (sM 6 (minusW (step wes))) (plusW wes) wdX))) rfl))) (mulW 639999 (testRev (aM (sM 6 (minusW (step wen))) (minusW wen)) (plusW weo) wdY)))) rfl))) (mulW 255 (testLE (sM 1048576 (minusW (step wel)))
       (plusW wel) wew))) rfl) (@RealTerm.weaken waE wee (@Asym.wideHead false waE 0 wee (@Asym.wideTail false waE 0 wal wef)))))) (mulW 144137791 (testLT (Pack.zeroM wei) (plusW wej) waJ)))) rfl));
    let wey := stack (1 / 2 * Rules.L false (max 0 raa)) (stack wbb (stack wbh (stack wbc (stack wdP (stack wbd (stack wdK (stack wag (stack wah (stack waj (stack wbe (stack wal (stack wak (stack wai (stack wan (stack waC (stack wao (stack wbf (stack wbg
       (stack 1 (@Pack.Slots.nil kQ3))))))))))))))))))));
    let wez := step (start wey);
    let weA := step (step wez);
    let weB := step (step weA);
    let weC := step (step weB);
    let weD := step (step weC);
    let weE := step (step weD);
    let weF := plusW (step weE);
    let weG := step (step weE);
    let weH := step (step weG);
    let weI := step (step weH);
    let weJ := step (step weI);
    let weK := minusW (step weH);
    let weL := minusW (step weC);
    let weM := @RealTerm.scale 128 (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (rad * rae));
    let weN := @Rules.L false (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (rad * rae));
    let weO := stack (1 / 2 * Rules.L false (max 0 raa)) (stack waa (stack wbi (stack wad (stack wbh (stack wae (stack waf (stack wag (stack waj (stack wam (stack wan (stack wbj (stack wab (stack wac (stack wbb (stack wbc (stack wbd (stack weN (stack wah
       (stack wbe (stack wbs (stack wal (stack wak (stack waE (stack wai (stack waC (stack wao (stack wbf (stack 1 (stack wbg (@Pack.Slots.nil kQ4))))))))))))))))))))))))))))));
    let weP := step (start weO);
    let weQ := step (step weP);
    let weR := step (step weQ);
    let weS := step (step weR);
    let weT := step (step weS);
    let weU := step (step weT);
    let weV := step (step weU);
    let weW := step (step weV);
    let weX := step (step weW);
    let weY := step (step weX);
    let weZ := step (step weY);
    let wfa := step (step weZ);
    let wfb := step (step wfa);
    let wfc := plusW (step wfb);
    let wfd := plusW (step weZ);
    let wfe := step (step wfb);
    let wff := plusW (step wfe);
    let wfg := step (step wfe);
    let wfh := minusW (start weO);
    let wfi := @Rules.compareEq false (√raa * raa ^ 2 * rab) (√raa * raa ^ 2 * (rad * rae)) (@Monomial.Proof.dist (√raa * raa ^ 2) (rab) (rad * rae) (√raa * raa ^ 2 * rab) (√raa * raa ^ 2 * (rad * rae)) (@Monomial.Proof.rfl' (√raa * raa ^ 2 * rab))
       (@Monomial.Proof.rfl' (√raa * raa ^ 2 * (rad * rae))) wce);
    let wfj := @Rules.compareEq false (√raa * raa ^ 2) (raa ^ 2 * max 0 raa ^ (1 / 2)) waT;
    let wfk := waO.2.1 waP.1;
    let wfl := waz.2.2.2.2.2.2.2.2.2.2.1 waQ;
    let wfm := sP 1048576 wff;
    let wfn := @Rules.mul_rules false (√raa * raa ^ 2) (rad * rae);
    let wfo := wfn.2.2.2.2.2.2.2.2.2.2.1 (wfn.1 waU wdj);
    let wfp := plusW (step wax);
    let wfq := @Rules.mul_rules false (raa ^ 2) (rad * rae);
    Classical.byContradiction (fun hB3394 =>
    let wfr := @Asym.realNLe (raf * (raf * rab) * (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)) (Real.exp (√raa * raa ^ 2 * rab)) hB3394;
    let wfs := @chainWS way (Real.exp (√raa * raa ^ 2 * rab)) (raf * (raf * rab) * (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)) (@RealTerm.weaken way (Real.exp (√raa * raa ^ 2 * rab)) wba.1) wfr;
    let wft := @RealTerm.notLe (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4) way (@revLe (@RealTerm.le (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4) way) (raf * (raf * rab) * (Real.exp (raa ^ 2 * rab) * (10 ^ 6
       * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)) way (waZ.1 (waX.1 waW (waV.1 waW ((@Rules.nat_rules count9).1)))) wfs);
    let wfu := @RealTerm.notLe (raf * (raf * rab)) way (@revLe waY (raf * (raf * rab) * (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)) way (@skipGuard waY (@RealTerm.le way (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^
       count4)) (@RealTerm.le (raf * (raf * rab) * (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)) way) waZ.2.1 (@RealTerm.weaken way (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4) wft)) wfs);
    let wfv := @RealTerm.notLe (rab) way (@revLe (@RealTerm.le (rab) way) (raf * rab) way (waV.2.1 waW) (@RealTerm.notLe (raf * rab) way (@revLe (@RealTerm.le (raf * rab) way) (raf * (raf * rab)) way (waX.2.1 waW) wfu)));
    let wfw := (@Rules.mul_rules false (√raa * raa ^ 2) (rab)).1 waU wfv;
    let wfx := wdo.1 wea wfv;
    let wfy := wdo.2.2.2.2.2.2.2.2.2.2.1 wfx;
    endW (sumW (sumW (sumW (sumW (mulW 99 (testLE (minusW (step war)) (aP (plusW (step was)) (sP 3 (plusW wax))) (@Rules.compareLe false false false 0 3 (√raa * raa ^ 2 * rab) (raa ^ 2 * rab) wfw (endLE (plusW wbO) (sM 8 (minusW wbJ)) 3276799 (sumW (sumW (sumW
       (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW (step wbx))) wbR ((@Asym.costSpecs wbr 1048576 (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rai) (@Asym.envelopeRight wbr wbo wbp wbT)).1))) (sumW (mulW
       4499494493156925207610319777035150285268850603113356862430644438239805439 (testLT wbU wbY waJ)) (mulW kQ5 (testRev wbU (plusW wbX) wbZ)))) (sumW (mulW 2439180852283650989284443610622912497415300849860607 (testLT (sM 100 wca) (sP 70 wbY) wcb.2)) (sumW
       (mulW 48357763275537895895806771199 (testLT (minusW (step wbQ)) (plusW wbP) (@Asym.wideHead false wbr 0 wbm (@Asym.wideTail false wbr 0 wbl wcd)))) (mulW 26214399 (testRev (minusW wbO) (plusW (step wbO)) wba.2))))) (sumW (sumW (mulW kQ6 (testRev (minusW
       (step wbG)) (plusW wbM) wcf)) (sumW (mulW 26214399 (testEq (minusW (step wbL)) (plusW wbG) (@Rules.compareEq false (raf) (raa ^ 53) wcg))) (mulW 26214399 (testEq (minusW (step wbK)) (plusW wbJ) ((@Rules.exp_false (raa ^ 2 * rab)).2))))) (sumW (mulW
       26214399 (testEq (minusW wbK) (plusW (step wbH)) ((((@Rules.pow_rules false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) count4).2).2).1))) (sumW (mulW 52428799 (testEq (minusW wbG) (sP 53 (plusW wbW)) wch.2.1)) (mulW 50706789984410424726841480891596799 (testRev
       (sM 1000000 (minusW (step wbF))) (plusW (step wbI)) (@Rules.Scale.linear (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ((((rac)⁻¹ ^ 2) ^ 7)⁻¹) false 1000000 0 wci))))))) (sumW (sumW (sumW (mulW kQ7 (testRev (nM (plusW (step wbD))) (plusW wbE) wcj.1)) (sumW (mulW kQ8
       (testEq (sM 2 (minusW (step wbE))) (plusW wbD) wcm)) (mulW kQ9 (testRev (minusW wbC) (plusW (step wbC)) wcn.2.1)))) (sumW (mulW kQ7 (testEq (minusW (step wbD)) (sP 7 (plusW (step wbB))) wco.2.2.1)) (sumW (mulW
       23261841318928251164287983041981815193599999999 (testEq (minusW (step wbB)) (sP 2 (plusW (step wbz))) wcp.2.1)) (mulW kQ10 (testEq (minusW wbB) wcq wcr))))) (sumW (sumW (mulW kQ11 (testEq (minusW (step wbz)) (minusW wbz) wcs.1)) (sumW (mulW kQ11
       (testRev (minusW (step wby)) (plusW wbz) wcu)) (mulW kQ11 (testRev (sM 40 (minusW wbW)) (plusW (step wby)) wcv.2.1)))) (sumW (sumW (mulW 26214399 (testEq (minusW wbL) (plusW (step wbv)) (@Rules.compareEq false (raf * rab) (raf * (rad * rae))
       (@Monomial.Proof.dist (raf) (rab) (rad * rae) (raf * rab) (raf * (rad * rae)) (@Monomial.Proof.rfl' (raf * rab)) (@Monomial.Proof.rfl' (raf * (rad * rae))) wce)))) (mulW kQ9 (testRev (minusW wbv) wcw (@Rules.compareEq false (rad * rae) (rad * rah ^ m)
       (@Monomial.Proof.dist (rad) (rae) (rah ^ m) (rad * rae) (rad * rah ^ m) (@Monomial.Proof.rfl' (rad * rae)) (@Monomial.Proof.rfl' (rad * rah ^ m)) wcx))))) (sumW (mulW 26214399 (testEq (minusW (step wbH)) (aP (plusW wby) (plusW (step wbx)))
       (@Monomial.Proof.dist wbh (rag) (@RealTerm.add (rak) (rai)) (rag * Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹)) (@RealTerm.add (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rak) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rai))
       (@Monomial.Proof.join (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rag) (rag * Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹)) (rag * (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1)) (@Monomial.Proof.merge wbh (rag) (Rules.L false (10 ^ 6 *
       (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1) (rag * 1) (rag * (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1)) wcy wcz (@Monomial.Proof.takeR (rag) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1) 1 (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1)
       (@Monomial.Proof.right (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1)))) (@Monomial.Proof.merge (rag) wbh (rag * 1) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1) (rag * (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1)) wcz wcy
       (@Monomial.Proof.takeL (rag) 1 (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1) (@Monomial.Proof.left (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * 1))))) (@Monomial.Proof.add wbh (rak) (rai)
       (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rak) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rai) wcA (@Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rai))) (@Rules.nat_add (12 * count9) (8 * z ^ 53))))) (mulW
       26214399 (testEq (minusW (step wbv)) (plusW (start wbu)) (@Rules.compareEq false (raf * (rad * rae)) (rad * rae * raa ^ 53) (@Monomial.Proof.dist (rad * rae) (raf) (raa ^ 53) (raf * (rad * rae)) (rad * rae * raa ^ 53) (@Monomial.Proof.join (rad * rae *
       raf) (raf * (rad * rae)) (rad * (raf * (rae * 1))) (@Monomial.Proof.merge (rad * rae) (raf) (rad * (rae * 1)) (raf * 1) (rad * (raf * (rae * 1))) wcC wcD (@Monomial.Proof.takeL (rad) (rae * 1) (raf * 1) (raf * (rae * 1)) (@Monomial.Proof.takeR (raf)
       (rae * 1) 1 (rae * 1) (@Monomial.Proof.right (rae * 1))))) (@Monomial.Proof.merge (raf) (rad * rae) (raf * 1) (rad * (rae * 1)) (rad * (raf * (rae * 1))) wcD wcC (@Monomial.Proof.takeR (rad) (raf * 1) (rae * 1) (raf * (rae * 1)) (@Monomial.Proof.takeL
       (raf) 1 (rae * 1) (rae * 1) wcB)))) (@Monomial.Proof.rfl' (rad * rae * raa ^ 53)) wcg))))))))) (sumW (sumW (sumW (sumW (mulW 26214399 (testEq (minusW wby) (plusW wbx) (@Monomial.Proof.dist wbh (rak) (raj * rab) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^
       7)⁻¹) * rak) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (raj * rab)) wcA wcE (@Rules.nat_mul 12 count9)))) (sumW (mulW 26214399 (testEq (minusW wbx) (sP 12 wcF) (@Monomial.Proof.dist wbh (raj * rab) (@RealTerm.scale 12 (rab)) (Rules.L false (10 ^
       6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (raj * rab)) (@RealTerm.scale 12 (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab)) wcE (@Monomial.Proof.scale wbh 12 (rab) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab) wcG) (@Rules.Scale.linear (raj * rab)
       (rab) false 12 0 (@Rules.Scale.left (raj) (rab) false 12 1 (@Rules.Scale.nat 12)))))) (mulW 2936012799 (testEq (minusW (step wbw)) (plusW wbw) wcH)))) (sumW (mulW kQ10 (testRev (nM (plusW wbB)) (plusW wbH) wcI)) (sumW (mulW 48357763275537895895806771174
       (testLE (sM 1048576 (minusW (step wbI))) wbR ((@Asym.costSpecs wbr 1048576 (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) (@Asym.envelopeLeft wbr wbo wbp wbT)).1))) (mulW 26214399 (testLT (minusW (step wbO)) (plusW (step wbN)) (@liftLt false (Real.exp (√raa * raa ^ 2
       * rab)) (raf * (raf * rab) * (Real.exp (raa ^ 2 * rab) * (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)) wfr wba.1)))))) (sumW (sumW (mulW kQ8 (testEq (minusW wbD) (plusW wbW) wcJ)) (sumW (mulW kQ10 (testRev (minusW wbV) (plusW wbI) wcK)) (mulW 26214399
       (testEq (minusW (step wbN)) (aP (plusW wbN) (plusW (step wbM))) (waZ.2.2.2.2.2.1 wfs))))) (sumW (sumW (mulW 11259169149104947199 (testLT (sM 65536 (minusW (step wbP))) (aP (plusW wbQ) wcL) (((@Rules.log_rules false wbk).2).1 (@RealTerm.weaken way wbk
       (@chainWS way wbr wbk wcP (@Asym.wideHead false wbr 2 wbk wcc)))))) (mulW 737880909355741819699199 (testLT (sM 65536 (minusW wbP)) (aP (plusW (step wbP)) wcL) (((@Rules.log_rules false wbl).2).1 (@RealTerm.weaken way wbl (@chainWS way wbr wbl wcP
       (@Asym.wideHead false wbr 1 wbl wcd))))))) (sumW (mulW kQ5 (testRev (aM (minusW wbQ) (minusW wbA)) (plusW (step wbA)) (wcR.2.2.2.2.2.2.1 (wcQ.1 wcS wcW)))) (mulW kQ9 (testLT (sM 65536 (minusW (step wbA))) (aP (plusW wbC) wcL) (((@Rules.log_rules false
       (rad * Rules.L false rah)).2).1 (wcR.1 ((@Rules.nat_rules m).1) (@RealTerm.weaken way wao wcW))))))))) (sumW (sumW (sumW (mulW kQ9 (testRev (aM (minusW wbQ) (minusW (step wbC))) (plusW wbv) (wcX.2.2.2.2.2.2.2.2.2.2.1 (wcX.1 wcS wdc)))) (sumW (mulW kQ10
       (testRev (aM (minusW wbI) (minusW wbH)) (plusW (step wbJ)) wdh)) (mulW 26214399 (testEq (minusW wbN) (aP (plusW (step wbL)) (plusW wbL)) (waX.2.2.2.2.2.2.1 wfu))))) (sumW (mulW 26214399 (testEq (minusW (step wbM)) (aP (plusW (step wbK)) (plusW wbK))
       ((((((((((((@Rules.mul_rules false (Real.exp (raa ^ 2 * rab)) ((10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) ^ count4)).2).2).2).2).2).2).2).2).2).2).1 wft))) (sumW (mulW 50706789984410424726841480891596799999999 (testLT (sM 65536 (minusW wbE)) (aP (plusW (step
       wbF)) wcL) (((@Rules.log_rules false ((((rac)⁻¹ ^ 2) ^ 7)⁻¹)).2).1 (wcj.2.2.2.1 (wco.1 ((@Rules.powEvenRules ((rac)⁻¹) 2 (@Rules.powEven 1)).1)))))) (mulW 26214399 (testEq (minusW (start wbu)) (aP wcw (plusW wbG)) (wdi.2.2.2.2.2.2.2.2.2.2.1 (wdi.1 wdj
       (wch.1 waN)))))))) (sumW (sumW (mulW 3721894611028520186286077286717090430970442547199 (testLT (sM 65536 (minusW (step wbJ))) (aP (plusW (step wbE)) wcL) wdn)) (sumW (mulW kQ6 (testRev (aM (minusW wbF) (minusW wbM)) (plusW (step wbV)) wfy)) (mulW
       2621439999 (testLT (sM 65536 (minusW (step wbV))) (aP wcF wcL) (((@Rules.log_rules false (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab)).2).1 (@RealTerm.weaken way (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab) wfx)))))) (sumW (sumW
       (mulW kQ5 (testLT (minusW wbX) (aP (plusW wbA) (sP 1 wcq)) (@Rules.compareLt false false false 0 1 1 wao waJ (endLT (plusW wec) (sM 2 (minusW (start web))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wec)) (sP 100 (plusW (start web))) wcb.1)) (mulW 37
       (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) web)) (plusW wec) waJ))) rfl)))) (mulW 243918085228365098928444361062291238484250721465139199 (testLT (sM kQ2 (minusW (step wbX))) (plusW wbV) wex))) (sumW (mulW kQ6 (testLE (aM
       (minusW wbV) (sM 9 wca)) (plusW wbF) (@Rules.compareLe false false false 9 0 wak wbh wdf (endLE (sP 512 weF) (minusW (step wez)) 6399 (sumW (sumW (sumW (sumW (mulW 742764023571228164267043806369 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up
       kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3
       1)))))))))))))))))))) wey)) (plusW weJ) waJ)) (mulW 402651908 (testLT (sM 100 weK) (sP 70 (plusW weJ)) wcb.2))) (sumW (mulW 6399 (testRev (nM (plusW weI)) (plusW (step weI)) wcj.1)) (sumW (mulW 307199 (testEq (sM 2 (minusW (start wey))) (plusW weG)
       wcm)) (mulW 6399 (testEq (minusW weI) (sP 7 (plusW (step weD))) wco.2.2.1))))) (sumW (sumW (mulW 6399 (testRev (aM (sM 6 weL) (minusW (step weB))) (plusW weH) wdY)) (mulW 44799 (testEq (minusW (step weD)) (sP 2 (plusW weB)) wcp.2.1))) (sumW (mulW
       40265279999 (testEq weL (plusW (step weH)) wcr)) (sumW (mulW 6399 (testRev (sM 6 (minusW (step weA))) (plusW (step weB)) wdX)) (mulW 89599 (testEq (minusW weB) (minusW weA) wcs.1)))))) (sumW (sumW (sumW (mulW 149 (testLE (sM 594 weK) (sP 256 (plusW
       (step weA))) wdW)) (mulW 89599 (testRev (minusW wez) (plusW weA) wcu))) (sumW (mulW 89599 (testRev (sM 40 (minusW (step weE))) (plusW wez) wcv.2.1)) (sumW (mulW kQ12 (testRev (nM (plusW (step weC))) (plusW weC) wcI)) (mulW 307199 (testEq (minusW weG)
       weF wcJ))))) (sumW (sumW (mulW kQ12 (testRev (minusW weE) (plusW weD) wcK)) (mulW kQ12 (testRev (aM (minusW weD) (minusW weC)) (plusW (step weG)) wdh))) (sumW (mulW 614399 (testLT (sM 65536 (minusW (step weG))) (aP (plusW (start wey)) (sP 1048576 (plusW
       weJ))) wdn)) (sumW (mulW 6399 (testRev (aM (minusW (step weI)) (minusW weH)) (plusW (step wez)) wdZ)) (mulW kQ12 (testLT (sM kQ2 (minusW weJ)) (plusW weE) wex))))))) rfl)))) (mulW 22937599 (testLT (sM 128 (minusW wbw)) (plusW wbO) (@RealTerm.notLe (√raa
       * raa ^ 2 * rab) weM (@revLe (@RealTerm.le (√raa * raa ^ 2 * rab) weM) wac (@RealTerm.add weN (@RealTerm.scale 7 wao)) (@Rules.compareLe false false false 0 7 (√raa * raa ^ 2 * rab) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (rad * rae)) wfw)
       (endLT (aP (plusW weX) (sP 7 wfc)) (minusW weV) kQ13 (sumW (sumW (sumW (sumW (mulW 4 (testLT (minusW wfa) wfd wde)) (sumW (mulW 2069819900040563706693837321853665279 (testLT (Pack.zeroM (Pack.Env.mk kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up
       kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4
       (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 1)))))))))))))))))))))))))))))) weO)) wff waJ)) (mulW 1122075667955711 (testLT (sM 100 (minusW (step wfb))) (sP 70 wff) wcb.2)))) (sumW (sumW (mulW kQ13 (testEq
       (minusW weU) (plusW (step weR)) wcf)) (mulW kQ13 (testRev (sM 2 (minusW (step weZ))) (plusW weT) waA.2.1))) (sumW (mulW 5242879 (testEq (minusW wfg) (minusW wfe) wcj.1)) (mulW kQ14 (testEq (sM 2 wfh) (plusW (step wfa)) wcm))))) (sumW (sumW (mulW 5242879
       (testRev (sM 7 (minusW weY)) (plusW wfe) wco.2.2.1)) (sumW (mulW 36700159 (testRev (sM 2 (minusW (step weW))) (plusW weY) wcp.2.1)) (mulW kQ15 (testEq (minusW (step weX)) wfc wcr)))) (sumW (sumW (mulW 73400319 (testRev (nM (plusW weW)) (plusW (step
       weW)) wcs.1)) (mulW 73400319 (testEq (minusW weW) (plusW (step weV)) wcu))) (sumW (mulW 73400319 (testEq (minusW (step weV)) (sP 40 wfd) wcv.2.1)) (mulW kQ13 (testRev (minusW weR) (plusW weV) wfi)))))) (sumW (sumW (sumW (mulW kQ13 (testRev (minusW weQ)
       (plusW (step weU)) wfj)) (sumW (mulW kQ13 (testRev (minusW weX) (plusW (step weY)) (@Rules.compareEq false (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * rab) (Rules.L false (10 ^ 6 * (((rac)⁻¹ ^ 2) ^ 7)⁻¹) * (rad * rae)) wcH))) (mulW kQ15 (testRev
       (nM (plusW (step weX))) (plusW weS) wcI)))) (sumW (sumW (mulW 4 (testLE (sM 1048576 (minusW wfb)) (plusW wfa) wew)) (mulW kQ13 (testRev wfh (plusW weP) wfk))) (sumW (mulW kQ14 (testEq (minusW (step wfa)) wfd wcJ)) (mulW kQ15 (testRev (minusW weZ) (plusW
       (step weS)) wcK))))) (sumW (sumW (sumW (mulW kQ13 (testRev (aM (minusW weT) (minusW weP)) (plusW weQ) wfl)) (mulW kQ15 (testRev (aM (minusW (step weS)) (minusW weS)) (plusW (step weT)) wdh))) (sumW (mulW 1712114892789 (testLT (sM 65536 (minusW (step
       weT))) (aP (plusW (start weO)) wfm) wdn)) (mulW kQ13 (testRev (aM (minusW (step weU)) (minusW (step weR))) (plusW weR) wfo)))) (sumW (sumW (mulW 5242879 (testEq (minusW (step weQ)) (aP (plusW wfg) (plusW wfb)) wdZ)) (mulW 5242879 (testLT (sM 65536
       (minusW (step weP))) (aP (plusW (step weQ)) wfm) (((@Rules.log_rules false wbh).2).1 (@RealTerm.weaken way wbh wea))))) (sumW (mulW kQ13 (testEq (minusW (step weY)) (aP (plusW (step weP)) (plusW weU)) wfy)) (mulW kQ15 (testLT (sM kQ2 (minusW (step
       wfe))) (plusW weZ) wex))))))) rfl))))))))))) rfl)))) (mulW 120892581961462917361172269 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))))) wap)) wfp waJ))) (sumW (mulW 65538 (testLT (sM 100 (minusW wax)) (sP 70 wfp) wcb.2)) (mulW 6553599 (testEq (minusW (step wau)) (plusW wax)
       wcr)))) (sumW (sumW (mulW 99 (testRev (minusW wat) (plusW (step war)) wfi)) (mulW 99 (testRev (minusW was) (plusW (step waq)) wfj))) (sumW (mulW 99 (testEq (minusW (step was)) (plusW war) (@Rules.compareEq false (raa ^ 2 * rab) (raa ^ 2 * (rad * rae))
       (@Monomial.Proof.dist (raa ^ 2) (rab) (rad * rae) (raa ^ 2 * rab) (raa ^ 2 * (rad * rae)) (@Monomial.Proof.rfl' (raa ^ 2 * rab)) (@Monomial.Proof.rfl' (raa ^ 2 * (rad * rae))) wce)))) (mulW 6553599 (testRev (nM (plusW (step wau))) (plusW wau) wcI)))))
       (sumW (sumW (sumW (mulW 99 (testRev (minusW (start wap)) (plusW waq) wfk)) (mulW 6553599 (testRev (minusW (step wav)) (plusW wav) wcK))) (sumW (mulW 99 (testRev (aM (minusW waw) (minusW waq)) (plusW was) wfl)) (mulW 6553599 (testRev (aM (minusW wav)
       (minusW wau)) (plusW (step waw)) wdh)))) (sumW (sumW (mulW 99 (testEq (minusW war) (aP (plusW waw) (plusW (step wat))) (wfq.2.2.2.2.2.2.2.2.2.2.1 (wfq.1 (waA.1 waN) wdj)))) (mulW 99 (testLT (sM 65536 (minusW (step waw))) (aP (plusW (start wap)) (sP
       1048576 wfp)) wdn))) (sumW (mulW 99 (testRev (aM (minusW (step waq)) (minusW (step wat))) (plusW wat) wfo)) (mulW 6553599 (testLT (sM kQ2 (minusW (step wax))) (plusW (step wav)) wex)))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

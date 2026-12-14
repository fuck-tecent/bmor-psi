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
-- Arithmetic certificate for precisionSmall. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 447239987508528655955715486945534182823079754614940191009796294907749990400
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 10671255026640630214788821317000108858408960
private abbrev kQ3 : ℕ := 241785163922925834954352600
private abbrev kQ4 : ℕ := 198614452666014365414300029997433841987532934065834793393200
private abbrev kQ5 : ℕ := 5802843934150220038589644799
private abbrev kQ6 : ℕ := 24923405216147241085766831391218073599
private abbrev kQ7 : ℕ := 112589990684262399
private abbrev kQ8 : ℕ := 675539944105574399
private abbrev kQ9 : ℕ := 88544371553805847756799
private abbrev kQ10 : ℕ := 900719925474099199
private abbrev kQ11 : ℕ := 1351079888211148799
private abbrev kQ12 : ℕ := 22517998136852479
private abbrev kQ13 : ℕ := 343597383679
private abbrev kQ14 : ℕ := 11068215329211757363199
private abbrev kQ15 : ℕ := 2576980377599

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_precisionSmall
    (i : ℕ)
    (K : ℕ)
    (d : ℕ)
    (hi : 0 < i)
    (hk : 0 < K)
    (hd : 0 < d)
    (B : ℝ)
    (hb : 1 ≤ B)
    (z : ℕ)
    (m : ℕ)
    (evt599 : Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 ((Nat.cast i : ℝ))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast K : ℝ))) (@Asym.envelope (@Asym.costOf 1048576 B) (@Asym.costOf 1048576 ((Nat.cast d : ℝ) + 1))))) 3 (rc z))
    (evt622 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 ((Nat.cast i : ℝ))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast K : ℝ))) (@Asym.envelope (@Asym.costOf 1048576 B) (@Asym.costOf 1048576 ((Nat.cast d : ℝ) + 1)))))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ) ^ 54))) 3 (rc m)) :
    Real.exp (((rc d) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ i * Real.exp (-((rc z) ^ 44 * (rc (m * 2 ^ m)))) * (1 + (rc i) * (Real.exp (((rc d) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ i * Real.exp (((rc d) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) * Real.exp B)) ^ K ≤ Real.exp (-((rc z) ^ 43 * (rc (m * 2 ^ m)))) := by
  rw [show (rc (m * 2 ^ m)) / (rc z) ^ 54 = (rc (m * 2 ^ m)) * ((rc z) ^ 54)⁻¹ from div_eq_mul_inv ..]
  exact (
    let raa := (rc z);
    let rab := (rc (m * 2 ^ m));
    let rac := (rc d);
    let rad := (rc i);
    let rae := (rc m);
    let raf := (rc (2 ^ m));
    let rag := (rc 0);
    let rah := (rc K);
    let rai := (rc 2);
    let waa := @Rules.L false (1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)));
    let wab := @Rules.L false (rae * raf);
    let wac := @Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B);
    let wad := @Rules.L false (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B));
    let wae := @Rules.L false (rad);
    let waf := @Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)));
    let wag := @Rules.L false ((raa ^ 54)⁻¹ * (rae * raf));
    let wah := @Rules.L false (rae * rai ^ m);
    let wai := @Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i);
    let waj := @Rules.L false (rae);
    let wak := @Rules.L false waj;
    let wal := @Rules.L false wak;
    let wam := @Rules.L false 2;
    let wan := @Rules.L false wam;
    let wao := @Rules.L false (rae * Rules.L false rai);
    let wap := @Rules.L false (raa ^ 54);
    let waq := @Asym.costOf 1048576 1;
    let war := @Asym.costOf 1048576 2;
    let was := @Asym.costOf 1048576 (rad);
    let wat := @Asym.envelope war was;
    let wau := @Asym.envelope waq wat;
    let wav := @Asym.costOf 1048576 (rah);
    let waw := @Asym.costOf 1048576 B;
    let wax := @Asym.costOf 1048576 (rac + 1);
    let way := @Asym.envelope waw wax;
    let waz := @Asym.envelope wav way;
    let waA := @Asym.envelope wau waz;
    let waB := @Asym.costOf 1048576 waA;
    let waC := @Asym.costOf 1048576 (raa ^ 54);
    let waD := @Asym.envelope waB waC;
    let waE := @Rules.L false (raa);
    let waF := @Rules.L false waE;
    let waG := @Rules.L false waF;
    let waH := @Rules.L false (rai ^ m);
    let waI := @Rules.L false ((raa ^ 54)⁻¹);
    let waJ := @Rules.L false (Real.exp B);
    let waK := @Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)));
    let waL := @Rules.L false 1;
    let waM := stack wab (stack wac (stack wad (stack wae (stack ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (stack waf (stack wag (stack waa (stack (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (stack wah (stack ((rac + 1) * (rab * (raa ^ 54)⁻¹)
       * (rad - rag)) (stack ((rac + 1) * (rab * (raa ^ 54)⁻¹) * rag) (stack wai (stack ((raa ^ 54)⁻¹ * (rae * raf)) (stack (rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (stack wal (stack wak (stack wan (stack waj (stack wao (stack wap (stack waD (stack (raa ^
       54) (stack (rae * Rules.L false rai) (stack waG (stack waH (stack waF (stack waE (stack waI (stack waA (stack waJ (stack waK (stack B (stack (rad) (stack wam (stack (rab * (raa ^ 54)⁻¹) (stack waL (stack 1 (@Pack.Slots.nil
       kQ0))))))))))))))))))))))))))))))))))))));
    let waN := step (start waM);
    let waO := step (step waN);
    let waP := step (step waO);
    let waQ := step (step waP);
    let waR := step (step waQ);
    let waS := step (step waR);
    let waT := step (step waS);
    let waU := step (step waT);
    let waV := step (step waU);
    let waW := step (step waV);
    let waX := step (step waW);
    let waY := step (step waX);
    let waZ := step (step waY);
    let wba := step (step waZ);
    let wbb := step (step wba);
    let wbc := step (step wbb);
    let wbd := @RealTerm.reflex waA;
    let wbe := @Asym.envelopeRight waA wau waz wbd;
    let wbf := @Asym.envelopeRight waA wav way wbe;
    let wbg := Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up
       kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 1)))))))))))))))))))))))))))))))))))))) waM;
    let wbh := Pack.zeroM wbg;
    let wbi := step (step wbc);
    let wbj := step (step wbi);
    let wbk := step (step wbj);
    let wbl := @Rules.one_rule;
    let wbm := @Rules.log_one_rule false;
    let wbn := @Rules.log_two_false;
    let wbo := @Asym.wideTail false waA 2 (raa) (id evt599);
    let wbp := @Asym.wideTail false waA 1 waE wbo;
    let wbq := @Asym.wideHead false waA 0 waG (@Asym.wideTail false waA 0 waF wbp);
    let wbr := @Asym.wideTail false waD 2 (rae) (id evt622);
    let wbs := @Asym.wideTail false waD 1 waj wbr;
    let wbt := @Asym.wideHead false waD 0 wal (@Asym.wideTail false waD 0 wak wbs);
    let wbu := plusW (step waQ);
    let wbv := (@Rules.pow_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) i).2;
    let wbw := @Rules.exp_false ((rac + 1) * (rab * (raa ^ 54)⁻¹));
    let wbx := @Rules.exp_false B;
    let wby := (@Rules.pow_rules false (rai) m).2;
    let wbz := plusW (step waW);
    let wbA := @Rules.inv_rules false (raa ^ 54);
    let wbB := (@Rules.npowLit false (raa) 54 rfl).2;
    let wbC := @Rules.nat_pow 2 m;
    let wbD := @Rules.compareEq false (rae * raf) (rae * rai ^ m) (@Monomial.Proof.dist (rae) (raf) (rai ^ m) (rae * raf) (rae * rai ^ m) (@Monomial.Proof.rfl' (rae * raf)) (@Monomial.Proof.rfl' (rae * rai ^ m)) wbC);
    let wbE := @Monomial.Proof.single ((raa ^ 54)⁻¹);
    let wbF := @Monomial.Proof.single (rab);
    let wbG := @Monomial.Proof.right ((raa ^ 54)⁻¹ * 1);
    let wbH := @Monomial.Proof.left ((raa ^ 54)⁻¹ * 1);
    let wbI := @Monomial.Proof.merge (rab) ((raa ^ 54)⁻¹) (rab * 1) ((raa ^ 54)⁻¹ * 1) (rab * ((raa ^ 54)⁻¹ * 1)) wbF wbE (@Monomial.Proof.takeL (rab) 1 ((raa ^ 54)⁻¹ * 1) ((raa ^ 54)⁻¹ * 1) wbH);
    let wbJ := @Rules.nat_mul m (2 ^ m);
    let wbK := @Monomial.Proof.dist ((raa ^ 54)⁻¹) (rab) (rae * raf) (rab * (raa ^ 54)⁻¹) ((raa ^ 54)⁻¹ * (rae * raf)) (@Monomial.Proof.join ((raa ^ 54)⁻¹ * rab) (rab * (raa ^ 54)⁻¹) (rab * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.merge ((raa ^ 54)⁻¹) (rab) ((raa
       ^ 54)⁻¹ * 1) (rab * 1) (rab * ((raa ^ 54)⁻¹ * 1)) wbE wbF (@Monomial.Proof.takeR (rab) ((raa ^ 54)⁻¹ * 1) 1 ((raa ^ 54)⁻¹ * 1) wbG)) wbI) (@Monomial.Proof.rfl' ((raa ^ 54)⁻¹ * (rae * raf))) wbJ;
    let wbL := @Monomial.Proof.single (rac + 1);
    let wbM := @Monomial.Proof.takeL (rac + 1) 1 ((raa ^ 54)⁻¹ * 1) ((raa ^ 54)⁻¹ * 1) wbH;
    let wbN := @Monomial.Proof.merge (rac + 1) (rab * (raa ^ 54)⁻¹) ((rac + 1) * 1) (rab * ((raa ^ 54)⁻¹ * 1)) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) wbL wbI (@Monomial.Proof.takeR (rab) ((rac + 1) * 1) ((raa ^ 54)⁻¹ * 1) ((rac + 1) * ((raa ^ 54)⁻¹ * 1))
       wbM);
    let wbO := @Monomial.Proof.single (rad);
    let wbP := @Rules.Scale.nat 0;
    let wbQ := @Asym.envelopeLeft waA wau waz wbd;
    let wbR := @Asym.envelopeRight waA waq wat wbQ;
    let wbS := (@Asym.costSpecs waA 1048576 (rad) (@Asym.envelopeRight waA war was wbR)).1;
    let wbT := @RealTerm.reflex waD;
    let wbU := (@Asym.costSpecs waD 1048576 (raa ^ 54) (@Asym.envelopeRight waD waB waC wbT)).1;
    let wbV := sP 1048576 (plusW wbk);
    let wbW := @Rules.nat_rules i;
    let wbX := (@Rules.powEvenRules (raa) 54 (@Rules.powEven 27)).1;
    let wbY := ((@Rules.log_rules false (raa ^ 54)).2).1 wbX;
    let wbZ := @RealTerm.zero;
    let wca := @Pack.Slots.nil 4194308;
    let wcb := stack waA (stack 1 wca);
    let wcc := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wcb;
    let wcd := step (start wcb);
    let wce := endLT (Pack.zeroP wcc) (minusW (start wcb)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wcc) (plusW wcd) wbl)) (testLE (sM 1048576 (minusW wcd)) (plusW (start wcb)) ((@Asym.costSpecs waA 1048576 1 (@Asym.envelopeLeft waA waq wat wbQ)).1))) rfl;
    let wcf := @RealTerm.weaken wbZ waA wce;
    let wcg := ((@Rules.log_rules false waE).2).1 (@RealTerm.weaken wbZ waE (@chainWS wbZ waA waE wcf (@Asym.wideHead false waA 2 waE wbo)));
    let wch := plusW (step waZ);
    let wci := @chainWS wbZ waA waF wcf (@Asym.wideHead false waA 1 waF wbp);
    let wcj := ((@Rules.log_rules false waF).2).1 (@RealTerm.weaken wbZ waF wci);
    let wck := stack waA (stack waD wca);
    let wcl := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wck;
    let wcm := step (start wck);
    let wcn := @RealTerm.weaken wbZ waD (endLT (Pack.zeroP wcl) (minusW wcm) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wcl) (plusW (start wck)) wce)) (testLE (sM 1048576 (minusW (start wck))) (plusW wcm) ((@Asym.costSpecs waD 1048576 waA (@Asym.envelopeLeft
       waD waB waC wbT)).1))) rfl);
    let wco := ((@Rules.log_rules false waj).2).1 (@RealTerm.weaken wbZ waj (@chainWS wbZ waD waj wcn (@Asym.wideHead false waD 2 waj wbr)));
    let wcp := ((@Rules.log_rules false wak).2).1 (@RealTerm.weaken wbZ wak (@chainWS wbZ waD wak wcn (@Asym.wideHead false waD 1 wak wbs)));
    let wcq := @Rules.mul_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i) (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)));
    let wcr := wbv.1 wbw.1;
    let wcs := wcq.1 wcr wbw.1;
    let wct := wcq.2.2.2.2.2.2.2.2.2.2.1 wcs;
    let wcu := minusW (step waV);
    let wcv := @Rules.mul_rules false (rae) (@Rules.L false (rai));
    let wcw := @chainWS wbZ waD (rae) wcn (@Asym.wideHead false waD 3 (rae) (id evt622));
    let wcx := stack wam (stack 1 (@Pack.Slots.nil 676));
    let wcy := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wcx;
    let wcz := step (start wcx);
    let wcA := endLT (Pack.zeroP wcy) (minusW (start wcx)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wcy) (plusW wcz) (@RealTerm.weaken wbZ 1 wbl))) (testLT (sM 69 (minusW wcz)) (sP 100 (plusW (start wcx))) wbn.1)) rfl;
    let wcB := wcv.2.2.2.2.2.2.2.2.2.2.1 (wcv.1 wcw wcA);
    let wcC := ((@Rules.log_rules false (rae * Rules.L false rai)).2).1 (wcv.2.2.2.2.1 ((@Rules.nat_rules m).1) (@RealTerm.weaken wbZ wam wcA));
    let wcD := @Rules.mul_rules false (rae) (rai ^ m);
    let wcE := @Pack.Slots.nil 12;
    let wcF := stack 1 wcE;
    let wcG := stack 2 wcF;
    let wcH := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wcG;
    let wcI := step (start wcG);
    let wcJ := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
    let wcK := wby.1 (endLT (Pack.zeroP wcH) (minusW (start wcG)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wcH) (plusW wcI) wbl)) (testRev (sM 2 (minusW wcI)) (plusW (start wcG)) wcJ)) rfl);
    let wcL := wcD.2.2.2.2.2.2.2.2.2.2.1 (wcD.1 wcw wcK);
    let wcM := @Rules.mul_rules false ((raa ^ 54)⁻¹) (rae * raf);
    let wcN := wcM.2.2.2.2;
    let wcO := wbA.2.2.2.1 wbX;
    let wcP := (@Rules.nat_rules (m * 2 ^ m)).1;
    let wcQ := ((@Rules.log_rules false ((raa ^ 54)⁻¹ * (rae * raf))).2).1 (wcN.1 wcO (@chainWW wbZ (rab) (rae * raf) wcP (@RealTerm.eqLe (rab) (rae * raf) wbJ)));
    let wcR := @Rules.mul_rules false (rad) (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B);
    let wcS := stack (rad - rag) (stack (rad) (stack (rag) wcE));
    let wcT := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcS;
    let wcU := step (start wcS);
    let wcV := Pack.zeroM wcT;
    let wcW := @Rules.Scale.zeroLinear (rag) 1 false 1 wbP;
    let wcX := @RealTerm.eqGe (rag) wbZ wcW;
    let wcY := @Monomial.Proof.grew (rag) (rad) ((@Asym.natLt 0 i hi).1);
    let wcZ := @Rules.sub_rule (rad) (rag);
    let wda := endLT (Pack.zeroP wcT) (minusW wcU) 0 (sumW (testLE wcV (plusW (step wcU)) wcX) (sumW (testLT wcV (plusW (start wcS)) wcY) (testEq (minusW (start wcS)) (aP (plusW wcU) (minusW (step wcU))) wcZ))) rfl;
    let wdb := @Rules.mul_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (Real.exp B);
    let wdc := wdb.1 wcs wbx.1;
    let wdd := wcR.1 wda wdc;
    let wde := wcR.2.2.2.2.2.2.2.2.2.2.1 wdd;
    let wdf := wdb.2.2.2.2.2.2.2.2.2.2.1 wdc;
    let wdg := @chainWS wbZ waA (raa) wcf (@Asym.wideHead false waA 3 (raa) (id evt599));
    let wdh := wbA.2.1 (wbB.1 wdg);
    let wdi := (@Rules.mul_rules false (rae) (raf)).1 wcw (@chainSW wbZ (rai ^ m) (raf) wcK (@RealTerm.eqGe (raf) (rai ^ m) wbC));
    let wdj := wcN.2.2.2.2.2.2.1 (wcM.1 wdh wdi);
    let wdk := sP 1 (plusW (step wbi));
    let wdl := stack wam (stack 1 (@Pack.Slots.nil 1352));
    let wdm := step (start wdl);
    let wdn := @Rules.compareLt false false false 0 1 1 wam wbl (endLT (plusW wdm) (sM 2 (minusW (start wdl))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wdm)) (sP 100 (plusW (start wdl))) wbn.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352
       (Pack.up 1352 1)) wdl)) (plusW wdm) wbl))) rfl);
    let wdo := @RealTerm.scale kQ1 1;
    let wdp := stack waG (stack wam (stack waL (stack 1 (@Pack.Slots.nil 83888720))));
    let wdq := step (start wdp);
    let wdr := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wdp;
    let wds := @RealTerm.eqLe waL wbZ wbm;
    let wdt := step (step wdq);
    let wdu := start (stack wam (stack 1 (@Pack.Slots.nil 680)));
    let wdv := endLT (sP 10 (plusW wdu)) (sM 7 (minusW (step wdu))) 9 (testLT (sM 100 (minusW wdu)) (sP 70 (plusW (step wdu))) wbn.2) rfl;
    let wdw := start (stack waA (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wdx := step (step wdw);
    let wdy := @RealTerm.scale 2 1;
    let wdz := @RealTerm.notLe waF wdo (@revLe (@RealTerm.le waF wdo) waG (@RealTerm.add waL (@RealTerm.scale 64 wam)) (@Rules.compareLe false false false 0 64 waF 1 wci) (endLT (aP (plusW (step wdq)) (sP 64 (plusW wdq))) (minusW (start wdp)) 9 (sumW (sumW
       (mulW 9 (testLE (minusW (step wdq)) (Pack.zeroP wdr) wds)) (mulW 63 (testLT (sM 10 (minusW wdq)) (sP 7 (plusW wdt)) wdv))) (sumW (mulW 9 (testLT (sM 2097152 (minusW wdt)) (plusW (start wdp)) (@chainWS (@RealTerm.scale 2097152 1) waA waG (endLE (sP
       2097152 (plusW wdx)) (minusW wdw) 0 (sumW (mulW 1048575 (testLE (sM 2 (minusW wdx)) (plusW (step wdw)) (@RealTerm.eqGe 2 wdy wcJ))) (testLE (sM 1048576 (minusW (step wdw))) (plusW wdw) ((@Asym.costSpecs waA 1048576 2 (@Asym.envelopeLeft waA war was
       wbR)).1))) rfl) wbq))) (mulW 20971071 (testLT (Pack.zeroM wdr) (plusW wdt) wbl)))) rfl));
    let wdA := stack (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) (stack (1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) *
       Real.exp B))) wcF);
    let wdB := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdA;
    let wdC := step (start wdA);
    let wdD := Pack.zeroM wdB;
    let wdE := plusW (step wdC);
    let wdF := testLT wdD wdE wbl;
    let wdG := plusW (start wdA);
    let wdH := @Rules.add_rule 1 (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B));
    let wdI := testRev (aM (minusW (step wdC)) (minusW (start wdA))) (plusW wdC) wdH;
    let wdJ := @Pack.Slots.nil 16;
    let wdK := stack 1 wdJ;
    let wdL := start (stack (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) (stack (1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) *
       Real.exp B))) wdK));
    let wdM := step (step wdL);
    let wdN := stack (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) wcF;
    let wdO := step (start wdN);
    let wdP := stack wad (stack wam (stack waL (stack 1 (@Pack.Slots.nil 160))));
    let wdQ := step (start wdP);
    let wdR := Pack.Env.mk 160 (Pack.up 160 (Pack.up 160 (Pack.up 160 (Pack.up 160 1)))) wdP;
    let wdS := step (step wdQ);
    let wdT := stack wac (stack wad (stack wae wdK));
    let wdU := step (start wdT);
    let wdV := step (step wdU);
    let wdW := @RealTerm.eqGe waL wbZ wbm;
    let wdX := @liftLe false 1 (rad) (wbW.2 wda) wbl;
    let wdY := stack wac (stack waJ (stack waK wdK));
    let wdZ := step (start wdY);
    let wea := step (step wdZ);
    let web := stack waK (stack waf (stack wai wcE));
    let wec := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) web;
    let wed := Pack.zeroM wec;
    let wee := step (start web);
    let wef := @Rules.mul_rules false (rac + 1) (rab * (raa ^ 54)⁻¹);
    let weg := stack (rac) (stack 1 (stack (rac + 1) wcE));
    let weh := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) weg;
    let wei := step (start weg);
    let wej := Pack.zeroM weh;
    let wek := @Rules.add_rule (rac) 1;
    let wel := endLT (Pack.zeroP weh) (minusW (step wei)) 0 (sumW (testLE wej (plusW (start weg)) ((@Rules.nat_rules d).1)) (sumW (testLT wej (plusW wei) wbl) (testRev (aM (minusW (start weg)) (minusW wei)) (plusW (step wei)) wek))) rfl;
    let wem := @RealTerm.weaken wbZ (rac + 1) wel;
    let wen := @Rules.mul_rules false (rab) ((raa ^ 54)⁻¹);
    let weo := @RealTerm.eqGe waf ((rac + 1) * (rab * (raa ^ 54)⁻¹)) wbw.2;
    let wep := wen.1 (@chainSW wbZ (rae * raf) (rab) wdi (@RealTerm.eqGe (rab) (rae * raf) wbJ)) wdh;
    let weq := wef.1 wel wep;
    let wer := @chainSW wbZ ((rac + 1) * (rab * (raa ^ 54)⁻¹)) waf weq weo;
    let wes := @Monomial.Proof.rfl' 1;
    let wet := start (stack (rac) (stack 1 (stack (rac + 1) wdJ)));
    let weu := step (step wet);
    let wev := minusW (step wet);
    let wew := stack (rac) (stack (rag) wcF);
    let wex := step (start wew);
    let wey := @Project.posLe (rab * (raa ^ 54)⁻¹) wdy (rac + 1) (@RealTerm.scale 2 (rab * (raa ^ 54)⁻¹)) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (@Monomial.Proof.scale (rab * (raa ^ 54)⁻¹) 2 1 (rab * (raa ^ 54)⁻¹) (@Monomial.Proof.join (rab * (raa ^ 54)⁻¹ * 1)
       (rab * (raa ^ 54)⁻¹) (rab * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.merge (rab * (raa ^ 54)⁻¹) 1 (rab * ((raa ^ 54)⁻¹ * 1)) 1 (rab * ((raa ^ 54)⁻¹ * 1)) wbI wes (@Monomial.Proof.right (rab * ((raa ^ 54)⁻¹ * 1)))) wbI)) (@Monomial.Proof.join (rab * (raa ^
       54)⁻¹ * (rac + 1)) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge (rab * (raa ^ 54)⁻¹) (rac + 1) (rab * ((raa ^ 54)⁻¹ * 1)) ((rac + 1) * 1) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) wbI wbL
       (@Monomial.Proof.takeL (rab) ((raa ^ 54)⁻¹ * 1) ((rac + 1) * 1) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.takeR (rac + 1) ((raa ^ 54)⁻¹ * 1) 1 ((raa ^ 54)⁻¹ * 1) wbG))) wbN) wep (endLE (sP 2 (plusW (step wet))) (minusW weu) 0 (sumW (testLE wev
       (plusW wet) (endLE (plusW (step wex)) (minusW (start wew)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wew)) (plusW wex) wcX) (testLE (aM (minusW wex) (minusW (step wex))) (plusW (start wew)) ((@Asym.natLt 0 d
       hd).2))) rfl)) (testRev (aM (minusW wet) wev) (plusW weu) wek)) rfl);
    let wez := @Monomial.Proof.single waf;
    let weA := @Monomial.Proof.right (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1);
    let weB := @Project.posLe waf 1 (rad) waf (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (@Monomial.Proof.join (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) waf (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^
       54)⁻¹))) * 1) (@Monomial.Proof.merge waf 1 (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) 1 (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) wez wes weA) wez) (@Monomial.Proof.join (Rules.L false (Real.exp ((rac + 1)
       * (rab * (raa ^ 54)⁻¹))) * rad) (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) (@Monomial.Proof.merge waf (rad) (Rules.L false (Real.exp ((rac + 1) * (rab *
       (raa ^ 54)⁻¹))) * 1) (rad * 1) (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) wez wbO (@Monomial.Proof.takeR (rad) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) 1 (Rules.L false (Real.exp ((rac + 1) * (rab
       * (raa ^ 54)⁻¹))) * 1) weA)) (@Monomial.Proof.merge (rad) waf (rad * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) wbO wez (@Monomial.Proof.takeL (rad) 1
       (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (@Monomial.Proof.left (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1))))) wer (wbW.2 wda);
    let weC := @RealTerm.scale 8 ((rac + 1) * (rab * (raa ^ 54)⁻¹) * (rad - rag));
    let weD := @Rules.L false waa;
    let weE := @Rules.L false ((rac + 1) * (rab * (raa ^ 54)⁻¹) * (rad - rag));
    let weF := @chainWS wbZ waL waa wdW (@Rules.compareLt false false false 0 0 1 (1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) wbl (endLT wdE (minusW wdC) 0 (sumW (testLT wdD wdG
       wdd) wdI) rfl));
    let weG := @Rules.L false (raa ^ 44 * (rae * raf));
    let weH := @Rules.L false (raa ^ 44);
    let weI := stack wab (stack (@Rules.L false (rah - rag)) (stack (@Rules.L false (waa * (rah - rag))) (stack weE (stack (@Rules.L false (rad - rag)) (stack weD (stack weG (stack (@Rules.L false ((rac + 1) * (raa ^ 54)⁻¹)) (stack (@Rules.L false ((rac + 1) *
       (raa ^ 54)⁻¹ * (rae * raf))) (stack (rah - rag) (stack (rad - rag) (stack wap (stack waG (stack waF (stack waE (stack waI (stack waA (stack (rah) (stack weH (stack (rad) (stack (rag) (stack (@Rules.L false (rac + 1)) (stack wam (stack (@Rules.L false
       ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (stack (rac + 1) (stack 1 (@Pack.Slots.nil kQ2))))))))))))))))))))))))));
    let weJ := step (start weI);
    let weK := step (step weJ);
    let weL := step (step weK);
    let weM := step (step weL);
    let weN := step (step weM);
    let weO := step (step weN);
    let weP := step (step weO);
    let weQ := step (step weP);
    let weR := step (step weQ);
    let weS := step (step weR);
    let weT := step (step weS);
    let weU := plusW (step weT);
    let weV := plusW (step weQ);
    let weW := Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up
       kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 1)))))))))))))))))))))))))) weI);
    let weX := step (step weT);
    let weY := step (step weX);
    let weZ := minusW (step weP);
    let wfa := (@Rules.npowLit false (raa) 44 rfl).2;
    let wfb := minusW (step weS);
    let wfc := @Rules.sub_rule (rah) (rag);
    let wfd := sP 1048576 (plusW weY);
    let wfe := @Monomial.Proof.grew (rag) (rah) ((@Asym.natLt 0 K hk).1);
    let wff := @Rules.mul_rules false (raa ^ 44) (rae * raf);
    let wfg := wff.1 (wfa.1 wdg) wdi;
    let wfh := wff.2.2.2.2.2.2.2.2.2.2.1 wfg;
    let wfi := @Rules.mul_rules false (rac + 1) ((raa ^ 54)⁻¹);
    let wfj := wfi.1 wel wdh;
    let wfk := @Rules.mul_rules false ((rac + 1) * (raa ^ 54)⁻¹) (rae * raf);
    let wfl := @Rules.mul_rules false ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rad - rag);
    let wfm := @Rules.mul_rules false waa (rah - rag);
    let wfn := stack waF (stack wab (stack weG (stack waE (stack (@Rules.L false (raa ^ 43 * (rae * raf))) (stack (@Rules.L false (raa ^ 43)) (stack weH (stack wam (stack 1 (@Pack.Slots.nil kQ3)))))))));
    let wfo := step (start wfn);
    let wfp := step (step wfo);
    let wfq := step (step wfp);
    let wfr := step (step wfq);
    let wfs := stack wab (stack wac (stack wad (stack (raa ^ 44 * rab) (stack wae (stack ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (stack waf (stack wag (stack waa (stack (-(raa ^ 44 * rab)) (stack (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))
       (stack wah (stack (waa * (rah - rag)) (stack (waa * (rag)) (stack ((rah) * waa) (stack (@Rules.L false (Real.exp (-(raa ^ 44 * rab)))) (stack wai (stack (raa ^ 43 * rab) (stack (@Rules.L false ((1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^
       i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) ^ K)) (stack (@Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp (-(raa ^ 44 * rab)))) (stack ((raa ^ 54)⁻¹ * (rae * raf)) (stack (@Rules.L false ((Real.exp ((rac +
       1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp (-(raa ^ 44 * rab))) * ((1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) ^ K))) (stack (raa ^ 44 * (rae * raf)) (stack (-(raa ^ 43 *
       rab)) (stack (@Rules.L false (Real.exp (-(raa ^ 43 * rab)))) (stack (raa ^ 43 * (rae * raf)) (stack wal (stack wak (stack wan (stack waj (stack wao (stack wap (stack waD (stack (raa ^ 54) (stack (rae * Rules.L false rai) (stack waH (stack waF (stack waE
       (stack waI (stack waJ (stack waK (stack B (stack wam (stack waL (stack (rab * (raa ^ 54)⁻¹) (stack 1 (@Pack.Slots.nil kQ4))))))))))))))))))))))))))))))))))))))))))))));
    let wft := step (start wfs);
    let wfu := step (step wft);
    let wfv := step (step wfu);
    let wfw := step (step wfv);
    let wfx := step (step wfw);
    let wfy := step (step wfx);
    let wfz := step (step wfy);
    let wfA := step (step wfz);
    let wfB := step (step wfA);
    let wfC := step (step wfB);
    let wfD := step (step wfC);
    let wfE := plusW (step wfD);
    let wfF := step (step wfD);
    let wfG := step (step wfF);
    let wfH := step (step wfG);
    let wfI := step (step wfH);
    let wfJ := step (step wfI);
    let wfK := step (step wfJ);
    let wfL := step (step wfK);
    let wfM := step (step wfL);
    let wfN := step (step wfM);
    let wfO := step (step wfN);
    let wfP := step (step wfO);
    let wfQ := step (step wfP);
    let wfR := Pack.Env.mk kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up
       kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4
       (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 1)))))))))))))))))))))))))))))))))))))))))))))) wfs;
    let wfS := Pack.zeroM wfR;
    let wfT := @Rules.exp_false (-(raa ^ 43 * rab));
    let wfU := plusW (step wfz);
    let wfV := plusW (step wfA);
    let wfW := @Rules.exp_false (-(raa ^ 44 * rab));
    let wfX := @Monomial.Proof.single waa;
    let wfY := @Monomial.Proof.single (rah);
    let wfZ := @Monomial.Proof.right (waa * 1);
    let wga := @Monomial.Proof.join (waa * (rah)) ((rah) * waa) ((rah) * (waa * 1)) (@Monomial.Proof.merge waa (rah) (waa * 1) (rah * 1) ((rah) * (waa * 1)) wfX wfY (@Monomial.Proof.takeR (rah) (waa * 1) 1 (waa * 1) wfZ)) (@Monomial.Proof.merge (rah) waa (rah
       * 1) (waa * 1) ((rah) * (waa * 1)) wfY wfX (@Monomial.Proof.takeL (rah) 1 (waa * 1) (waa * 1) (@Monomial.Proof.left (waa * 1))));
    let wgb := sP 1048576 (plusW wfQ);
    let wgc := minusW (step wfv);
    let wgd := @Rules.mul_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i) (Real.exp (-(raa ^ 44 * rab)));
    let wge := stack (rah) (stack (rag) (stack (rah - rag) wcE));
    let wgf := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wge;
    let wgg := Pack.zeroM wgf;
    let wgh := step (start wge);
    let wgi := plusW (step wfr);
    let wgj := (@Rules.npowLit false (raa) 43 rfl).2;
    let wgk := @Rules.mul_rules false (raa ^ 43) (rae * raf);
    Classical.byContradiction (fun hB3401 =>
    let wgl := @Asym.realNLe ((Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp (-(raa ^ 44 * rab))) * ((1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) ^ K)) (Real.exp (-(raa
       ^ 43 * rab))) hB3401;
    @splitGuard (raa ^ 44 * (rae * raf)) (@RealTerm.scale 4 (waa * (rah - rag))) (fun hB2409 => endW (sumW (sumW (sumW (sumW (sumW (mulW 107374182399 (testLE (sM 1048576 (minusW (step wbc))) (plusW wbb) ((@Asym.costSpecs waA 1048576 B (@Asym.envelopeLeft waA
       waw wax wbf)).1))) (mulW 111809996877132163885887804841181966148697455260540107675627746495493570559 (testLT wbh (plusW wbk) wbl))) (sumW (mulW kQ5 (testRev wbh (plusW (step wbj)) wbm)) (mulW 58028439342628100292739071 (testLT (sM 100 (minusW (step
       wbi))) (sP 70 (plusW wbk)) wbn.2)))) (sumW (sumW (mulW 107375820799 (testLT (minusW wbb) (plusW (step waY)) wbq)) (mulW kQ6 (testLT (minusW waX) (plusW waU) wbt))) (sumW (mulW kQ7 (testEq (minusW (step waS)) wbu wbv.2.1)) (sumW (mulW kQ8 (testRev
       (minusW (step waO)) (plusW waP) wbw.2)) (mulW kQ7 (testEq (minusW (step wbb)) (plusW (step wbc)) wbx.2)))))) (sumW (sumW (sumW (mulW kQ9 (testRev (minusW waY) (plusW waZ) wby.2.1)) (mulW kQ9 (testRev (nM wbz) (plusW (step wba)) wbA.1))) (sumW (mulW
       1712723364932931385343937061964873369652088012799 (testRev (sM 54 (minusW wba)) wbz wbB.2.1)) (sumW (mulW kQ10 (testEq (minusW (step waQ)) (plusW (step waT)) (@Monomial.Proof.dist (rad) waf ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rad * Rules.L false
       (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (@Monomial.Proof.rfl' (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (@Monomial.Proof.rfl' (rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹))))
       wbw.2))) (mulW kQ9 (testRev (minusW waR) (plusW (start waM)) wbD))))) (sumW (sumW (mulW kQ11 (testRev (minusW waT) (plusW wbj) wbK)) (mulW kQ10 (testEq (minusW (step waT)) (aP (plusW waS) (plusW (step waR))) (@Monomial.Proof.gapR ((rac + 1) * (rab *
       (raa ^ 54)⁻¹)) (rag) (rad) ((rac + 1) * (rab * (raa ^ 54)⁻¹) * rag) (rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (@Monomial.Proof.rfl' ((rac + 1) * (rab * (raa ^ 54)⁻¹) * rag)) (@Monomial.Proof.join ((rac + 1) * (rab * (raa ^ 54)⁻¹) * rad) (rad * ((rac +
       1) * (rab * (raa ^ 54)⁻¹))) (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))) (@Monomial.Proof.merge ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rad) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rad * 1) (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))) wbN wbO
       (@Monomial.Proof.takeR (rad) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) 1 (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.right (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))))) (@Monomial.Proof.merge (rad) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rad * 1)
       (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))) wbO wbN (@Monomial.Proof.takeL (rad) 1 (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.left (rab * ((rac + 1) *
       ((raa ^ 54)⁻¹ * 1))))))))))) (sumW (mulW kQ10 (testEq (minusW waS) (Pack.zeroP wbg) (@Rules.Scale.zeroLinear ((rac + 1) * (rab * (raa ^ 54)⁻¹) * rag) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) false 1 (@Rules.Scale.right ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rag)
       false 0 1 wbP)))) (sumW (mulW 1638399 (testLE (sM 1048576 (minusW wbi)) (plusW wbb) wbS)) (mulW kQ6 (testLE (sM 1048576 (minusW (step waX))) (plusW waX) wbU))))))) (sumW (sumW (sumW (sumW (mulW 1717986918399 (testLT (sM 65536 (minusW waO)) (aP (plusW
       wbi) wbV) (((@Rules.log_rules false (rad)).2).1 wbW.1))) (mulW 26134084547926809468749040992877882743193599 (testLT (sM 65536 (minusW (step waW))) (aP (plusW (step waX)) wbV) wbY))) (sumW (mulW 92487061706378294808572601346103161961212752691199 (testLT
       (sM 65536 (minusW (step waZ))) (aP (plusW wba) wbV) wcg)) (sumW (mulW 1638424 (testLT (sM 65536 (minusW (step waY))) (aP wch wbV) wcj)) (mulW 5802932478521773844437401599 (testLT (sM 65536 (minusW (step waU))) (aP (plusW (step waV)) wbV) wco))))) (sumW
       (sumW (mulW 380300982912402970669049551257599 (testLT (sM 65536 (minusW waU)) (aP (plusW (step waU)) wbV) wcp)) (mulW kQ7 (testEq (minusW wbc) (aP (plusW (step waS)) (plusW waP)) wct))) (sumW (mulW kQ5 (testRev (aM wcu (minusW waV)) (plusW waW) wcB))
       (sumW (mulW kQ9 (testLT (sM 65536 (minusW waW)) (aP (plusW waY) wbV) wcC)) (mulW kQ9 (testRev (aM wcu (minusW waZ)) (plusW waR) wcL)))))) (sumW (sumW (sumW (mulW kQ11 (testLT (sM 65536 (minusW (step waP))) (aP (plusW waT) wbV) wcQ)) (mulW kQ7 (testEq
       (minusW (step waN)) (aP (plusW waO) (plusW waN)) wde))) (sumW (mulW kQ7 (testEq (minusW waN) (aP (plusW wbc) (plusW (step wbb))) wdf)) (sumW (mulW kQ9 (testRev (aM (minusW (step wba)) (minusW (start waM))) (plusW (step waP)) wdj)) (mulW kQ5 (testLT
       (minusW (step wbj)) (aP (plusW waV) wdk) wdn))))) (sumW (sumW (mulW 6061232075989207928574614001818216822290038960368844774 (testLT (sM kQ1 (minusW wbk)) wch wdz)) (mulW kQ7 (testLE (minusW waQ) (aP (plusW (step waN)) wdk) (@Rules.compareLe false false
       false 0 1 (1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))
       (endLT (Pack.zeroP wdB) (minusW wdC) 0 (sumW wdF (sumW (testLE wdD wdG (@RealTerm.weaken wbZ (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) wdd)) wdI)) rfl) (endLE (plusW (step wdL))
       (sM 2 (minusW wdL)) 0 (sumW (testEq (minusW (step wdL)) (aP (plusW wdM) (plusW wdL)) wdH) (testLE (minusW wdM) (plusW wdL) (endLE (plusW wdO) (minusW (start wdN)) 0 (sumW (testLT (sM 2 (minusW wdO)) (plusW (start wdN)) (@RealTerm.notLe (rad * (Real.exp
       ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) wdy (@revLe (@RealTerm.le (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) wdy) wad
       (@RealTerm.add waL (@RealTerm.scale 1 wam)) (@Rules.compareLe false false false 0 1 (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) 1 wdd) (endLT (aP (plusW (step wdQ)) (sP 1 (plusW
       wdQ))) (minusW (start wdP)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step wdQ)) (Pack.zeroP wdR) wds)) (testLT (sM 10 (minusW wdQ)) (sP 7 (plusW wdS)) wdv)) (sumW (mulW 9 (testLT (minusW wdS) (plusW (start wdP)) (endLT (plusW wdV) (minusW wdU) 0 (sumW
       (testLE (Pack.zeroM (Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 1)))) wdT)) (plusW (step wdU)) (@chainWW wbZ waL wae wdW wdX)) (sumW (testLT (minusW wdV) (plusW (start wdT)) (endLT (plusW wea) (minusW (start wdY)) 0 (sumW (testLT
       (Pack.zeroM (Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 1)))) wdY)) (plusW (step wdZ)) (endLT (Pack.zeroP wec) (minusW (start web)) 0 (sumW (testLE wed (plusW (step wee)) (@chainWW wbZ (rad * Rules.L false (Real.exp ((rac + 1) * (rab
       * (raa ^ 54)⁻¹)))) wai ((((((@Rules.mul_rules false (rad) waf).2).2).2).2).1 wbW.1 (@chainWW wbZ ((rac + 1) * (rab * (raa ^ 54)⁻¹)) waf (wef.2.2.2.2.1 wem (wen.2.2.2.2.1 wcP wcO)) weo)) (@RealTerm.eqGe wai (rad * Rules.L false (Real.exp ((rac + 1) *
       (rab * (raa ^ 54)⁻¹)))) wbv.2.1))) (sumW (testLT wed (plusW wee) wer) (testRev (aM (minusW (step wee)) (minusW wee)) (plusW (start web)) wct))) rfl)) (sumW (testLE (minusW wea) (plusW wdZ) (@chainWW 1 B waJ hb (@RealTerm.eqGe waJ B wbx.2))) (testRev (aM
       (minusW (step wdZ)) (minusW wdZ)) (plusW (start wdY)) wdf))) rfl)) (testRev (aM (minusW (step wdU)) (minusW (start wdT))) (plusW wdU) wde))) rfl))) (mulW 2 (testLT (Pack.zeroM wdR) (plusW wdS) wbl)))) rfl)))) (testLT (Pack.zeroM (Pack.Env.mk 12 (Pack.up
       12 (Pack.up 12 1)) wdN)) (plusW wdO) wbl)) rfl))) rfl))))) (sumW (mulW kQ8 (testLE (sM 2 (minusW wbj)) (plusW (step waO)) wey)) (sumW (mulW 788129934789836799 (testLE (minusW waP) wbu weB)) (mulW kQ7 (testLT (sM 8 (minusW (step waR))) (plusW waQ)
       (@RealTerm.notLe waa weC (@revLe (@RealTerm.le waa weC) weD (@RealTerm.add weE (@RealTerm.scale 3 wam)) (@Rules.compareLe false false false 0 3 waa ((rac + 1) * (rab * (raa ^ 54)⁻¹) * (rad - rag)) weF) (endLT (aP (plusW weK) (sP 3 weU)) (minusW weL)
       kQ12 (sumW (sumW (sumW (sumW (mulW 327679 (testLE (sM 1048576 (minusW weR)) weV ((@Asym.costSpecs waA 1048576 (rah) (@Asym.envelopeLeft waA wav way wbe)).1))) (sumW (mulW 2667813756660157551238619484820926916198399 (testLT weW (plusW weY) wbl)) (mulW
       1125899906842623 (testLT (sM 100 (minusW (step weT))) (sP 70 (plusW weY)) wbn.2)))) (sumW (mulW 983039 (testLT (minusW (step weQ)) (plusW (step weO)) wbq)) (sumW (mulW 687194767359 (testRev weW (plusW (step weS)) wcW)) (mulW kQ12 (testRev (sM 44 weZ)
       (plusW (step weR)) wfa.2.1))))) (sumW (sumW (mulW kQ12 (testEq (minusW weQ) (minusW weO) wbA.1)) (sumW (mulW kQ12 (testRev (sM 54 weZ) (plusW weO) wbB.2.1)) (mulW kQ12 (testEq (minusW weX) (plusW (step weM)) (@Rules.compareEq false ((rac + 1) * (rab *
       (raa ^ 54)⁻¹)) ((rac + 1) * (raa ^ 54)⁻¹ * (rae * raf)) (@Monomial.Proof.dist ((rac + 1) * (raa ^ 54)⁻¹) (rab) (rae * raf) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ((rac + 1) * (raa ^ 54)⁻¹ * (rae * raf)) (@Monomial.Proof.join ((rac + 1) * (raa ^ 54)⁻¹ * rab)
       ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge ((rac + 1) * (raa ^ 54)⁻¹) (rab) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) (rab * 1) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge (rac + 1)
       ((raa ^ 54)⁻¹) ((rac + 1) * 1) ((raa ^ 54)⁻¹ * 1) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) wbL wbE wbM) wbF (@Monomial.Proof.takeR (rab) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) 1 ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.right ((rac + 1) * ((raa ^ 54)⁻¹ *
       1))))) wbN) (@Monomial.Proof.rfl' ((rac + 1) * (raa ^ 54)⁻¹ * (rae * raf))) wbJ)))))) (sumW (mulW kQ13 (testEq (minusW (step weN)) (aP (plusW weS) wfb) wcZ)) (sumW (mulW kQ13 (testEq (minusW weN) (aP (plusW weR) wfb) wfc)) (mulW 327679 (testLE (sM
       1048576 (minusW weS)) weV wbS)))))) (sumW (sumW (sumW (mulW 327679 (testLE (sM 1048576 (minusW (step weX))) weV ((@Asym.costSpecs waA 1048576 (rac + 1) (@Asym.envelopeRight waA waw wax wbf)).1))) (sumW (mulW kQ13 (testLT (sM 65536 (minusW weT)) (aP
       (plusW (step weX)) wfd) (((@Rules.log_rules false (rac + 1)).2).1 wem))) (mulW kQ13 (testLT (sM 65536 (minusW (step weK))) (aP (plusW (step weN)) wfd) (((@Rules.log_rules false (rad - rag)).2).1 (@RealTerm.weaken wbZ (rad - rag) wcY)))))) (sumW (mulW
       kQ13 (testLT (sM 65536 (minusW weJ)) (aP (plusW weN) wfd) (((@Rules.log_rules false (rah - rag)).2).1 (@RealTerm.weaken wbZ (rah - rag) wfe)))) (sumW (mulW 2206763817411543039 (testLT (sM 65536 (minusW weP)) (aP (plusW (step weP)) wfd) wcg)) (mulW 14
       (testLT (sM 65536 (minusW (step weO))) (aP (plusW weP) wfd) wcj))))) (sumW (sumW (mulW kQ12 (testRev (aM (minusW (step weR)) (minusW (start weI))) (plusW (step weL)) wfh)) (sumW (mulW kQ12 (testEq (minusW weM) (aP (plusW weT) (plusW weQ))
       (wfi.2.2.2.2.2.2.2.2.2.2.1 wfj))) (mulW kQ12 (testEq (minusW (step weM)) (aP (plusW weM) (plusW (start weI))) (wfk.2.2.2.2.2.2.2.2.2.2.1 (wfk.1 wfj wdi)))))) (sumW (sumW (mulW kQ12 (testEq (minusW weK) (aP (plusW weX) (plusW (step weK)))
       (wfl.2.2.2.2.2.2.2.2.2.2.1 (wfl.1 weq wcY)))) (mulW 144622473537882884669424 (testLT (sM kQ1 (minusW weY)) (plusW weP) wdz))) (sumW (mulW kQ12 (testEq (minusW (step weJ)) (aP (plusW weL) (plusW weJ)) (wfm.2.2.2.2.2.2.2.2.2.2.1 (wfm.1 weF wfe)))) (mulW
       kQ12 (testLE (minusW (step weL)) (aP (plusW (step weJ)) (sP 2 weU)) (@Rules.compareLe false false false 0 2 (raa ^ 44 * (rae * raf)) (waa * (rah - rag)) wfg hB2409)))))))) rfl))))))))))) rfl) (fun hB3399 => endW (sumW (sumW (sumW (mulW 49 (testLE
       (minusW (step wfo)) (aP (plusW (step wfp)) (sP 2 (plusW wfr))) (@Rules.compareLe false false false 0 2 (raa ^ 44 * (rae * raf)) (raa ^ 43 * (rae * raf)) wfg (endLE wfE (sM 4 (minusW wfG)) 24 (sumW (sumW (sumW (sumW (sumW (mulW 199 (testLE (minusW wfQ)
       (plusW wfO) hb)) (mulW 49653613166503591307815581519760946238005707824823145595079 (testLT wfS (plusW wfQ) wbl))) (sumW (mulW 2576980377799 (testRev wfS (plusW wfP) wbm)) (sumW (mulW 25769803775 (testLT (sM 100 (minusW (step wfO))) (sP 70 (plusW wfQ))
       wbn.2)) (mulW kQ14 (testLT (minusW (step wfJ)) (plusW (step wfG)) wbt))))) (sumW (sumW (mulW 99 (testRev (minusW wfF) (plusW (step wfF)) wfT.2)) (sumW (mulW 99 (testRev (nM (plusW wfB)) (plusW wfF) (@Rules.neg_rule (raa ^ 43 * rab)))) (mulW 99 (testEq
       (minusW (step wfB)) wfU ((((@Rules.pow_rules false (1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) K).2).2).1))))) (sumW (mulW 99 (testRev (minusW (step wfx)) wfV wbv.2.1)) (sumW
       (mulW 99 (testEq (minusW wfA) (plusW wfx) wfW.2)) (mulW 299 (testRev (minusW wfv) (plusW (step wfv)) wbw.2)))))) (sumW (sumW (sumW (mulW 99 (testEq (minusW wfx) (minusW wfu) (@Rules.neg_rule (raa ^ 44 * rab)))) (sumW (mulW 199 (testRev (minusW wfO)
       (plusW wfN) wbx.2)) (mulW 39321599 (testRev (minusW (step wfK)) (plusW wfL) wby.2.1)))) (sumW (mulW 39321599 (testRev (nM (plusW wfJ)) (plusW (step wfM)) wbA.1)) (sumW (mulW 760601965824805941338099063193599 (testRev (sM 54 (minusW wfM)) (plusW wfJ)
       wbB.2.1)) (mulW 99 (testEq (minusW wfB) (plusW wfG) (@Monomial.Proof.dist (raa ^ 43) (rab) (rae * raf) (raa ^ 43 * rab) (raa ^ 43 * (rae * raf)) (@Monomial.Proof.rfl' (raa ^ 43 * rab)) (@Monomial.Proof.rfl' (raa ^ 43 * (rae * raf))) wbJ)))))) (sumW
       (sumW (mulW 39321599 (testRev (minusW wfy) (plusW (start wfs)) wbD)) (sumW (mulW 99 (testRev (minusW (step wfD)) (plusW wfu) (@Monomial.Proof.dist (raa ^ 44) (rab) (rae * raf) (raa ^ 44 * rab) (raa ^ 44 * (rae * raf)) (@Monomial.Proof.rfl' (raa ^ 44 *
       rab)) (@Monomial.Proof.rfl' (raa ^ 44 * (rae * raf))) wbJ))) (mulW 599 (testRev (minusW (step wfC)) (plusW (step wfP)) wbK)))) (sumW (mulW 299 (testEq (minusW (step wfz)) (aP (plusW wfz) (plusW (step wfy))) (@Monomial.Proof.gapR waa (rag) (rah) (waa *
       (rag)) ((rah) * waa) (@Monomial.Proof.rfl' (waa * (rag))) wga))) (sumW (mulW 299 (testEq (minusW wfz) (Pack.zeroP wfR) (@Rules.Scale.zeroLinear (waa * (rag)) waa false 1 (@Rules.Scale.right waa (rag) false 0 1 wbP)))) (mulW kQ14 (testLE (sM 1048576
       (minusW wfK)) (plusW (step wfJ)) wbU))))))) (sumW (sumW (sumW (sumW (mulW 99 (testLT (minusW (step wfF)) (plusW wfD) (@liftLt false (Real.exp (-(raa ^ 43 * rab))) ((Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp (-(raa ^ 44 * rab))) * ((1 +
       (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) ^ K)) wgl wfT.1))) (mulW 11605864957043547688874803199 (testLT (sM 65536 (minusW wfJ)) (aP (plusW wfK) wgb) wbY))) (sumW (mulW 99
       (testEq (minusW wfD) (aP (plusW wfC) (plusW (step wfB))) ((((((((((((@Rules.mul_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp (-(raa ^ 44 * rab))) ((1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac +
       1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) ^ K)).2).2).2).2).2).2).2).2).2).2).1 (@chainWS wbZ (Real.exp (-(raa ^ 43 * rab))) ((Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp (-(raa ^ 44 * rab))) * ((1 + (rad * (Real.exp ((rac + 1) * (rab *
       (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) ^ K)) (@RealTerm.weaken wbZ (Real.exp (-(raa ^ 43 * rab))) wfT.1) wgl)))) (sumW (mulW 41072506154539520832257349412454399 (testLT (sM 65536 (minusW (step wfL))) (aP (plusW
       wfM) wgb) wcg)) (mulW 2577019699199 (testLT (sM 65536 (minusW wfH)) (aP (plusW wfI) wgb) wco))))) (sumW (sumW (mulW 168887563006771199 (testLT (sM 65536 (minusW (step wfG))) (aP (plusW wfH) wgb) wcp)) (sumW (mulW 199 (testRev (aM (minusW (step wfA))
       wgc) (plusW (step wfN)) wct)) (mulW kQ15 (testRev (aM (minusW wfI) (minusW (step wfH))) (plusW (step wfI)) wcB)))) (sumW (mulW 39321599 (testLT (sM 65536 (minusW (step wfI))) (aP (plusW (step wfK)) wgb) wcC)) (sumW (mulW 39321599 (testRev (aM (minusW
       wfI) (minusW wfL)) (plusW wfy) wcL)) (mulW 599 (testLT (sM 65536 (minusW wfw)) (aP (plusW (step wfC)) wgb) wcQ)))))) (sumW (sumW (sumW (mulW 199 (testLE (minusW wfP) (plusW (step wfu)) wdX)) (sumW (mulW 99 (testEq (minusW wfC) (aP wfV (plusW wfA))
       (wgd.2.2.2.2.2.2.2.2.2.2.1 (wgd.1 wcr wfW.1)))) (mulW 199 (testRev (aM (minusW (step wfu)) (minusW wft)) (plusW (step wft)) wde)))) (sumW (mulW 199 (testRev (aM (minusW (step wfN)) (minusW wfN)) (plusW wft) wdf)) (sumW (mulW 39321599 (testRev (aM
       (minusW (step wfM)) (minusW (start wfs))) (plusW wfw) wdj)) (mulW kQ15 (testLT (minusW wfP) (aP (plusW (step wfH)) (sP 1 (plusW (step wfO)))) wdn))))) (sumW (sumW (mulW 2691727763343902037262817651094611558399 (testLT (sM kQ1 (minusW wfQ)) (plusW (step
       wfL)) wdz)) (sumW (mulW 199 (testLE (minusW (step wfw)) wfU (@Project.posLe waa 1 (rah) waa ((rah) * waa) (@Monomial.Proof.join (waa * 1) waa (waa * 1) (@Monomial.Proof.merge waa 1 (waa * 1) 1 (waa * 1) wfX wes wfZ) wfX) wga weF ((@Rules.nat_rules K).2
       (endLT (Pack.zeroP wgf) (minusW (start wge)) 0 (sumW (testLE wgg (plusW wgh) wcX) (sumW (testLT wgg (plusW (step wgh)) wfe) (testEq (minusW (step wgh)) (aP (plusW (start wge)) (minusW wgh)) wfc))) rfl))))) (mulW 299 (testLE (sM 2 (minusW (step wfP)))
       (plusW wfv) wey)))) (sumW (mulW 99 (testLE wgc (plusW (step wfx)) weB)) (sumW (mulW 199 (testLT (minusW (step wft)) (plusW (step wfw)) (@Rules.compareLt false false false 0 0 (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1)
       * (rab * (raa ^ 54)⁻¹)) * Real.exp B)) (1 + (rad * (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * Real.exp B))) wdd (endLT wdG (minusW wdC) 0 (sumW wdF wdI) rfl)))) (mulW 74 (testLT (sM 4 (minusW (step
       wfy))) wfE hB3399)))))))) rfl)))) (mulW 60446290980731458682879929 (testLT (Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 1))))))))) wfn)) wgi wbl)))
       (sumW (testLT (sM 100 (minusW wfr)) (sP 70 wgi) wbn.2) (mulW 49 (testEq (minusW wfq) (sP 43 (plusW wfp)) wgj.2.1)))) (sumW (sumW (mulW 49 (testRev (sM 44 (minusW wfp)) (plusW (step wfq)) wfa.2.1)) (mulW 49 (testLT (sM 65536 (minusW (start wfn))) (aP
       (plusW wfp) (sP 1048576 wgi)) wcg))) (sumW (mulW 49 (testEq (minusW (step wfp)) (aP (plusW wfq) (plusW wfo)) (wgk.2.2.2.2.2.2.2.2.2.2.1 (wgk.1 (wgj.1 wdg) wdi)))) (sumW (mulW 49 (testRev (aM (minusW (step wfq)) (minusW wfo)) (plusW (step wfo)) wfh))
       (mulW 3276799 (testLT (sM kQ1 (minusW (step wfr))) (plusW (start wfn)) wdz)))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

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
-- Arithmetic certificate for normUpper. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 37414441915671114708034680810623805595347451268300900
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 48357032784585166990869320
private abbrev kQ3 : ℕ := 573355494191607730342511608467286268922366779224288545986497331500
private abbrev kQ4 : ℕ := 483570327845851669908691200
private abbrev kQ5 : ℕ := 1225996432692711086753140035645447601285111450516966604800
private abbrev kQ6 : ℕ := 573355494191607730342511608467286268922366779224288545986077901100
private abbrev kQ7 : ℕ := 112589990684262399
private abbrev kQ8 : ℕ := 47888832921599
private abbrev kQ9 : ℕ := 1725378929753998758140654387199
private abbrev kQ10 : ℕ := 401721086761448243199
private abbrev kQ11 : ℕ := 23944442675199
private abbrev kQ12 : ℕ := 1809190936645729001816094814712627124
private abbrev kQ13 : ℕ := 118567137224014495862617868690245283020799
private abbrev kQ14 : ℕ := 26327193141998272066355199
private abbrev kQ15 : ℕ := 6129777324851199
private abbrev kQ16 : ℕ := 7770415905113014000852524642483914868051148799
private abbrev kQ17 : ℕ := 3689348814741910323199
private abbrev kQ18 : ℕ := 858993459199

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_normUpper
    (j : ℕ)
    (D : ℕ)
    (hj : 0 < j)
    (hd : 0 < D)
    (R : ℝ)
    (hr : 1 ≤ R)
    (z : ℕ)
    (m : ℕ)
    (T : ℝ)
    (hT : 1 ≤ T)
    (hT' : T ≤ Real.exp ((rc (m * 2 ^ m)) / (rc z)))
    (evt421 : Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (Real.exp R * R))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast D : ℝ) * (2 * R))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ))))))) 3 (rc z))
    (evt470 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (Real.exp R * R))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast D : ℝ) * (2 * R))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ)))))))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ)))) 3 (rc m)) :
    (rc j) * (T * (Real.exp R * R * (Real.exp R * ((rc D) * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) < Real.exp ((rc (m * 2 ^ m)) / 4) / 2 := by
  exact (
    let raa := (rc D);
    let rab := (rc (m * 2 ^ m));
    let rac := (rc z);
    let rad := (rc j);
    let rae := (rc m);
    let raf := (rc (2 ^ m));
    let rag := (rc 0);
    let rah := (rc 2);
    let rai := (rc (j + 1));
    let raj := (rc 1);
    let rak := (rc ((j + 1) * (2 ^ m + 1)));
    let ral := (rc (2 ^ m + 1));
    let waa := @RealTerm.scale 32 (rak * Rules.L false (raa * (2 * R)));
    let wab := @Rules.L false (rak);
    let wac := @Rules.L false (rak * Rules.L false (raa * (2 * R)));
    let wad := @Rules.L false (rah ^ m);
    let wae := @Rules.L false (rad - rag);
    let waf := @Rules.L false (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) * (rad - rag));
    let wag := @Rules.L false (raf);
    let wah := @Rules.L false (rae * raf);
    let wai := @Rules.L false (rae * rah ^ m);
    let waj := @Rules.L false (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))));
    let wak := @Rules.L false (rad);
    let wal := @Rules.L false (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))));
    let wam := @Rules.L false (rae);
    let wan := @Rules.L false wam;
    let wao := @Rules.L false wan;
    let wap := @Asym.costOf 1048576 1;
    let waq := @Asym.costOf 1048576 2;
    let war := @Rules.L false (Real.exp R * R);
    let was := @Asym.costOf 1048576 war;
    let wat := @Asym.envelope waq was;
    let wau := @Asym.envelope wap wat;
    let wav := @Asym.costOf 1048576 (raa * (2 * R));
    let waw := @Rules.L false (raa * (2 * R));
    let wax := @Rules.L false waw;
    let way := @Asym.costOf 1048576 wax;
    let waz := @Rules.L false (rai);
    let waA := @Asym.costOf 1048576 waz;
    let waB := @Asym.envelope way waA;
    let waC := @Asym.envelope wav waB;
    let waD := @Asym.envelope wau waC;
    let waE := @Asym.costOf 1048576 waD;
    let waF := @Asym.costOf 1048576 (rac);
    let waG := @Asym.envelope waE waF;
    let waH := @Rules.L false (rac);
    let waI := @Rules.L false waH;
    let waJ := @Rules.L false (ral);
    let waK := @Rules.L false (rai * ral);
    let waL := @Rules.L false 2;
    let waM := @Rules.L false 1;
    let waN := stack wab (stack wac (stack wad (stack wae (stack waf (stack wag (stack wah (stack wai (stack waj (stack wak (stack wal (stack wao (stack wan (stack wam (stack waG (stack waI (stack waH (stack (rac) (stack waD (stack waJ (stack waz (stack waK
       (stack waL (stack waM (stack wax (stack 1 (@Pack.Slots.nil kQ0))))))))))))))))))))))))));
    let waO := step (start waN);
    let waP := step (step waO);
    let waQ := step (step waP);
    let waR := step (step waQ);
    let waS := step (step waR);
    let waT := step (step waS);
    let waU := step (step waT);
    let waV := step (step waU);
    let waW := step (step waV);
    let waX := @Asym.wideHead false waD 3 (rac) (id evt421);
    let waY := Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up
       kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))))))))))))))))) waN;
    let waZ := step (step waW);
    let wba := step (step waZ);
    let wbb := step (step wba);
    let wbc := step (step wbb);
    let wbd := @Rules.one_rule;
    let wbe := @Rules.log_one_rule false;
    let wbf := @Rules.log_two_false;
    let wbg := @Asym.wideTail false waG 2 (rae) (id evt470);
    let wbh := @Asym.wideTail false waG 1 wam wbg;
    let wbi := @Asym.wideHead false waG 0 wao (@Asym.wideTail false waG 0 wan wbh);
    let wbj := @Rules.nat_pow 2 m;
    let wbk := @Rules.compareEq false (raf) (rah ^ m) wbj;
    let wbl := @Rules.nat_mul (j + 1) (2 ^ m + 1);
    let wbm := @Rules.compareEq false (rak) (rai * ral) wbl;
    let wbn := @Rules.compareEq false (rae * raf) (rae * rah ^ m) (@Monomial.Proof.dist (rae) (raf) (rah ^ m) (rae * raf) (rae * rah ^ m) (@Monomial.Proof.rfl' (rae * raf)) (@Monomial.Proof.rfl' (rae * rah ^ m)) wbj);
    let wbo := @RealTerm.reflex waD;
    let wbp := @Asym.envelopeRight waD wau waC wbo;
    let wbq := @Asym.envelopeRight waD wav waB wbp;
    let wbr := (@Asym.costSpecs waD 1048576 wax (@Asym.envelopeLeft waD way waA wbq)).1;
    let wbs := @RealTerm.reflex waG;
    let wbt := (@Asym.costSpecs waG 1048576 (rac) (@Asym.envelopeRight waG waE waF wbs)).1;
    let wbu := sP 1048576 (plusW wbc);
    let wbv := (@Rules.nat_rules z).1;
    let wbw := ((@Rules.log_rules false (rac)).2).1 wbv;
    let wbx := @RealTerm.zero;
    let wby := @Pack.Slots.nil 4194308;
    let wbz := stack waD (stack 1 wby);
    let wbA := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbz;
    let wbB := step (start wbz);
    let wbC := @Asym.envelopeLeft waD wau waC wbo;
    let wbD := endLT (Pack.zeroP wbA) (minusW (start wbz)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbA) (plusW wbB) wbd)) (testLE (sM 1048576 (minusW wbB)) (plusW (start wbz)) ((@Asym.costSpecs waD 1048576 1 (@Asym.envelopeLeft waD wap wat wbC)).1))) rfl;
    let wbE := @RealTerm.weaken wbx waD wbD;
    let wbF := @Asym.wideTail false waD 2 (rac) (id evt421);
    let wbG := ((@Rules.log_rules false waH).2).1 (@RealTerm.weaken wbx waH (@chainWS wbx waD waH wbE (@Asym.wideHead false waD 2 waH wbF)));
    let wbH := stack waD (stack waG wby);
    let wbI := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbH;
    let wbJ := step (start wbH);
    let wbK := @RealTerm.weaken wbx waG (endLT (Pack.zeroP wbI) (minusW wbJ) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbI) (plusW (start wbH)) wbD)) (testLE (sM 1048576 (minusW (start wbH))) (plusW wbJ) ((@Asym.costSpecs waG 1048576 waD (@Asym.envelopeLeft
       waG waE waF wbs)).1))) rfl);
    let wbL := ((@Rules.log_rules false wam).2).1 (@RealTerm.weaken wbx wam (@chainWS wbx waG wam wbK (@Asym.wideHead false waG 2 wam wbg)));
    let wbM := ((@Rules.log_rules false wan).2).1 (@RealTerm.weaken wbx wan (@chainWS wbx waG wan wbK (@Asym.wideHead false waG 1 wan wbh)));
    let wbN := @Rules.mul_rules false (rae) (rah ^ m);
    let wbO := @chainWS wbx waG (rae) wbK (@Asym.wideHead false waG 3 (rae) (id evt470));
    let wbP := (@Rules.pow_rules false (rah) m).2;
    let wbQ := @Pack.Slots.nil 12;
    let wbR := stack 2 (stack 1 wbQ);
    let wbS := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbR;
    let wbT := step (start wbR);
    let wbU := @Rules.Scale.nat 2;
    let wbV := @Rules.Scale.linear 2 1 false 2 0 wbU;
    let wbW := wbP.1 (endLT (Pack.zeroP wbS) (minusW (start wbR)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wbS) (plusW wbT) wbd)) (testRev (sM 2 (minusW wbT)) (plusW (start wbR)) wbV)) rfl);
    let wbX := wbN.2.2.2.2.2.2.2.2.2.2.1 (wbN.1 wbO wbW);
    let wbY := (((((@Rules.mul_rules false (rad) (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))).2).2).2).2).2;
    let wbZ := stack (Real.exp (rab / 4) * 2⁻¹) (stack (Real.exp (rab / 4)) wbQ);
    let wca := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbZ;
    let wcb := step (start wbZ);
    let wcc := @Rules.exp_false (rab / 4);
    let wcd := @Rules.Scale.right (Real.exp (rab / 4)) (2⁻¹) false 1 2 (@Rules.Scale.inv 2 false 2 1 wbU);
    let wce := endLT (Pack.zeroP wca) (minusW (start wbZ)) 1 (sumW (testLT (Pack.zeroM wca) (plusW wcb) wcc.1) (testRev (minusW wcb) (sP 2 (plusW (start wbZ))) (@Rules.Scale.linear (Real.exp (rab / 4) * 2⁻¹) (Real.exp (rab / 4)) false 1 1 wcd))) rfl;
    let wcf := @Rules.mul_rules false (rai) (ral);
    let wcg := stack (raj) (stack (rad) (stack (rai) wbQ));
    let wch := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcg;
    let wci := step (start wcg);
    let wcj := Pack.zeroM wch;
    let wck := stack (rad - rag) (stack (rad) (stack (rag) wbQ));
    let wcl := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wck;
    let wcm := step (start wck);
    let wcn := Pack.zeroM wcl;
    let wco := @Rules.Scale.nat 0;
    let wcp := @RealTerm.eqGe (rag) wbx (@Rules.Scale.zeroLinear (rag) 1 false 1 wco);
    let wcq := @Asym.natLt 0 j hj;
    let wcr := @Monomial.Proof.grew (rag) (rad) wcq.1;
    let wcs := @Rules.sub_rule (rad) (rag);
    let wct := endLT (Pack.zeroP wcl) (minusW wcm) 0 (sumW (testLE wcn (plusW (step wcm)) wcp) (sumW (testLT wcn (plusW (start wck)) wcr) (testEq (minusW (start wck)) (aP (plusW wcm) (minusW (step wcm))) wcs))) rfl;
    let wcu := @Rules.Scale.linear (raj) 1 false 1 0 (@Rules.Scale.nat 1);
    let wcv := @RealTerm.eqGe (raj) 1 wcu;
    let wcw := @chainSW wbx 1 (raj) wbd wcv;
    let wcx := @Rules.nat_add j 1;
    let wcy := endLT (Pack.zeroP wch) (minusW (step wci)) 0 (sumW (testLT wcj (plusW wci) wct) (sumW (testLE wcj (plusW (start wcg)) (@RealTerm.weaken wbx (raj) wcw)) (testRev (aM (minusW wci) (minusW (start wcg))) (plusW (step wci)) wcx))) rfl;
    let wcz := stack (raf) (stack (raj) (stack (ral) wbQ));
    let wcA := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcz;
    let wcB := step (start wcz);
    let wcC := Pack.zeroM wcA;
    let wcD := @Rules.nat_rules (2 ^ m);
    let wcE := @Rules.nat_add (2 ^ m) 1;
    let wcF := endLT (Pack.zeroP wcA) (minusW (step wcB)) 0 (sumW (testLE wcC (plusW (start wcz)) wcD.1) (sumW (testLT wcC (plusW wcB) wcw) (testRev (aM (minusW (start wcz)) (minusW wcB)) (plusW (step wcB)) wcE))) rfl;
    let wcG := wcf.1 wcy wcF;
    let wcH := wcf.2.2.2.2.2.2.2.2.2.2.1 wcG;
    let wcI := stack (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) (stack (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) * (rad - rag)) (stack (T * (Real.exp R * R * (Real.exp R *
       (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) * rag) wbQ));
    let wcJ := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcI;
    let wcK := Pack.zeroP wcJ;
    let wcL := step (start wcI);
    let wcM := testLE (minusW (step wcL)) wcK (@RealTerm.eqLe (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) * rag) wbx (@Rules.Scale.zeroLinear (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))
       * rag) (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) false 1 (@Rules.Scale.right (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) (rag) false 0 1 wco)));
    let wcN := plusW (start wcI);
    let wcO := @Monomial.Proof.single (Real.exp R);
    let wcP := @Monomial.Proof.single R;
    let wcQ := @Monomial.Proof.merge T (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) (T * 1) (R * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)))) (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 *
       R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))) (@Monomial.Proof.single T) (@Monomial.Proof.merge (Real.exp R * R) (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))) (R * (Real.exp R * 1)) (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)) (R *
       (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)))) (@Monomial.Proof.merge (Real.exp R) R (Real.exp R * 1) (R * 1) (R * (Real.exp R * 1)) wcO wcP (@Monomial.Proof.takeR R (Real.exp R * 1) 1 (Real.exp R * 1)
       (@Monomial.Proof.right (Real.exp R * 1)))) (@Monomial.Proof.merge (Real.exp R) ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))) (Real.exp R * 1) ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1) (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))
       wcO (@Monomial.Proof.single ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) (@Monomial.Proof.takeL (Real.exp R) 1 ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1) ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1) (@Monomial.Proof.left ((raa * (2 * R)) ^ ((j +
       1) * (2 ^ m + 1)) * 1)))) (@Monomial.Proof.takeL R (Real.exp R * 1) (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)) (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))) (@Monomial.Proof.takeL (Real.exp R) 1
       (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)) (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)) (@Monomial.Proof.left (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)))))) (@Monomial.Proof.takeR R (T * 1)
       (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))) (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)))) (@Monomial.Proof.takeL T 1 (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m
       + 1)) * 1))) (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))) (@Monomial.Proof.left (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))));
    let wcR := @Monomial.Proof.single (rad);
    let wcS := testEq (minusW (start wcI)) (aP (plusW (step wcL)) (plusW wcL)) (@Monomial.Proof.gapR (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) (rag) (rad) (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) *
       (2 ^ m + 1)))) * rag) (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) (@Monomial.Proof.rfl' (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) * rag)) (@Monomial.Proof.join (T *
       (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) * rad) (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) (rad * (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^
       m + 1)) * 1)))))) (@Monomial.Proof.merge (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) (rad) (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))) (rad * 1) (rad * (R * (T *
       (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)))))) wcQ wcR (@Monomial.Proof.takeR (rad) (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))) 1 (R * (T * (Real.exp R * (Real.exp R * ((raa
       * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))) (@Monomial.Proof.right (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)))))))) (@Monomial.Proof.merge (rad) (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j +
       1) * (2 ^ m + 1))))) (rad * 1) (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))) (rad * (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1)))))) wcR wcQ (@Monomial.Proof.takeL
       (rad) 1 (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))) (R * (T * (Real.exp R * (Real.exp R * ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))) (@Monomial.Proof.left (R * (T * (Real.exp R * (Real.exp R * ((raa
       * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)) * 1))))))))));
    let wcT := @Rules.mul_rules false (rak) waw;
    let wcU := @Rules.L false (2 * R);
    let wcV := @Rules.L false (raa);
    let wcW := stack wcU (stack wcV (stack waw wbQ));
    let wcX := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcW;
    let wcY := step (start wcW);
    let wcZ := Pack.zeroM wcX;
    let wda := @RealTerm.eqGe waM wbx wbe;
    let wdb := stack (raa) (stack (rag) (stack (raa - rag) wbQ));
    let wdc := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdb;
    let wdd := Pack.zeroM wdc;
    let wde := step (start wdb);
    let wdf := endLT (Pack.zeroP wdc) (minusW (start wdb)) 0 (sumW (testLE wdd (plusW wde) wcp) (sumW (testLT wdd (plusW (step wde)) (@Monomial.Proof.grew (rag) (raa) ((@Asym.natLt 0 D hd).1))) (testEq (minusW (step wde)) (aP (plusW (start wdb)) (minusW wde))
       (@Rules.sub_rule (raa) (rag))))) rfl;
    let wdg := (@Rules.nat_rules D).2 wdf;
    let wdh := @chainWW wbx waM wcV wda (@liftLe false 1 (raa) wdg wbd);
    let wdi := @Rules.Scale.K false 2 1;
    let wdj := @Rules.L false R;
    let wdk := stack wcU (stack wdi (stack wdj wbQ));
    let wdl := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdk;
    let wdm := Pack.zeroM wdl;
    let wdn := step (start wdk);
    let wdo := @chainWW wbx waM wdj wda (@liftLe false 1 R hr wbd);
    let wdp := stack waL (stack 1 (@Pack.Slots.nil 676));
    let wdq := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wdp;
    let wdr := step (start wdp);
    let wds := endLT (Pack.zeroP wdq) (minusW (start wdp)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wdq) (plusW wdr) (@RealTerm.weaken wbx 1 wbd))) (testLT (sM 69 (minusW wdr)) (sP 100 (plusW (start wdp))) wbf.1)) rfl;
    let wdt := @Rules.Scale.K2 false;
    let wdu := @Rules.Scale.left 2 R false 2 1 wbU;
    let wdv := @chainSW wbx 1 R wbd hr;
    let wdw := (@Rules.Scale.lift false (2 * R) R false 2 1 wdu rfl).1 wdv;
    let wdx := @Rules.mul_rules false (raa) (2 * R);
    let wdy := stack (2 * R) (stack R wbQ);
    let wdz := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wdy;
    let wdA := step (start wdy);
    let wdB := @Rules.Scale.linear (2 * R) R false 2 0 wdu;
    let wdC := wdx.1 wdf (endLT (Pack.zeroP wdz) (minusW (start wdy)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wdz) (plusW wdA) wdv)) (testRev (sM 2 (minusW wdA)) (plusW (start wdy)) wdB)) rfl);
    let wdD := wdx.2.2.2.2.2.2.2.2.2.2.1 wdC;
    let wdE := wcT.1 (@chainSW wbx (rai * ral) (rak) wcG (@RealTerm.eqGe (rak) (rai * ral) wbl)) (endLT (Pack.zeroP wcX) (minusW (step wcY)) 0 (sumW (testLE wcZ (plusW wcY) wdh) (sumW (testLT wcZ (plusW (start wcW)) (endLT (Pack.zeroP wdl) (minusW (start wdk))
       0 (sumW (testLE wdm (plusW (step wdn)) wdo) (sumW (testLT wdm (plusW wdn) (@chainSW wbx waL wdi wds (@RealTerm.eqGe wdi waL wdt))) (testRev (aM (minusW (step wdn)) (minusW wdn)) (plusW (start wdk)) wdw))) rfl)) (testRev (aM (minusW wcY) (minusW (start
       wcW))) (plusW (step wcY)) wdD))) rfl);
    let wdF := wcT.2.2.2.2.2.2.2.2.2.2.1 wdE;
    let wdG := @RealTerm.scale kQ1 1;
    let wdH := @Rules.L false waI;
    let wdI := @Asym.wideTail false waD 1 waH wbF;
    let wdJ := @chainWS wbx waD waI wbE (@Asym.wideHead false waD 1 waI wdI);
    let wdK := stack waL (stack waM (stack 1 (stack wdH (@Pack.Slots.nil 83888720))));
    let wdL := step (start wdK);
    let wdM := step (step wdL);
    let wdN := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wdK;
    let wdO := plusW (step wdL);
    let wdP := start (stack waL (stack 1 (@Pack.Slots.nil 680)));
    let wdQ := start (stack waD (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wdR := step (step wdQ);
    let wdS := @Asym.envelopeRight waD wap wat wbC;
    let wdT := @Asym.wideHead false waD 0 wdH (@Asym.wideTail false waD 0 waI wdI);
    let wdU := @RealTerm.notLe waI wdG (@revLe (@RealTerm.le waI wdG) wdH (@RealTerm.add waM (@RealTerm.scale 64 waL)) (@Rules.compareLe false false false 0 64 waI 1 wdJ) (endLT (aP (plusW wdL) (sP 64 (plusW (start wdK)))) (minusW wdM) 9 (sumW (sumW (mulW 9
       (testLE (minusW wdL) (Pack.zeroP wdN) (@RealTerm.eqLe waM wbx wbe))) (mulW 63 (testLT (sM 10 (minusW (start wdK))) (sP 7 wdO) (endLT (sP 10 (plusW wdP)) (sM 7 (minusW (step wdP))) 9 (testLT (sM 100 (minusW wdP)) (sP 70 (plusW (step wdP))) wbf.2) rfl))))
       (sumW (mulW 9 (testLT (sM 2097152 (minusW (step wdL))) (plusW wdM) (@chainWS (@RealTerm.scale 2097152 1) waD wdH (endLE (sP 2097152 (plusW wdR)) (minusW wdQ) 0 (sumW (mulW 1048575 (testLE (sM 2 (minusW wdR)) (plusW (step wdQ)) (@RealTerm.eqGe 2
       (@RealTerm.scale 2 1) wbV))) (testLE (sM 1048576 (minusW (step wdQ))) (plusW wdQ) ((@Asym.costSpecs waD 1048576 2 (@Asym.envelopeLeft waD waq was wdS)).1))) rfl) wdT))) (mulW 20971071 (testLT (Pack.zeroM wdN) wdO wbd)))) rfl));
    let wdV := plusW (step wba);
    let wdW := @Pack.Slots.nil 16;
    let wdX := start (stack (raj) (stack (rad) (stack (rai) wdW)));
    let wdY := step (step wdX);
    let wdZ := plusW (step wdX);
    let wea := @RealTerm.eqLe (raj) 1 wcu;
    let web := stack (rad) (stack (rag) (stack 1 wbQ));
    let wec := step (start web);
    let wed := endLE (plusW (step wec)) (minusW (start web)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) web)) (plusW wec) wcp) (testLE (aM (minusW wec) (minusW (step wec))) (plusW (start web)) wcq.2)) rfl;
    let wee := start (stack (raf) (stack (raj) (stack (ral) wdW)));
    let wef := step (step wee);
    let weg := @chainSW wbx (rah ^ m) (raf) wbW (@RealTerm.eqGe (raf) (rah ^ m) wbj);
    let weh := @Rules.compareLe false false false 0 1 (ral) (raf) wcF (endLE (plusW wef) (sM 2 (minusW wee)) 0 (sumW (testEq (minusW wef) (aP (plusW wee) (plusW (step wee))) wcE) (testLE (minusW (step wee)) (plusW wee) (@chainWW (raj) 1 (raf) wea (wcD.2
       weg)))) rfl);
    let wei := (@Rules.mul_rules false (rae) (raf)).1 wbO weg;
    let wej := @Rules.L false ((rac)⁻¹);
    let wek := stack (@Rules.L false (rab * (rac)⁻¹)) (stack (@Rules.L false (rab * 4⁻¹)) (stack waI (stack waH (stack wah (stack (@Rules.Scale.K false 4 1) (stack (@Rules.Scale.K false 1 4) (stack (@Rules.L false ((rac)⁻¹ * (rae * raf))) (stack wdi (stack waL
       (stack wej (stack (@Rules.L false (rab)) (stack 1 (@Pack.Slots.nil kQ2)))))))))))));
    let wel := step (start wek);
    let wem := step (step wel);
    let wen := step (step wem);
    let weo := step (step wen);
    let wep := step (step weo);
    let weq := aP (plusW (start wek)) (sP 8 (plusW wep));
    let wer := @Pack.Slots.nil 20;
    let wes := stack (rab) (stack (rab * 4⁻¹) wer);
    let wet := Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 1)) wes;
    let weu := step (start wes);
    let wev := @Rules.nat_mul m (2 ^ m);
    let wew := @chainSW wbx (rae * raf) (rab) wei (@RealTerm.eqGe (rab) (rae * raf) wev);
    let wex := @Rules.Scale.right (rab) (4⁻¹) false 1 4 (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4));
    let wey := @Rules.Scale.linear (rab * 4⁻¹) (rab) false 1 3 wex;
    let wez := endLT (Pack.zeroP wet) (minusW weu) 3 (sumW (testLT (Pack.zeroM wet) (plusW (start wes)) wew) (testRev (minusW (start wes)) (sP 4 (plusW weu)) wey)) rfl;
    let weA := @Rules.L false (Real.exp (rab / 4) * 2⁻¹);
    let weB := @Rules.L false ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)));
    let weC := @Rules.L false (Real.exp R);
    let weD := @Rules.L false (rae * (rac)⁻¹);
    let weE := @Rules.L false (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)));
    let weF := @Rules.L false (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))));
    let weG := @Rules.L false T;
    let weH := @Rules.L false (Real.exp (rab / 4));
    let weI := @Rules.L false (Real.exp (rab / rac));
    let weJ := @Rules.Scale.K false 1 2;
    let weK := stack wab (stack wac (stack (rae * Rules.L false rah) (stack wad (stack weA (stack (rak * Rules.L false (raa * (2 * R))) (stack (raa * (2 * R)) (stack weB (stack weC (stack wae (stack waf (stack weD (stack weE (stack war (stack (rae * (rac)⁻¹)
       (stack (rae * raf) (stack weF (stack weG (stack (rab * 4⁻¹) (stack weH (stack wej (stack (rab) (stack waj (stack wal (stack (rab * (rac)⁻¹) (stack weI (stack wao (stack wan (stack wam (stack waG (stack waI (stack waH (stack (raa * R) (stack (rac) (stack
       waD (stack waJ (stack waz (stack waK (stack R (stack weJ (stack wdi (stack waL (stack waM (stack 1 (stack wax (@Pack.Slots.nil kQ3)))))))))))))))))))))))))))))))))))))))))))));
    let weL := step (start weK);
    let weM := step (step weL);
    let weN := step (step weM);
    let weO := step (step weN);
    let weP := step (step weO);
    let weQ := step (step weP);
    let weR := step (step weQ);
    let weS := step (step weR);
    let weT := step (step weS);
    let weU := plusW (step weT);
    let weV := step (step weT);
    let weW := step (step weV);
    let weX := step (step weW);
    let weY := step (step weX);
    let weZ := step (step weY);
    let wfa := step (step weZ);
    let wfb := step (step wfa);
    let wfc := step (step wfb);
    let wfd := Pack.zeroM (Pack.Env.mk kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up
       kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3
       (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 (Pack.up kQ3 1))))))))))))))))))))))))))))))))))))))))))))) weK);
    let wfe := step (step wfc);
    let wff := step (step wfe);
    let wfg := step (step wff);
    let wfh := step (step wfg);
    let wfi := step (step wfh);
    let wfj := plusW (step wfh);
    let wfk := (@Rules.exp_false (rab / rac)).2;
    let wfl := @Rules.inv_rules false (rac);
    let wfm := @Rules.exp_false R;
    let wfn := (@Rules.pow_rules false (raa * (2 * R)) ((j + 1) * (2 ^ m + 1))).2;
    let wfo := @Monomial.Proof.dist (raa) (2 * R) (@RealTerm.scale 2 R) (raa * (2 * R)) (@RealTerm.scale 2 (raa * R)) (@Monomial.Proof.rfl' (raa * (2 * R))) (@Monomial.Proof.scale (raa) 2 R (raa * R) (@Monomial.Proof.rfl' (raa * R))) wdB;
    let wfp := @Rules.Scale.Kinv false 2;
    let wfq := plusW (step wfc);
    let wfr := (@Asym.costSpecs waD 1048576 war (@Asym.envelopeRight waD waq was wdS)).1;
    let wfs := (@Asym.costSpecs waD 1048576 (raa * (2 * R)) (@Asym.envelopeLeft waD wav waB wbp)).1;
    let wft := @chainSW wbx 1 T wbd hT;
    let wfu := @liftLe false T (Real.exp (rab / rac)) hT' wft;
    let wfv := sP 1048576 (plusW wfi);
    let wfw := (@Rules.Scale.lift false (Real.exp (rab / 4) * 2⁻¹) (Real.exp (rab / 4)) false 1 2 wcd rfl).1 wcc.1;
    let wfx := @Rules.mul_rules false (rae) ((rac)⁻¹);
    let wfy := wfx.2.2.2.2;
    let wfz := wfl.2.1 (@chainWS wbx waD (rac) wbE waX);
    let wfA := wfy.2.2.2.2.2.2.1 (wfx.1 wbO wfz);
    let wfB := ((@Rules.log_rules false (rae * (rac)⁻¹)).2).1 (wfy.1 ((@Rules.nat_rules m).1) (wfl.2.2.2.1 wbv));
    let wfC := (((((@Rules.mul_rules false T (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))).2).2).2).2).2;
    let wfD := @Rules.mul_rules false (Real.exp R) ((raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)));
    let wfE := wfD.2.2.2.2.2.2.2.2.2.2.1 (wfD.1 wfm.1 (wfn.1 wdC));
    let wfF := ((@Rules.log_rules false (rak * Rules.L false (raa * (2 * R)))).2).1 (@RealTerm.weaken wbx (rak * Rules.L false (raa * (2 * R))) wdE);
    let wfG := minusW (step wfh);
    let wfH := stack 1 (@Pack.Slots.nil 1352);
    let wfI := stack waw wfH;
    let wfJ := step (start wfI);
    let wfK := stack 1 (@Pack.Slots.nil 1476);
    let wfL := stack wcU (stack wcV (stack waw wfK));
    let wfM := step (start wfL);
    let wfN := step (step wfM);
    let wfO := stack wcU (stack wdi (stack wdj wfK));
    let wfP := step (start wfO);
    let wfQ := step (step wfP);
    let wfR := start (stack wdi (stack waL (stack 1 (@Pack.Slots.nil 1076))));
    let wfS := step (step wfR);
    let wfT := @Rules.compareLt false false false 0 1 1 waw wbd (endLT (plusW wfJ) (sM 2 (minusW (start wfI))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wfJ)) (sP 100 (plusW (start wfI))) (endLT (sP 69 (plusW wfN)) (sM 100 (minusW (step wfM))) 0 (sumW (mulW 99
       (testLE (Pack.zeroM (Pack.Env.mk 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 1)))) wfL)) (plusW wfM) wdh)) (sumW (testLT (sM 69 (minusW wfN)) (sP 100 (plusW (start wfL))) (endLT (sP 69 (plusW wfQ)) (sM 100 (minusW (start wfO))) 0 (sumW
       (mulW 99 (testLE (Pack.zeroM (Pack.Env.mk 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 (Pack.up 1476 1)))) wfO)) (plusW (step wfP)) wdo)) (sumW (testLT (sM 69 (minusW wfQ)) (sP 100 (plusW wfP)) (endLT (sP 69 (plusW wfS)) (sM 100 (minusW wfR)) 0 (sumW
       (testLT (sM 69 (minusW wfS)) (sP 100 (plusW (step wfR))) wbf.1) (mulW 99 (testRev (minusW (step wfR)) (plusW wfR) wdt))) rfl)) (mulW 99 (testRev (aM (minusW (step wfP)) (minusW wfP)) (plusW (start wfO)) wdw)))) rfl)) (mulW 99 (testRev (aM (minusW wfM)
       (minusW (start wfL))) (plusW (step wfM)) wdD)))) rfl))) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wfI)) (plusW wfJ) wbd))) rfl);
    let wfU := stack 1 wer;
    let wfV := start (stack (raj) (stack (rad) (stack (rai) wfU)));
    let wfW := step (step wfV);
    let wfX := sP 2 (plusW (step wfW));
    let wfY := minusW (step wfW);
    let wfZ := plusW (step wfV);
    let wga := sumW (testLE wfY (plusW wfV) wcv) (testRev (aM (minusW (step wfV)) (minusW wfV)) (plusW wfW) wcx);
    let wgb := stack (raf) (stack (raj) (stack (ral) (stack (rah ^ m) wfU)));
    let wgc := step (start wgb);
    let wgd := step (step wgc);
    let wge := @Rules.compareLt false false false 0 0 (rah ^ m) (ral) wbW (endLT (plusW wgd) (minusW (step wgc)) 0 (sumW (sumW (testLT (Pack.zeroM (Pack.Env.mk 20 (Pack.up 20 (Pack.up 20 (Pack.up 20 (Pack.up 20 (Pack.up 20 1))))) wgb)) (plusW (step wgd)) wbd)
       (testRev (minusW wgd) (plusW (start wgb)) wbj)) (sumW (testRev (aM (minusW (start wgb)) (minusW wgc)) (plusW (step wgc)) wcE) (testRev (minusW (step wgd)) (plusW wgc) wcu))) rfl);
    let wgf := @RealTerm.scale 256 (rae * (rac)⁻¹);
    let wgg := @Rules.L false (rae * Rules.L false rah);
    let wgh := @Rules.mul_rules false (rae) (@Rules.L false (rah));
    let wgi := wgh.1 wbO wds;
    let wgj := stack waI (stack waH (stack weD (stack waL (stack wam (stack (@Rules.L false waL) (stack wgg (stack waM (stack wej (stack 1 (@Pack.Slots.nil kQ4))))))))));
    let wgk := step (start wgj);
    let wgl := step (step wgk);
    let wgm := step (step wgl);
    let wgn := Pack.zeroM (Pack.Env.mk kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 (Pack.up kQ4 1)))))))))) wgj);
    let wgo := step (step wgm);
    let wgp := step (step wgo);
    let wgq := stack waL wfH;
    let wgr := step (start wgq);
    let wgs := @RealTerm.notLe (rae * Rules.L false rah) wgf (@revLe (@RealTerm.le (rae * Rules.L false rah) wgf) wgg (@RealTerm.add weD (@RealTerm.scale 8 waL)) (@Rules.compareLe false false false 0 8 (rae * Rules.L false rah) (rae * (rac)⁻¹) wgi) (endLT (aP
       (plusW (step wgk)) (sP 8 (plusW wgl))) (minusW (step wgm)) 99 (sumW (sumW (sumW (mulW 120892581961462917365759369 (testLT wgn (plusW wgp) wbd)) (mulW 99 (testRev wgn (plusW wgo) wbe))) (sumW (mulW 8 (testLT (sM 100 (minusW wgl)) (sP 70 (plusW wgp))
       wbf.2)) (mulW 99 (testEq (minusW (step wgo)) (minusW wgk) wfl.1)))) (sumW (sumW (mulW 99 (testLT (sM 65536 (minusW (start wgj))) (aP (plusW wgk) (sP 1048576 (plusW wgp))) wbG)) (mulW 99 (testRev (aM (minusW (step wgl)) (minusW wgm)) (plusW (step wgm))
       (wgh.2.2.2.2.2.2.2.2.2.2.1 wgi)))) (sumW (mulW 99 (testEq (minusW (step wgk)) (aP (plusW (step wgl)) (plusW (step wgo))) wfA)) (sumW (mulW 99 (testLT (minusW wgo) (aP (plusW wgm) (sP 1 (plusW wgl))) (@Rules.compareLt false false false 0 1 1 waL wbd
       (endLT (plusW wgr) (sM 2 (minusW (start wgq))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wgr)) (sP 100 (plusW (start wgq))) wbf.1)) (mulW 37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wgq)) (plusW wgr) wbd))) rfl)))) (mulW
       6553599 (testLT (sM kQ1 (minusW wgp)) (plusW (start wgj)) wdU)))))) rfl));
    let wgt := @Monomial.Proof.right (R * 1);
    let wgu := @Monomial.Proof.single (raa);
    let wgv := @Project.posLe R 1 (raa) R (raa * R) (@Monomial.Proof.join (R * 1) R (R * 1) (@Monomial.Proof.merge R 1 (R * 1) 1 (R * 1) wcP (@Monomial.Proof.rfl' 1) wgt) wcP) (@Monomial.Proof.join (R * raa) (raa * R) (raa * (R * 1)) (@Monomial.Proof.merge R
       (raa) (R * 1) (raa * 1) (raa * (R * 1)) wcP wgu (@Monomial.Proof.takeR (raa) (R * 1) 1 (R * 1) wgt)) (@Monomial.Proof.merge (raa) R (raa * 1) (R * 1) (raa * (R * 1)) wgu wcP (@Monomial.Proof.takeL (raa) 1 (R * 1) (R * 1) (@Monomial.Proof.left (R *
       1))))) wdv wdg;
    let wgw := step (step wep);
    let wgx := plusW (step wgw);
    let wgy := sumW (mulW 12089258196146291736575929 (testLT (Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2 (Pack.up kQ2
       1))))))))))))) wek)) wgx wbd)) (testLT (sM 100 (minusW wep)) (sP 70 wgx) wbf.2);
    let wgz := sumW (mulW 9 (testRev (minusW (step wem)) (plusW wgw) (@Rules.compareEq false (rab) (rae * raf) wev))) (sumW (mulW 9 (testEq (minusW (step wep)) (minusW wem) wfl.1)) (mulW 19 (testEq (minusW (step weo)) (plusW wep) wdt)));
    let wgA := @Monomial.Proof.single ((rac)⁻¹);
    let wgB := @Monomial.Proof.single (rab);
    let wgC := @Rules.mul_rules false ((rac)⁻¹) (rae * raf);
    let wgD := sumW (sumW (mulW 9 (testEq (minusW (start wek)) (plusW weo) (@Rules.compareEq false (rab * (rac)⁻¹) ((rac)⁻¹ * (rae * raf)) (@Monomial.Proof.dist ((rac)⁻¹) (rab) (rae * raf) (rab * (rac)⁻¹) ((rac)⁻¹ * (rae * raf)) (@Monomial.Proof.join ((rac)⁻¹
       * rab) (rab * (rac)⁻¹) (rab * ((rac)⁻¹ * 1)) (@Monomial.Proof.merge ((rac)⁻¹) (rab) ((rac)⁻¹ * 1) (rab * 1) (rab * ((rac)⁻¹ * 1)) wgA wgB (@Monomial.Proof.takeR (rab) ((rac)⁻¹ * 1) 1 ((rac)⁻¹ * 1) (@Monomial.Proof.right ((rac)⁻¹ * 1))))
       (@Monomial.Proof.merge (rab) ((rac)⁻¹) (rab * 1) ((rac)⁻¹ * 1) (rab * ((rac)⁻¹ * 1)) wgB wgA (@Monomial.Proof.takeL (rab) 1 ((rac)⁻¹ * 1) ((rac)⁻¹ * 1) (@Monomial.Proof.left ((rac)⁻¹ * 1))))) (@Monomial.Proof.rfl' ((rac)⁻¹ * (rae * raf))) wev)))) (sumW
       (mulW 9 (testRev (nM (plusW wen)) (plusW (step wen)) (@Rules.Scale.Kinv false 4))) (mulW 9 (testEq (minusW wen) (sP 2 (plusW (step weo))) (@Rules.Scale.Kpower false 4 2 2 rfl))))) (sumW (sumW (mulW 9 (testLT (sM 65536 (minusW (step wel))) (aP (plusW
       wem) (sP 1048576 wgx)) wbG)) (mulW 9 (testEq (minusW weo) (aP (plusW (step wep)) (plusW (step wem))) (wgC.2.2.2.2.2.2.2.2.2.2.1 (wgC.1 wfz wei))))) (sumW (mulW 9 (testRev (aM (minusW wgw) (minusW (step wen))) (plusW wel) ((@Rules.Scale.lift false (rab *
       4⁻¹) (rab) false 1 4 wex rfl).1 wew))) (mulW 655359 (testLT (sM kQ1 (minusW (step wgw))) (plusW (step wel)) wdU))));
    let wgE := stack wab (stack wac (stack wad (stack wao (stack wan (stack wam (stack waG (stack wdH (stack waI (stack wag (stack waH (stack wah (stack (rac) (stack waD (stack waJ (stack waz (stack waK (stack wai (stack waL (stack 1 (stack wax
       (@Pack.Slots.nil kQ5)))))))))))))))))))));
    let wgF := step (start wgE);
    let wgG := step (step wgF);
    let wgH := step (step wgG);
    let wgI := step (step wgH);
    let wgJ := step (step wgI);
    let wgK := step (step wgJ);
    let wgL := step (step wgK);
    let wgM := step (step wgL);
    let wgN := step (step wgM);
    let wgO := step (step wgN);
    let wgP := sP 1048576 (plusW wgO);
    let wgQ := plusW (step wgI);
    let wgR := plusW (step wgN);
    let wgS := stack wab (stack wac (stack (rae * Rules.L false rah) (stack wad (stack weA (stack (rak * Rules.L false (raa * (2 * R))) (stack (raa * (2 * R)) (stack weB (stack weC (stack weD (stack weE (stack war (stack (rae * (rac)⁻¹) (stack (rae * raf)
       (stack weF (stack weG (stack (rab * 4⁻¹) (stack weH (stack wej (stack (rab) (stack waj (stack wak (stack wal (stack (rab * (rac)⁻¹) (stack weI (stack wao (stack wan (stack wam (stack waG (stack waI (stack waH (stack (raa * R) (stack (rac) (stack waD
       (stack waJ (stack waz (stack waK (stack R (stack weJ (stack wdi (stack waL (stack waM (stack 1 (stack wax (@Pack.Slots.nil kQ6))))))))))))))))))))))))))))))))))))))))))));
    let wgT := step (start wgS);
    let wgU := step (step wgT);
    let wgV := step (step wgU);
    let wgW := step (step wgV);
    let wgX := step (step wgW);
    let wgY := step (step wgX);
    let wgZ := step (step wgY);
    let wha := step (step wgZ);
    let whb := plusW (step wha);
    let whc := step (step wha);
    let whd := step (step whc);
    let whe := step (step whd);
    let whf := step (step whe);
    let whg := step (step whf);
    let whh := step (step whg);
    let whi := step (step whh);
    let whj := step (step whi);
    let whk := step (step whj);
    let whl := plusW (step whj);
    let whm := Pack.zeroM (Pack.Env.mk kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up
       kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6
       (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 (Pack.up kQ6 1)))))))))))))))))))))))))))))))))))))))))))) wgS);
    let whn := step (step whk);
    let who := step (step whn);
    let whp := step (step who);
    let whq := step (step whp);
    let whr := plusW (step whq);
    let whs := minusW (step whp);
    let wht := plusW (step whi);
    let whu := plusW (step whp);
    let whv := sP 1048576 whr;
    let whw := step (step whq);
    let whx := stack 1 wdW;
    let why := stack (raj) (stack (rad) (stack (rai) whx));
    let whz := step (start why);
    let whA := step (step whz);
    let whB := stack (rad - rag) (stack (rad) (stack (rag) whx));
    let whC := step (start whB);
    let whD := step (step whC);
    Classical.byContradiction (fun hB4211 =>
    let whE := @Asym.realNLt (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) (Real.exp (rab / 4) / 2) hB4211;
    let whF := @chainSW wbx (Real.exp (rab / 4) * 2⁻¹) (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) wce whE;
    let whG := wbY.2.2.2.2.2.1 whF;
    let whH := (((((((((((@Rules.mul_rules false (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) (rad - rag)).2).2).2).2).2).2).2).2).2).2).1 (endLT wcK (minusW wcL) 0 (sumW wcM (sumW (testLT (Pack.zeroM wcJ) wcN whF) wcS))
       rfl);
    let whI := @Rules.compareLe false false false 0 0 (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) * (rad - rag)) whF (endLE wcN
       (minusW wcL) 0 (sumW wcS wcM) rfl);
    let whJ := @liftLe false (Real.exp (rab / 4) * 2⁻¹) (rad * (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) whE wce;
    let whK := @RealTerm.notLe (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) wbx (@revLe (@RealTerm.le (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) wbx) (rad * (T * (Real.exp R * R *
       (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))))) wbx (wbY.1 ((@Rules.nat_rules j).1)) whF);
    let whL := wfC.2.2.2.2.2.1 whK;
    let whM := (((((((((((@Rules.mul_rules false (Real.exp R * R) (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))).2).2).2).2).2).2).2).2).2).2).1 (@RealTerm.notLe (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) wbx (@revLe
       (@RealTerm.le (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1)))) wbx) (T * (Real.exp R * R * (Real.exp R * (raa * (2 * R)) ^ ((j + 1) * (2 ^ m + 1))))) wbx (wfC.1 (@RealTerm.weaken wbx T wft)) whK));
    @splitGuard (rad - rag) 1 (fun hB3116 =>
    let whN := @Rules.compareLe false false false 0 0 (rad - rag) 1 wcr hB3116;
    @splitGuard (rae * raf) waa (fun hB1496 => endW (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW (step waW)) (plusW waW) waX)) (sumW (mulW 9353610478917778668388514589856756208286118395248639 (testLT (Pack.zeroM waY) (plusW wbc) wbd)) (mulW 26214399
       (testEq (minusW wbb) (Pack.zeroP waY) wbe)))) (sumW (mulW 1835007 (testLT (sM 100 (minusW (step wba))) (sP 70 (plusW wbc)) wbf.2)) (sumW (mulW kQ7 (testLT (minusW (step waU)) (plusW waT) wbi)) (mulW 26214399 (testEq (minusW waQ) (plusW (step waO))
       wbk))))) (sumW (sumW (mulW 26214399 (testEq (minusW (start waN)) (plusW wba) wbm)) (sumW (mulW 26214399 (testRev (minusW waR) (plusW (step waQ)) wbn)) (mulW 24 (testLE (sM 1048576 (minusW (step wbb))) (plusW (step waW)) wbr)))) (sumW (mulW kQ7 (testLE
       (sM 1048576 (minusW waW)) (plusW (step waU)) wbt)) (sumW (mulW 118059162071741130342374 (testLT (sM 65536 (minusW (step waV))) (aP (plusW waW) wbu) wbw)) (mulW 7737125245533626718117887999 (testLT (sM 65536 (minusW waV)) (aP (plusW (step waV)) wbu)
       wbG)))))) (sumW (sumW (sumW (mulW 26214399 (testLT (sM 65536 (minusW (step waT))) (aP (plusW waU) wbu) wbL)) (sumW (mulW 1717986918399 (testLT (sM 65536 (minusW waT)) (aP (plusW (step waT)) wbu) wbM)) (mulW 26214399 (testRev (aM (minusW waU) (minusW
       (step waO))) (plusW waR) wbX)))) (sumW (mulW 26214399 (testRev (aM (minusW waS) (minusW (step waR))) (plusW (step waS)) whG)) (sumW (mulW 26214399 (testEq (minusW wba) (aP (plusW (step waZ)) (plusW waZ)) wcH)) (mulW 26214399 (testEq (minusW (step waP))
       (aP (plusW (step waR)) (plusW waP)) whH))))) (sumW (sumW (mulW 26214399 (testEq (minusW waO) (aP (plusW (start waN)) (plusW (step wbb))) wdF)) (sumW (mulW 507060240091291760598573907967999 (testLT (sM kQ1 (minusW wbc)) (plusW waV) wdU)) (mulW 26214399
       (testLE (minusW (step waZ)) (aP (plusW waS) (sP 1 wdV)) (@Rules.compareLe false false false 0 1 (rai) (rad) wcy (endLE (plusW wdY) (sM 2 (minusW (step wdX))) 0 (sumW (testEq (minusW wdY) (aP wdZ (plusW wdX)) wcx) (testLE (minusW wdX) wdZ (@chainWW (raj)
       1 (rad) wea wed))) rfl)))))) (sumW (sumW (mulW 26214399 (testLE (minusW waZ) (aP (plusW waQ) (sP 1 wdV)) weh)) (mulW 26214399 (testLE (minusW (step waS)) (plusW (step waP)) whI))) (sumW (mulW 26214399 (testLE (minusW waP) (plusW wbb) whN)) (mulW
       26214399 (testLE (minusW (step waQ)) (aP (plusW waO) (sP 5 wdV)) (@Rules.compareLe false false false 0 5 (rae * raf) (rak * Rules.L false (raa * (2 * R))) wei hB1496)))))))) rfl) (fun hB3114 => endW (sumW (sumW (sumW (mulW 9 (testLE (minusW wel) weq
       (@Rules.compareLe false false false 0 8 (rab * 4⁻¹) (rab * (rac)⁻¹) wez (endLE weU (sM 256 (minusW (step weX))) 204799 (sumW (sumW (sumW (sumW (sumW (mulW 74 (testLT (minusW (step wfc)) (plusW wfc) waX)) (mulW
       143338873547901932453528816086758298975755070060904237907354583039 (testLT wfd (plusW wfi) wbd))) (sumW (mulW kQ8 (testRev wfd wfj wbe)) (sumW (mulW 524287 (testLT (sM 100 (minusW wfh)) (sP 70 (plusW wfi)) wbf.2)) (mulW kQ9 (testLT (minusW wfa) (plusW
       (step weY)) wbi))))) (sumW (sumW (mulW 52428799 (testEq (minusW weY) (plusW (step weX)) wfk)) (sumW (mulW 52428799 (testRev (minusW (step weT)) (plusW weV) wcc.2)) (mulW 13055999 (testRev (minusW weS) (plusW weW) wev)))) (sumW (mulW kQ10 (testRev (nM
       (plusW wfb)) (plusW (step weV)) wfl.1)) (sumW (mulW 13055999 (testRev (minusW weW) (sP 4 weU) wey)) (mulW 52428799 (testEq (minusW (step weO)) (plusW (step wff)) wfm.2)))))) (sumW (sumW (sumW (mulW 52428799 (testEq (minusW weO) (plusW weN) wfn.2.1))
       (mulW kQ11 (testRev (minusW (step weL)) (plusW weM) wbP.2.1))) (sumW (mulW kQ11 (testRev (minusW wff) (plusW (start weK)) wbm)) (sumW (mulW 52428799 (testEq (minusW (step wfg)) (plusW wfh) wdt)) (mulW 26214399 (testRev (sM 2 (minusW (step wfb))) (plusW
       (step weN)) wfo))))) (sumW (sumW (mulW 52428799 (testRev (nM (plusW (step wfg))) (plusW wfg) wfp)) (sumW (mulW 49 (testLE (sM 1048576 (minusW weR)) wfq wfr)) (mulW 24 (testLE (sM 1048576 (minusW (step weN))) wfq wfs)))) (sumW (mulW kQ9 (testLE (sM
       1048576 (minusW wfc)) (plusW wfa) wbt)) (sumW (mulW 52428799 (testLE (minusW weT) (plusW weY) wfu)) (mulW kQ12 (testLT (sM 65536 (minusW wfb)) (aP (plusW wfc) wfv) wbw))))))) (sumW (sumW (sumW (sumW (mulW 52428799 (testRev (aM (minusW weV) (minusW wfg))
       (plusW (step weM)) wfw)) (mulW 52428799 (testLE (minusW (step weM)) (plusW weX) whJ))) (sumW (mulW kQ13 (testLT (sM 65536 (minusW (step wfa))) (aP (plusW wfb) wfv) wbG)) (sumW (mulW kQ10 (testLT (sM 65536 (minusW weZ)) (aP (plusW (step weZ)) wfv) wbL))
       (mulW kQ14 (testLT (sM 65536 (minusW (step weY))) (aP (plusW weZ) wfv) wbM))))) (sumW (sumW (mulW kQ10 (testRev (aM (minusW (step weZ)) (minusW (step weV))) (plusW weQ) wfA)) (sumW (mulW kQ15 (testLT (sM 65536 (minusW weQ)) (aP (plusW (step weR)) wfv)
       wfB)) (mulW kQ11 (testRev (aM (minusW (step wfe)) (minusW wfe)) (plusW wff) wcH)))) (sumW (mulW 52428799 (testEq (minusW (step weW)) (aP (plusW weT) (plusW (step weS))) whL)) (sumW (mulW 52428799 (testEq (minusW (step weQ)) (aP (plusW (step weO)) (plusW
       weO)) wfE)) (mulW 52428799 (testEq (minusW (step weP)) (aP (plusW (step weW)) (plusW weP)) whH)))))) (sumW (sumW (sumW (mulW 52428799 (testEq (minusW (step weS)) (aP (plusW weR) (plusW (step weQ))) whM)) (sumW (mulW kQ11 (testRev (aM (minusW (start
       weK)) (minusW (step wfi))) (plusW weL) wdF)) (mulW 365363199 (testLT (sM 65536 (minusW weL)) (aP (plusW weN) wfv) wfF)))) (sumW (mulW kQ16 (testLT (sM kQ1 (minusW wfi)) (plusW (step wfa)) wdU)) (sumW (mulW kQ11 (testLT wfG (aP (plusW (step wfi)) (sP 1
       (plusW wfh))) wfT)) (mulW kQ11 (testLE (aM wfG (sM 1 (minusW wfh))) (plusW (step wfe)) (@Rules.compareLe false false false 1 0 1 (rai) wbd (endLE wfX (minusW wfW) 0 (sumW (testLE wfY wfZ wed) wga) rfl))))))) (sumW (sumW (mulW 52428799 (testLE (minusW
       weX) (plusW (step weP)) whI)) (sumW (mulW kQ11 (testLT (minusW weM) (plusW wfe) wge)) (mulW kQ11 (testLT (sM 256 (minusW (step weR))) (plusW (step weL)) wgs)))) (sumW (mulW 52428799 (testLE (minusW weP) wfj whN)) (sumW (mulW 13055999 (testLT (sM 32
       (minusW weN)) (plusW weS) hB3114)) (mulW 52428799 (testLE (minusW (step wff)) (plusW (step wfb)) wgv)))))))) rfl)))) wgy) wgz) wgD) rfl)) (fun hB4209 => @splitGuard (rae * raf) waa (fun hB3472 => endW (sumW (sumW (sumW (sumW (mulW 819199 (testLE (sM
       1048576 (minusW wgM)) (plusW wgL) ((@Asym.costSpecs waD 1048576 waz (@Asym.envelopeRight waD way waA wbq)).1))) (mulW 306499108173177771405819749791157872317251261683817512959 (testLT (Pack.zeroM (Pack.Env.mk kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5
       (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5 (Pack.up kQ5
       1))))))))))))))))))))) wgE)) (plusW wgO) wbd))) (sumW (mulW 51539607551 (testLT (sM 100 (minusW (step wgN))) (sP 70 (plusW wgO)) wbf.2)) (sumW (mulW 1638399 (testLT (minusW wgL) (plusW wgI) wdT)) (mulW kQ17 (testLT (minusW (step wgH)) (plusW wgG)
       wbi))))) (sumW (sumW (mulW kQ18 (testEq (minusW wgJ) (plusW (step wgF)) wbk)) (mulW kQ18 (testEq (minusW (start wgE)) (plusW (step wgM)) wbm))) (sumW (mulW kQ18 (testRev (minusW wgN) (plusW wgK) wbn)) (sumW (mulW 819199 (testLE (sM 1048576 (minusW (step
       wgO))) (plusW wgL) wbr)) (mulW kQ17 (testLE (sM 1048576 (minusW (step wgK))) (plusW (step wgH)) wbt)))))) (sumW (sumW (sumW (mulW 3868562622766813359059763199 (testLT (sM 65536 (minusW (step wgJ))) (aP (plusW (step wgK)) wgP) wbw)) (mulW
       253530120045645880299340641075199 (testLT (sM 65536 (minusW (step wgI))) (aP (plusW (step wgJ)) wgP) wbG))) (sumW (mulW 24 (testLT (sM 65536 (minusW wgI)) (aP wgQ wgP) (((@Rules.log_rules false waI).2).1 (@RealTerm.weaken wbx waI wdJ)))) (sumW (mulW
       kQ18 (testLT (sM 65536 (minusW (step wgG))) (aP (plusW wgH) wgP) wbL)) (mulW 56294995342131199 (testLT (sM 65536 (minusW wgG)) (aP (plusW (step wgG)) wgP) wbM))))) (sumW (sumW (mulW kQ18 (testRev (aM (minusW wgH) (minusW (step wgF))) (plusW wgN) wbX))
       (sumW (mulW kQ18 (testEq (minusW (step wgM)) (aP (plusW wgM) (plusW (step wgL))) wcH)) (mulW kQ18 (testEq (minusW wgF) (aP (plusW (start wgE)) (plusW (step wgO))) wdF)))) (sumW (mulW 16615349947311448411297588253504307174 (testLT (sM kQ1 (minusW wgO))
       wgQ wdU)) (sumW (mulW kQ18 (testLE (minusW (step wgL)) (aP (plusW wgJ) (sP 1 wgR)) weh)) (mulW kQ18 (testLE (minusW wgK) (aP (plusW wgF) (sP 5 wgR)) (@Rules.compareLe false false false 0 5 (rae * raf) (rak * Rules.L false (raa * (2 * R))) wei
       hB3472)))))))) rfl) (fun hB4207 => endW (sumW (sumW (sumW (mulW 9 (testLE (minusW wel) weq (@Rules.compareLe false false false 0 8 (rab * 4⁻¹) (rab * (rac)⁻¹) wez (endLE whb (sM 256 (minusW whf)) 204799 (sumW (sumW (sumW (sumW (sumW (mulW 74 (testLT
       (minusW whk) whl waX)) (mulW 143338873547901932453528816086758298975755070060904237907317882879 (testLT whm whr wbd))) (sumW (mulW kQ8 (testRev whm (plusW whq) wbe)) (sumW (mulW 1048575 (testLT (sM 100 whs) (sP 70 whr) wbf.2)) (mulW kQ9 (testLT (minusW
       (step whh)) (plusW whg) wbi))))) (sumW (sumW (mulW 52428799 (testEq (minusW (step whf)) (plusW whf) wfk)) (sumW (mulW 52428799 (testRev (minusW (step wha)) (plusW whc) wcc.2)) (mulW 13055999 (testRev (minusW wgZ) (plusW whd) wev)))) (sumW (mulW kQ10
       (testRev (nM wht) (plusW (step whc)) wfl.1)) (sumW (mulW 13055999 (testRev (minusW whd) (sP 4 whb) wey)) (mulW 52428799 (testEq (minusW (step wgW)) (plusW who) wfm.2)))))) (sumW (sumW (sumW (mulW 52428799 (testEq (minusW wgW) (plusW wgV) wfn.2.1)) (mulW
       kQ11 (testRev (minusW (step wgT)) (plusW wgU) wbP.2.1))) (sumW (mulW kQ11 (testRev (minusW (step whn)) (plusW (start wgS)) wbm)) (sumW (mulW 52428799 (testEq (minusW whp) whu wdt)) (mulW 26214399 (testRev (sM 2 (minusW whj)) (plusW (step wgV)) wfo)))))
       (sumW (sumW (mulW 52428799 (testRev (nM (plusW whp)) (plusW (step who)) wfp)) (sumW (mulW 49 (testLE (sM 1048576 (minusW wgY)) (plusW whk) wfr)) (mulW 24 (testLE (sM 1048576 (minusW (step wgV))) (plusW whk) wfs)))) (sumW (mulW kQ9 (testLE (sM 1048576
       (minusW (step whj))) (plusW (step whh)) wbt)) (sumW (mulW 52428799 (testLE (minusW wha) (plusW (step whf)) wfu)) (mulW kQ12 (testLT (sM 65536 (minusW (step whi))) (aP whl whv) wbw))))))) (sumW (sumW (sumW (sumW (mulW 52428799 (testRev (aM (minusW whc)
       (minusW (step who))) (plusW (step wgU)) wfw)) (mulW 52428799 (testLE (minusW (step wgU)) (plusW (step whe)) whJ))) (sumW (mulW kQ13 (testLT (sM 65536 (minusW whi)) (aP wht whv) wbG)) (sumW (mulW kQ10 (testLT (sM 65536 (minusW (step whg))) (aP (plusW
       whh) whv) wbL)) (mulW kQ14 (testLT (sM 65536 (minusW whg)) (aP (plusW (step whg)) whv) wbM))))) (sumW (sumW (mulW kQ10 (testRev (aM (minusW whh) (minusW (step whc))) (plusW wgX) wfA)) (sumW (mulW kQ15 (testLT (sM 65536 (minusW wgX)) (aP (plusW (step
       wgY)) whv) wfB)) (mulW 52428799 (testEq (minusW (step whe)) (aP (plusW whe) (plusW (step whd))) whG)))) (sumW (mulW kQ11 (testRev (aM (minusW whn) (minusW (step whk))) (plusW (step whn)) wcH)) (sumW (mulW 52428799 (testEq (minusW (step whd)) (aP (plusW
       wha) (plusW (step wgZ))) whL)) (mulW 52428799 (testEq (minusW (step wgX)) (aP (plusW (step wgW)) (plusW wgW)) wfE)))))) (sumW (sumW (sumW (mulW 52428799 (testEq (minusW (step wgZ)) (aP (plusW wgY) (plusW (step wgX))) whM)) (mulW kQ11 (testRev (aM
       (minusW (start wgS)) (minusW whw)) (plusW wgT) wdF))) (sumW (mulW 365363199 (testLT (sM 65536 (minusW wgT)) (aP (plusW wgV) whv) wfF)) (sumW (mulW kQ16 (testLT (sM kQ1 (minusW (step whq))) (plusW whi) wdU)) (mulW kQ11 (testLT (minusW whq) (aP (plusW
       whw) (sP 1 whu)) wfT))))) (sumW (sumW (mulW 52428799 (testLT (minusW whe) (plusW whn) (@Rules.compareLt false false false 0 0 (rad) (rai) wct (endLT (plusW whz) (minusW (step whz)) 0 (sumW (testLT (Pack.zeroM (Pack.Env.mk 16 (Pack.up 16 (Pack.up 16
       (Pack.up 16 (Pack.up 16 1)))) why)) (plusW whA) wbd) (sumW (testRev (aM (minusW whz) (minusW (start why))) (plusW (step whz)) wcx) (testRev (minusW whA) (plusW (start why)) wcu))) rfl)))) (sumW (mulW kQ11 (testLT (minusW wgU) (plusW (step whk)) wge))
       (mulW kQ11 (testLT (sM 256 (minusW (step wgY))) (plusW (step wgT)) wgs)))) (sumW (mulW 23944390246399 (testLT (aM (minusW whq) (sM 1 whs)) (plusW whn) (@Rules.compareLt false false false 1 0 1 (rai) wbd (endLT wfX (minusW wfW) 0 (sumW (testLT wfY wfZ
       (endLT (plusW whD) (minusW whC) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 (Pack.up 16 1)))) whB)) (plusW (step whC)) wcp) (sumW (testLT (minusW whD) (plusW (start whB)) hB4209) (testEq (minusW (start whB)) (aP
       (plusW whC) (minusW (step whC))) wcs))) rfl)) wga) rfl)))) (sumW (mulW 13055999 (testLT (sM 32 (minusW wgV)) (plusW wgZ) hB4207)) (mulW 52428799 (testLE (minusW who) (plusW whj) wgv)))))))) rfl)))) wgy) wgz) wgD) rfl))))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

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
-- Arithmetic certificate for budgetPowerUpper. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 6718547818531869943907995018854700
private abbrev kQ1 : ℕ := 18446744073709551616

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_budgetPowerUpper
    (i : ℕ)
    (K : ℕ)
    (d : ℕ)
    (hi : 0 < i)
    (hk : 0 < K)
    (z : ℕ)
    (m : ℕ)
    (evt401 : Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast i : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast d : ℝ) + 1))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast K : ℝ) - (Nat.cast 0 : ℝ))))))) 3 (rc z))
    (evt443 : Asym.Wide false (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast i : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast d : ℝ) + 1))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast K : ℝ) - (Nat.cast 0 : ℝ)))))))) 3 (rc m)) :
    (Real.exp (((rc d) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ i * Real.exp (((rc d) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54))) ^ K ≤ Real.exp ((rc (m * 2 ^ m)) / (rc z)) := by
  rw [show (rc (m * 2 ^ m)) / (rc z) ^ 54 = (rc (m * 2 ^ m)) * ((rc z) ^ 54)⁻¹ from div_eq_mul_inv ..]
  exact (
    let raa := (rc z);
    let rab := (rc (m * 2 ^ m));
    let rac := (rc d);
    let rad := (rc K);
    let rae := (rc i);
    let raf := (rc 0);
    let rag := (rc m);
    let rah := (rc (2 ^ m));
    let waa := stack (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (stack (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i)) (stack (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * (rad - raf)) (stack (rae * ((rac + 1) *
       (rab * (raa ^ 54)⁻¹)) * raf) (stack (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (stack (rae * rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (stack (@Rules.L false ((Real.exp ((rac +
       1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) ^ K)) (stack (rab * (raa)⁻¹) (stack (rad * (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (stack (@Rules.L false (Real.exp (rab / raa))) (@Pack.Slots.nil
       56))))))))));
    let wab := step (start waa);
    let wac := step (step wab);
    let wad := step (step wac);
    let wae := step (step wad);
    let waf := step (step wae);
    let wag := @Rules.exp_false (rab / raa);
    let wah := plusW (step wae);
    let wai := @Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i);
    let waj := @Monomial.Proof.rfl' (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i));
    let wak := (@Rules.pow_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) i).2;
    let wal := @Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)));
    let wam := @Monomial.Proof.single (rae);
    let wan := @Monomial.Proof.single (rad);
    let wao := @Monomial.Proof.merge (rae) (rad) (rae * 1) (rad * 1) (rae * (rad * 1)) wam wan (@Monomial.Proof.takeL (rae) 1 (rad * 1) (rad * 1) (@Monomial.Proof.left (rad * 1)));
    let wap := @Monomial.Proof.single wal;
    let waq := @Monomial.Proof.left (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1);
    let war := @Monomial.Proof.takeL (rad) 1 (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) waq;
    let was := @Monomial.Proof.merge (rad) (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (rad * 1) (rae * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) (rae * (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^
       54)⁻¹))) * 1))) wan (@Monomial.Proof.merge (rae) wal (rae * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (rae * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) wam wap (@Monomial.Proof.takeL (rae) 1 (Rules.L
       false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) waq)) (@Monomial.Proof.takeR (rae) (rad * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (rad * (Rules.L
       false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) war);
    let wat := @Rules.exp_false ((rac + 1) * (rab * (raa ^ 54)⁻¹));
    let wau := @Monomial.Proof.single (rac + 1);
    let wav := @Monomial.Proof.single (rab);
    let waw := @Monomial.Proof.single ((raa ^ 54)⁻¹);
    let wax := @Monomial.Proof.left ((raa ^ 54)⁻¹ * 1);
    let way := @Monomial.Proof.takeL (rac + 1) 1 ((raa ^ 54)⁻¹ * 1) ((raa ^ 54)⁻¹ * 1) wax;
    let waz := @Monomial.Proof.merge (rac + 1) (rab * (raa ^ 54)⁻¹) ((rac + 1) * 1) (rab * ((raa ^ 54)⁻¹ * 1)) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) wau (@Monomial.Proof.merge (rab) ((raa ^ 54)⁻¹) (rab * 1) ((raa ^ 54)⁻¹ * 1) (rab * ((raa ^ 54)⁻¹ * 1)) wav
       waw (@Monomial.Proof.takeL (rab) 1 ((raa ^ 54)⁻¹ * 1) ((raa ^ 54)⁻¹ * 1) wax)) (@Monomial.Proof.takeR (rab) ((rac + 1) * 1) ((raa ^ 54)⁻¹ * 1) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) way);
    let waA := @Monomial.Proof.left (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)));
    let waB := @Rules.Scale.nat 0;
    let waC := @Rules.mul_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i) (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)));
    let waD := @RealTerm.scale 2 (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * (rad - raf));
    let waE := @Rules.L false (rab * (raa)⁻¹);
    let waF := @Rules.L false (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * (rad - raf));
    let waG := @Rules.L false 2;
    let waH := @RealTerm.zero;
    let waI := @Rules.mul_rules false ((raa)⁻¹) (rag * rah);
    let waJ := @Rules.inv_rules false (raa);
    let waK := @Asym.costOf 1048576 1;
    let waL := @Asym.costOf 1048576 2;
    let waM := @Asym.envelope waK waL;
    let waN := @Rules.L false (rae);
    let waO := @Asym.costOf 1048576 waN;
    let waP := @Rules.L false (rac + 1);
    let waQ := @Asym.costOf 1048576 waP;
    let waR := @Rules.L false (rad - raf);
    let waS := @Asym.costOf 1048576 waR;
    let waT := @Asym.envelope waQ waS;
    let waU := @Asym.envelope waO waT;
    let waV := @Asym.envelope waM waU;
    let waW := @Pack.Slots.nil 4194308;
    let waX := stack waV (stack 1 waW);
    let waY := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waX;
    let waZ := step (start waX);
    let wba := @Rules.one_rule;
    let wbb := @RealTerm.reflex waV;
    let wbc := @Asym.envelopeLeft waV waM waU wbb;
    let wbd := endLT (Pack.zeroP waY) (minusW (start waX)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waY) (plusW waZ) wba)) (testLE (sM 1048576 (minusW waZ)) (plusW (start waX)) ((@Asym.costSpecs waV 1048576 1 (@Asym.envelopeLeft waV waK waL wbc)).1))) rfl;
    let wbe := @RealTerm.weaken waH waV wbd;
    let wbf := @chainWS waH waV (raa) wbe (@Asym.wideHead false waV 3 (raa) (id evt401));
    let wbg := @Asym.costOf 1048576 waV;
    let wbh := stack wbg (stack waV waW);
    let wbi := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wbh;
    let wbj := step (start wbh);
    let wbk := @Pack.Slots.nil 12;
    let wbl := stack 2 (stack 1 wbk);
    let wbm := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) wbl;
    let wbn := step (start wbl);
    let wbo := @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2);
    let wbp := (@Rules.mul_rules false (rag) (rah)).1 (@chainWS waH wbg (rag) (@RealTerm.weaken waH wbg (endLT (Pack.zeroP wbi) (minusW (start wbh)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wbi) (plusW wbj) wbd)) (testLE (sM 1048576 (minusW wbj)) (plusW
       (start wbh)) ((@Asym.costSpecs wbg 1048576 waV (@RealTerm.reflex wbg)).1))) rfl)) (@Asym.wideHead false wbg 3 (rag) (id evt443))) (@chainSW waH ((rc 2) ^ m) (rah) (((@Rules.pow_rules false ((rc 2)) m).2).1 (endLT (Pack.zeroP wbm) (minusW (start wbl)) 0
       (sumW (mulW 1 (testLT (Pack.zeroM wbm) (plusW wbn) wba)) (testRev (sM 2 (minusW wbn)) (plusW (start wbl)) wbo)) rfl)) (@RealTerm.eqGe (rah) ((rc 2) ^ m) (@Rules.nat_pow 2 m)));
    let wbq := waI.1 (waJ.2.1 wbf) wbp;
    let wbr := @Monomial.Proof.single ((raa)⁻¹);
    let wbs := @Rules.nat_mul m (2 ^ m);
    let wbt := @Monomial.Proof.dist ((raa)⁻¹) (rab) (rag * rah) (rab * (raa)⁻¹) ((raa)⁻¹ * (rag * rah)) (@Monomial.Proof.join ((raa)⁻¹ * rab) (rab * (raa)⁻¹) (rab * ((raa)⁻¹ * 1)) (@Monomial.Proof.merge ((raa)⁻¹) (rab) ((raa)⁻¹ * 1) (rab * 1) (rab * ((raa)⁻¹ *
       1)) wbr wav (@Monomial.Proof.takeR (rab) ((raa)⁻¹ * 1) 1 ((raa)⁻¹ * 1) (@Monomial.Proof.right ((raa)⁻¹ * 1)))) (@Monomial.Proof.merge (rab) ((raa)⁻¹) (rab * 1) ((raa)⁻¹ * 1) (rab * ((raa)⁻¹ * 1)) wav wbr (@Monomial.Proof.takeL (rab) 1 ((raa)⁻¹ * 1)
       ((raa)⁻¹ * 1) (@Monomial.Proof.left ((raa)⁻¹ * 1))))) (@Monomial.Proof.rfl' ((raa)⁻¹ * (rag * rah))) wbs;
    let wbu := @Rules.L false (raa);
    let wbv := @Rules.L false wbu;
    let wbw := stack (@Rules.L false ((raa)⁻¹ * (rag * rah))) (stack (@Rules.L false ((raa)⁻¹)) (stack waF (stack waE (stack (@Rules.L false (raa ^ 54)) (stack waR (stack (@Rules.L false ((raa ^ 54)⁻¹)) (stack waP (stack (@Rules.L false ((rac + 1) * (rab *
       (raa ^ 54)⁻¹))) (stack waN (stack wbv (stack wbu (stack waV (stack (@Rules.L false (rag * rah)) (stack (@Rules.L false ((rac + 1) * (raa ^ 54)⁻¹)) (stack (@Rules.L false ((rac + 1) * (raa ^ 54)⁻¹ * (rag * rah))) (stack waG (stack (@Rules.L false (rae *
       ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (stack 1 (@Pack.Slots.nil kQ0)))))))))))))))))));
    let wbx := step (start wbw);
    let wby := step (step wbx);
    let wbz := step (step wby);
    let wbA := step (step wbz);
    let wbB := step (step wbA);
    let wbC := step (step wbB);
    let wbD := step (step wbC);
    let wbE := step (step wbD);
    let wbF := @Asym.wideTail false waV 2 (raa) (id evt401);
    let wbG := @Asym.wideHead false waV 2 wbu wbF;
    let wbH := step (step wbE);
    let wbI := plusW (step wbH);
    let wbJ := @Rules.log_two_false.2;
    let wbK := @Rules.inv_rules false (raa ^ 54);
    let wbL := (@Rules.npowLit false (raa) 54 rfl).2;
    let wbM := plusW (step wbC);
    let wbN := @Asym.envelopeRight waV waM waU wbb;
    let wbO := @Asym.envelopeRight waV waO waT wbN;
    let wbP := @Rules.mul_rules false (rac + 1) ((raa ^ 54)⁻¹);
    let wbQ := stack (rac + 1) (stack (rac) (stack 1 wbk));
    let wbR := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wbQ;
    let wbS := Pack.zeroM wbR;
    let wbT := step (start wbQ);
    let wbU := endLT (Pack.zeroP wbR) (minusW (start wbQ)) 0 (sumW (testLE wbS (plusW wbT) ((@Rules.nat_rules d).1)) (sumW (testLT wbS (plusW (step wbT)) wba) (testRev (aM (minusW wbT) (minusW (step wbT))) (plusW (start wbQ)) (@Rules.add_rule (rac) 1)))) rfl;
    let wbV := wbK.2.1 (wbL.1 wbf);
    let wbW := wbP.1 wbU wbV;
    let wbX := @Rules.mul_rules false ((rac + 1) * (raa ^ 54)⁻¹) (rag * rah);
    let wbY := @Rules.mul_rules false (rae) ((rac + 1) * (rab * (raa ^ 54)⁻¹));
    let wbZ := stack (rae - raf) (stack (rae) (stack (raf) wbk));
    let wca := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wbZ;
    let wcb := step (start wbZ);
    let wcc := Pack.zeroM wca;
    let wcd := @RealTerm.eqGe (raf) waH (@Rules.Scale.zeroLinear (raf) 1 false 1 waB);
    let wce := endLT (Pack.zeroP wca) (minusW wcb) 0 (sumW (testLE wcc (plusW (step wcb)) wcd) (sumW (testLT wcc (plusW (start wbZ)) (@Monomial.Proof.grew (raf) (rae) ((@Asym.natLt 0 i hi).1))) (testEq (minusW (start wbZ)) (aP (plusW wcb) (minusW (step wcb)))
       (@Rules.sub_rule (rae) (raf))))) rfl;
    let wcf := (@Rules.mul_rules false (rac + 1) (rab * (raa ^ 54)⁻¹)).1 wbU ((@Rules.mul_rules false (rab) ((raa ^ 54)⁻¹)).1 (@chainSW waH (rag * rah) (rab) wbp (@RealTerm.eqGe (rab) (rag * rah) wbs)) wbV);
    let wcg := wbY.1 wce wcf;
    let wch := @Rules.mul_rules false (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (rad - raf);
    let wci := @Monomial.Proof.grew (raf) (rad) ((@Asym.natLt 0 K hk).1);
    let wcj := @RealTerm.scale kQ1 1;
    let wck := @Rules.L false wbv;
    let wcl := @Rules.L false 1;
    let wcm := @Asym.wideTail false waV 1 wbu wbF;
    let wcn := stack wck (stack waG (stack wcl (stack 1 (@Pack.Slots.nil 83888720))));
    let wco := step (start wcn);
    let wcp := Pack.Env.mk 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 (Pack.up 83888720 1)))) wcn;
    let wcq := step (step wco);
    let wcr := start (stack waG (stack 1 (@Pack.Slots.nil 680)));
    let wcs := start (stack waV (stack 2 (stack 1 (@Pack.Slots.nil 12582916))));
    let wct := step (step wcs);
    let wcu := @Monomial.Proof.merge (rad) wal (rad * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) wan wap war;
    let wcv := @Monomial.Proof.right (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1));
    let wcw := stack (rad) (stack (raf) (stack (rad - raf) wbk));
    let wcx := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wcw;
    let wcy := Pack.zeroM wcx;
    let wcz := step (start wcw);
    Classical.byContradiction (fun hB1243 => endW (sumW (sumW (sumW (testLT (minusW waf) (plusW (step wad)) (@liftLt false (Real.exp (rab / raa)) ((Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) ^ K)
       (@Asym.realNLe ((Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) ^ K) (Real.exp (rab / raa)) hB1243) wag.1)) (testRev (minusW wae) (plusW waf) wag.2)) (sumW (testEq (minusW (step wad)) (plusW (step wac))
       ((((@Rules.pow_rules false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) K).2).2).1)) (sumW (testEq (minusW wab) wah (@Monomial.Proof.dist (rad) wai (rae * Rules.L false (Real.exp ((rac + 1) * (rab *
       (raa ^ 54)⁻¹)))) (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i)) (rad * (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) waj (@Monomial.Proof.rfl' (rad * (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa
       ^ 54)⁻¹)))))) wak.2.1)) (mulW 1 (testEq (minusW (step wae)) (plusW wad) (@Monomial.Proof.dist (rae * rad) wal ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rad * (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (rae * rad * ((rac + 1) * (rab *
       (raa ^ 54)⁻¹))) (@Monomial.Proof.join (rae * rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (rad * (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (rae * (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^
       54)⁻¹))) * 1))) (@Monomial.Proof.merge (rae * rad) wal (rae * (rad * 1)) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (rae * (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1))) wao wap (@Monomial.Proof.takeL
       (rae) (rad * 1) (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) war)) was) (@Monomial.Proof.rfl' (rae * rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) wat.2))))))
       (sumW (sumW (mulW 1 (testEq (minusW wad) (aP (plusW wac) (plusW (step wab))) (@Monomial.Proof.gapR (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (raf) (rad) (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * raf) (rae * rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹)))
       (@Monomial.Proof.rfl' (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * raf)) (@Monomial.Proof.join (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * rad) (rae * rad * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (rae * (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))))
       (@Monomial.Proof.merge (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (rad) (rae * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))) (rad * 1) (rae * (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))))) (@Monomial.Proof.merge (rae) ((rac + 1) * (rab * (raa ^ 54)⁻¹))
       (rae * 1) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rae * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))) wam waz (@Monomial.Proof.takeL (rae) 1 (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) waA)) wan (@Monomial.Proof.takeL
       (rae) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rad * 1) (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))) (@Monomial.Proof.takeR (rad) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) 1 (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.right (rab *
       ((rac + 1) * ((raa ^ 54)⁻¹ * 1))))))) (@Monomial.Proof.merge (rae * rad) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rae * (rad * 1)) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rae * (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))))) wao waz
       (@Monomial.Proof.takeL (rae) (rad * 1) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rad * (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1)))) (@Monomial.Proof.takeL (rad) 1 (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) waA)))))))
       (mulW 1 (testEq (minusW wac) (Pack.zeroP (Pack.Env.mk 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 (Pack.up 56 1)))))))))) waa)) (@Rules.Scale.zeroLinear (rae * ((rac + 1) * (rab * (raa ^
       54)⁻¹)) * raf) (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) false 1 (@Rules.Scale.right (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹))) (raf) false 0 1 waB))))) (sumW (testEq (minusW (step wac)) (aP (plusW wab) (plusW (start waa))) ( (fun hB298 =>
       @Monomial.Proof.dist (rad) (@Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (@RealTerm.add wai wal) (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac +
       1) * (rab * (raa ^ 54)⁻¹)))) (@RealTerm.add (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i)) (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (@Monomial.Proof.rfl' (rad * Rules.L false (Real.exp ((rac + 1) *
       (rab * (raa ^ 54)⁻¹)) ^ i * Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (@Monomial.Proof.add (rad) wai wal (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ^ i)) (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) waj
       (@Monomial.Proof.rfl' (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))))) (waC.2.2.2.2.2.2.2.2.2.2.1 hB298)) (waC.1 (wak.1 wat.1) wat.1))) (sumW (testLT (sM 2 (minusW (step wab))) (plusW wae) (@RealTerm.notLe (rab * (raa)⁻¹) waD
       (@revLe (@RealTerm.le (rab * (raa)⁻¹) waD) waE (@RealTerm.add waF (@RealTerm.scale 1 waG)) (@Rules.compareLe false false false 0 1 (rab * (raa)⁻¹) (rae * ((rac + 1) * (rab * (raa ^ 54)⁻¹)) * (rad - raf)) (@chainSW waH ((raa)⁻¹ * (rag * rah)) (rab *
       (raa)⁻¹) wbq (@RealTerm.eqGe (rab * (raa)⁻¹) ((raa)⁻¹ * (rag * rah)) wbt))) (endLT (aP (plusW (step wbx)) (sP 1 (plusW (step wbE)))) (minusW wby) 26214399 (sumW (sumW (sumW (sumW (mulW 74 (testLT (minusW (step wbC)) (plusW wbC) wbG)) (mulW
       1679636954632967484429090797649919 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))))))) wbw)) wbI wba))) (sumW (mulW 262143 (testLT (sM 100 (minusW (step wbE))) (sP 70 wbI) wbJ)) (mulW 26214399 (testRev (nM (plusW wbC)) (plusW wbx) waJ.1)))) (sumW (sumW
       (mulW 26214399 (testEq (minusW (step wbz)) (minusW (step wby)) wbK.1)) (mulW 26214399 (testRev (sM 54 (minusW wbC)) (plusW (step wby)) wbL.2.1))) (sumW (mulW 26214399 (testRev (minusW (start wbw)) (plusW wby) (@Rules.compareEq false (rab * (raa)⁻¹)
       ((raa)⁻¹ * (rag * rah)) wbt))) (sumW (mulW 26214399 (testEq (minusW (step wbA)) (plusW wbE) (@Rules.compareEq false ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ((rac + 1) * (raa ^ 54)⁻¹ * (rag * rah)) (@Monomial.Proof.dist ((rac + 1) * (raa ^ 54)⁻¹) (rab) (rag *
       rah) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) ((rac + 1) * (raa ^ 54)⁻¹ * (rag * rah)) (@Monomial.Proof.join ((rac + 1) * (raa ^ 54)⁻¹ * rab) ((rac + 1) * (rab * (raa ^ 54)⁻¹)) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge ((rac + 1) * (raa
       ^ 54)⁻¹) (rab) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) (rab * 1) (rab * ((rac + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge (rac + 1) ((raa ^ 54)⁻¹) ((rac + 1) * 1) ((raa ^ 54)⁻¹ * 1) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) wau waw way) wav
       (@Monomial.Proof.takeR (rab) ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) 1 ((rac + 1) * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.right ((rac + 1) * ((raa ^ 54)⁻¹ * 1))))) waz) (@Monomial.Proof.rfl' ((rac + 1) * (raa ^ 54)⁻¹ * (rag * rah))) wbs)))) (mulW 24 (testLE (sM
       1048576 (minusW wbB)) wbM ((@Asym.costSpecs waV 1048576 waN (@Asym.envelopeLeft waV waO waT wbN)).1))))))) (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW wbA)) wbM ((@Asym.costSpecs waV 1048576 waP (@Asym.envelopeLeft waV waQ waS wbO)).1)))
       (mulW 24 (testLE (sM 1048576 (minusW wbz)) wbM ((@Asym.costSpecs waV 1048576 waR (@Asym.envelopeRight waV waQ waS wbO)).1)))) (sumW (mulW 1389363124 (testLT (sM 65536 (minusW (step wbB))) (aP (plusW wbC) (sP 1048576 wbI)) (((@Rules.log_rules false
       wbu).2).1 (@RealTerm.weaken waH wbu (@chainWS waH waV wbu wbe wbG))))) (mulW 26214399 (testRev (aM (minusW wbx) (minusW wbD)) (plusW (start wbw)) (waI.2.2.2.2.2.2.2.2.2.2.1 wbq))))) (sumW (sumW (mulW 26214399 (testEq (minusW (step wbD)) (aP (plusW wbA)
       (plusW (step wbz))) (wbP.2.2.2.2.2.2.2.2.2.2.1 wbW))) (mulW 26214399 (testEq (minusW wbE) (aP (plusW (step wbD)) (plusW wbD)) (wbX.2.2.2.2.2.2.2.2.2.2.1 (wbX.1 wbW wbp))))) (sumW (mulW 26214399 (testEq (minusW wbH) (aP (plusW wbB) (plusW (step wbA)))
       (wbY.2.2.2.2.2.2.2.2.2.2.1 wcg))) (sumW (mulW 26214399 (testEq (minusW (step wbx)) (aP (plusW wbH) (plusW wbz)) (wch.2.2.2.2.2.2.2.2.2.2.1 (wch.1 wcg wci)))) (mulW 91053301759999 (testLT (sM kQ1 (minusW (step wbH))) (plusW (step wbB)) (@RealTerm.notLe
       wbv wcj (@revLe (@RealTerm.le wbv wcj) wck (@RealTerm.add wcl (@RealTerm.scale 64 waG)) (@Rules.compareLe false false false 0 64 wbv 1 (@chainWS waH waV wbv wbe (@Asym.wideHead false waV 1 wbv wcm))) (endLT (aP (plusW (step wco)) (sP 64 (plusW wco)))
       (minusW (start wcn)) 9 (sumW (sumW (mulW 9 (testLE (minusW (step wco)) (Pack.zeroP wcp) (@RealTerm.eqLe wcl waH (@Rules.log_one_rule false)))) (mulW 63 (testLT (sM 10 (minusW wco)) (sP 7 (plusW wcq)) (endLT (sP 10 (plusW wcr)) (sM 7 (minusW (step wcr)))
       9 (testLT (sM 100 (minusW wcr)) (sP 70 (plusW (step wcr))) wbJ) rfl)))) (sumW (mulW 9 (testLT (sM 2097152 (minusW wcq)) (plusW (start wcn)) (@chainWS (@RealTerm.scale 2097152 1) waV wck (endLE (sP 2097152 (plusW wct)) (minusW wcs) 0 (sumW (mulW 1048575
       (testLE (sM 2 (minusW wct)) (plusW (step wcs)) (@RealTerm.eqGe 2 (@RealTerm.scale 2 1) wbo))) (testLE (sM 1048576 (minusW (step wcs))) (plusW wcs) ((@Asym.costSpecs waV 1048576 2 (@Asym.envelopeRight waV waK waL wbc)).1))) rfl) (@Asym.wideHead false waV
       0 wck (@Asym.wideTail false waV 0 wbv wcm))))) (mulW 20971071 (testLT (Pack.zeroM wcp) (plusW wcq) wba)))) rfl)))))))))) rfl)))) (testLE (minusW (start waa)) wah (@Project.posLe (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) 1 (rae)
       (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (rad * (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (@Monomial.Proof.join (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1) (rad * Rules.L
       false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) (@Monomial.Proof.merge (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹)))) 1 (rad * (Rules.L false (Real.exp
       ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) 1 (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) wcu (@Monomial.Proof.rfl' 1) wcv) wcu) (@Monomial.Proof.join (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * rae)
       (rad * (rae * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))) (rae * (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1))) (@Monomial.Proof.merge (rad * Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))))
       (rae) (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) (rae * 1) (rae * (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1))) wcu wam (@Monomial.Proof.takeR (rae) (rad * (Rules.L false (Real.exp ((rac + 1) *
       (rab * (raa ^ 54)⁻¹))) * 1)) 1 (rad * (Rules.L false (Real.exp ((rac + 1) * (rab * (raa ^ 54)⁻¹))) * 1)) wcv)) was) ((@Rules.mul_rules false (rad) wal).1 (endLT (Pack.zeroP wcx) (minusW (start wcw)) 0 (sumW (testLE wcy (plusW wcz) wcd) (sumW (testLT wcy
       (plusW (step wcz)) wci) (testEq (minusW (step wcz)) (aP (plusW (start wcw)) (minusW wcz)) (@Rules.sub_rule (rad) (raf))))) rfl) (@chainSW waH ((rac + 1) * (rab * (raa ^ 54)⁻¹)) wal wcf (@RealTerm.eqGe wal ((rac + 1) * (rab * (raa ^ 54)⁻¹)) wat.2)))
       ((@Rules.nat_rules i).2 wce))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

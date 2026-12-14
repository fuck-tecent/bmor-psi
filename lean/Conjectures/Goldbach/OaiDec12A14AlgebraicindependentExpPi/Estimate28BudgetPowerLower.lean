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
-- Arithmetic certificate for budgetPowerLower. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n



set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_budgetPowerLower
    (i : ℕ)
    (K : ℕ)
    (d : ℕ)
    (hi : 0 < i)
    (hk : 0 < K)
    (z : ℕ)
    (m : ℕ)
 :
    1 ≤ (Real.exp (((rc d) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ i * Real.exp (((rc d) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54))) ^ K := by
  exact (
    let raa := (rc d);
    let rab := (rc z);
    let rac := (rc (m * 2 ^ m));
    let rad := (rc K);
    let rae := (rc i);
    let raf := (rc 0);
    let waa := @Pack.Slots.nil 12;
    let wab := stack (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)))) (stack (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i)) (stack (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) *
       (rac / rab ^ 54)))) waa));
    let wac := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wab;
    let wad := Pack.zeroM wac;
    let wae := step (start wab);
    let waf := @RealTerm.zero;
    let wag := stack (rae) (stack (raf) (stack (rae - raf) waa));
    let wah := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wag;
    let wai := Pack.zeroM wah;
    let waj := step (start wag);
    let wak := @RealTerm.eqGe (raf) waf (@Rules.Scale.zeroLinear (raf) 1 false 1 (@Rules.Scale.nat 0));
    let wal := stack (rad - raf) (stack (rad) (stack (raf) waa));
    let wam := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wal;
    let wan := step (start wal);
    let wao := Pack.zeroM wam;
    let wap := stack (raa) (stack (raa + 1) (stack 1 waa));
    let waq := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wap;
    let war := step (start wap);
    let was := Pack.zeroM waq;
    let wat := (((((@Rules.mul_rules false (raa + 1) (rac / rab ^ 54)).2).2).2).2).1 (@RealTerm.weaken waf (raa + 1) (endLT (Pack.zeroP waq) (minusW war) 0 (sumW (testLE was (plusW (start wap)) ((@Rules.nat_rules d).1)) (sumW (testLT was (plusW (step war))
       @Rules.one_rule) (testRev (aM (minusW (start wap)) (minusW (step war))) (plusW war) (@Rules.add_rule (raa) 1)))) rfl)) ((((((@Rules.mul_rules false (rac) ((rab ^ 54)⁻¹)).2).2).2).2).1 ((@Rules.nat_rules (m * 2 ^ m)).1) (((((@Rules.inv_rules false (rab ^
       54)).2).2).2).1 ((@Rules.powEvenRules (rab) 54 (@Rules.powEven 27)).1)));
    let wau := @Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)));
    let wav := @Monomial.Proof.single (rae);
    let waw := @Monomial.Proof.single (rad);
    let wax := @Monomial.Proof.single wau;
    let way := @Monomial.Proof.left (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1);
    let waz := @Monomial.Proof.takeL (rad) 1 (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1) (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1) way;
    let waA := @Rules.exp_false ((raa + 1) * (rac / rab ^ 54));
    let waB := @Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i);
    let waC := @Monomial.Proof.rfl' (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i));
    let waD := (@Rules.pow_rules false (Real.exp ((raa + 1) * (rac / rab ^ 54))) i).2;
    let waE := @Rules.L false ((Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54))) ^ K);
    let waF := (@Rules.pow_rules false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54))) K).2;
    let waG := @Rules.L false 1;
    let waH := @Rules.mul_rules false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i) (Real.exp ((raa + 1) * (rac / rab ^ 54)));
    let waI := waH.1 (waD.1 waA.1) waA.1;
    Classical.byContradiction (fun hB341 => endW (sumW (sumW (testLE wad (plusW wae) (@chainWW waf (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))))) (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i)) (@chainWW waf (rae *
       rad * ((raa + 1) * (rac / rab ^ 54))) (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))))) ((((((@Rules.mul_rules false (rae * rad) ((raa + 1) * (rac / rab ^ 54))).2).2).2).2).1 (@RealTerm.weaken waf (rae * rad) ((@Rules.mul_rules
       false (rae) (rad)).1 (endLT (Pack.zeroP wah) (minusW (start wag)) 0 (sumW (testLE wai (plusW waj) wak) (sumW (testLT wai (plusW (step waj)) (@Monomial.Proof.grew (raf) (rae) ((@Asym.natLt 0 i hi).1))) (testEq (minusW (step waj)) (aP (plusW (start wag))
       (minusW waj)) (@Rules.sub_rule (rae) (raf))))) rfl) (endLT (Pack.zeroP wam) (minusW wan) 0 (sumW (testLE wao (plusW (step wan)) wak) (sumW (testLT wao (plusW (start wal)) (@Monomial.Proof.grew (raf) (rad) ((@Asym.natLt 0 K hk).1))) (testEq (minusW
       (start wal)) (aP (plusW wan) (minusW (step wan))) (@Rules.sub_rule (rad) (raf))))) rfl))) wat) (@RealTerm.eqGe (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))))) (rae * rad * ((raa + 1) * (rac / rab ^ 54))) (@Monomial.Proof.dist
       (rae * rad) wau ((raa + 1) * (rac / rab ^ 54)) (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))))) (rae * rad * ((raa + 1) * (rac / rab ^ 54))) (@Monomial.Proof.join (rae * rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^
       54)))) (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))))) (rae * (rad * (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1))) (@Monomial.Proof.merge (rae * rad) wau (rae * (rad * 1)) (Rules.L false (Real.exp ((raa + 1) *
       (rac / rab ^ 54))) * 1) (rae * (rad * (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1))) (@Monomial.Proof.merge (rae) (rad) (rae * 1) (rad * 1) (rae * (rad * 1)) wav waw (@Monomial.Proof.takeL (rae) 1 (rad * 1) (rad * 1)
       (@Monomial.Proof.left (rad * 1)))) wax (@Monomial.Proof.takeL (rae) (rad * 1) (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1) (rad * (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1)) waz)) (@Monomial.Proof.merge (rad) (rae *
       Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)))) (rad * 1) (rae * (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1)) (rae * (rad * (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1))) waw (@Monomial.Proof.merge (rae) wau
       (rae * 1) (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1) (rae * (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1)) wav wax (@Monomial.Proof.takeL (rae) 1 (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1) (Rules.L
       false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1) way)) (@Monomial.Proof.takeR (rae) (rad * 1) (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1) (rad * (Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))) * 1)) waz)))
       (@Monomial.Proof.rfl' (rae * rad * ((raa + 1) * (rac / rab ^ 54)))) waA.2))) (@RealTerm.eqGe (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i)) (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)))))
       (@Monomial.Proof.dist (rad) waB (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)))) (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i)) (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))))) waC
       (@Monomial.Proof.rfl' (rad * (rae * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)))))) waD.2.1)))) (testLE wad (plusW (start wab)) ((((((@Rules.mul_rules false (rad) wau).2).2).2).2).1 ((@Rules.nat_rules K).1) (@chainWW waf ((raa + 1) * (rac /
       rab ^ 54)) wau wat (@RealTerm.eqGe wau ((raa + 1) * (rac / rab ^ 54)) waA.2))))) (sumW (testLT (minusW (step wae)) (Pack.zeroP wac) (@chainWS (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54))))
       waE waf (@RealTerm.eqGe waE (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54)))) waF.2.1) (@chainSW waE waG waf (@liftLt false ((Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) *
       (rac / rab ^ 54))) ^ K) 1 (@Asym.realNLe 1 ((Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54))) ^ K) hB341) (waF.1 waI)) (@RealTerm.eqLe waG waf (@Rules.log_one_rule false))))) (testRev (aM (minusW wae) (minusW (start
       wab))) (plusW (step wae)) ( (fun hB335 => @Monomial.Proof.dist (rad) (@Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54)))) (@RealTerm.add waB wau) (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab
       ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54)))) (@RealTerm.add (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i)) (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54))))) (@Monomial.Proof.rfl' (rad * Rules.L false
       (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i * Real.exp ((raa + 1) * (rac / rab ^ 54))))) (@Monomial.Proof.add (rad) waB wau (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)) ^ i)) (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^
       54)))) waC (@Monomial.Proof.rfl' (rad * Rules.L false (Real.exp ((raa + 1) * (rac / rab ^ 54)))))) (waH.2.2.2.2.2.2.2.2.2.2.1 hB335)) waI)))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

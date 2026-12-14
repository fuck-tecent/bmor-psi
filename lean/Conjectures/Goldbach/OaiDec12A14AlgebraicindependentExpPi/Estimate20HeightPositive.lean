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
-- Arithmetic certificate for heightPositive. The evt hypotheses come from Asym.natTop.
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
theorem bound_heightPositive
    (z : ℕ)
    (m : ℕ)
    (evt162 : Asym.Wide true (@Asym.costOf 1048576 1) 3 (rc z)) :
    0 < z ^ 44 * 2 ^ m := by
  exact (
    let count7 : ℕ := z ^ 44 * 2 ^ m;
    let raa := (rc (2 ^ m));
    let rab := (rc (z ^ 44));
    let rac := (rc z);
    let waa := stack (raa * rac ^ 44) (@Pack.Slots.nil 4);
    let wab := Pack.Env.mk 4 (Pack.up 4 1) waa;
    let wac := @RealTerm.zero;
    let wad := @Monomial.Proof.single (raa);
    let wae := @Monomial.Proof.single (rab);
    let waf := @Asym.costOf 1048576 1;
    let wag := stack waf (stack 1 (@Pack.Slots.nil 4194308));
    let wah := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wag;
    let wai := step (start wag);
    Classical.byContradiction (fun hB171 => endW (sumW (testLE (minusW (start waa)) (Pack.zeroP wab) (@chainWW (raa * rac ^ 44) (rab * raa) wac (@RealTerm.eqGe (rab * raa) (raa * rac ^ 44) (@Monomial.Proof.dist (raa) (rab) (rac ^ 44) (rab * raa) (raa * rac ^
       44) (@Monomial.Proof.join (raa * rab) (rab * raa) (rab * (raa * 1)) (@Monomial.Proof.merge (raa) (rab) (raa * 1) (rab * 1) (rab * (raa * 1)) wad wae (@Monomial.Proof.takeR (rab) (raa * 1) 1 (raa * 1) (@Monomial.Proof.right (raa * 1))))
       (@Monomial.Proof.merge (rab) (raa) (rab * 1) (raa * 1) (rab * (raa * 1)) wae wad (@Monomial.Proof.takeL (rab) 1 (raa * 1) (raa * 1) (@Monomial.Proof.left (raa * 1))))) (@Monomial.Proof.rfl' (raa * rac ^ 44)) (@Rules.nat_pow z 44))) (@chainWW (rab * raa)
       ((rc count7)) wac (@RealTerm.eqGe ((rc count7)) (rab * raa) (@Rules.nat_mul (z ^ 44) (2 ^ m))) (@chainWW ((rc count7)) ((rc 0)) wac (@Asym.natNLt 0 count7 hB171) (@RealTerm.eqLe ((rc 0)) wac (@Rules.Scale.zeroLinear ((rc 0)) 1 false 1 (@Rules.Scale.nat
       0))))))) (testLT (Pack.zeroM wab) (plusW (start waa)) ((@Rules.mul_rules true (raa) (rac ^ 44)).1 (@chainSW wac ((rc 2) ^ m) (raa) ((@Rules.npowTwo ((rc 2)) m (Eq.refl (rc 2))).1) (@RealTerm.eqGe (raa) ((rc 2) ^ m) (@Rules.nat_pow 2 m)))
       (((@Rules.npowLit true (rac) 44 rfl).2).1 (@chainWS wac waf (rac) (@RealTerm.weaken wac waf (endLT (Pack.zeroP wah) (minusW (start wag)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wah) (plusW wai) @Rules.one_rule)) (testLE (sM 1048576 (minusW wai))
       (plusW (start wag)) ((@Asym.costSpecs waf 1048576 1 (@RealTerm.reflex waf)).1))) rfl)) (@Asym.wideHead true waf 3 (rac) (id evt162))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

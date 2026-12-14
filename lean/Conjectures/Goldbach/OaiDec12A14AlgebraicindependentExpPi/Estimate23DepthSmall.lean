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
-- Arithmetic certificate for depthSmall. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 56668433823507643839294400

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_depthSmall
    (c : ℝ)
    (hc : 0 < c)
    (z : ℕ)
    (evt295 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (-c))))) 3 (rc z)) :
    Real.exp (-c * (rc (z ^ 40))) ≤ 1 / 2 := by
  exact (
    let raa := (rc (z ^ 40));
    let rab := (rc z);
    let waa := @Rules.L false (-c);
    let wab := @Rules.L false (rab);
    let wac := @Rules.L false wab;
    let wad := @Rules.L false wac;
    let wae := @Asym.costOf 1048576 1;
    let waf := @Asym.costOf 1048576 2;
    let wag := @Asym.costOf 1048576 waa;
    let wah := @Asym.envelope waf wag;
    let wai := @Asym.envelope wae wah;
    let waj := stack (@Rules.L false (1 * 2⁻¹)) (stack (@Rules.L false (c * rab ^ 40)) (stack (@Rules.L false (raa * c)) (stack (raa * c) (stack (@Rules.L false (rab ^ 40)) (stack (@Rules.L false c) (stack waa (stack (-c * raa) (stack (@Rules.L false (Real.exp
       (-c * raa))) (stack wad (stack wac (stack wab (stack wai (stack (@Rules.L false 2) (stack 2 (stack (@Rules.Scale.K false 2 1) (stack 1 (stack (@Rules.Scale.K false 1 2) (@Pack.Slots.nil kQ0))))))))))))))))));
    let wak := step (start waj);
    let wal := step (step wak);
    let wam := step (step wal);
    let wan := step (step wam);
    let wao := step (step wan);
    let wap := step (step wao);
    let waq := step (step wap);
    let war := step (step waq);
    let was := plusW (step war);
    let wat := @Rules.one_rule;
    let wau := @Asym.wideTail false wai 2 (rab) (id evt295);
    let wav := @Asym.wideTail false wai 1 wab wau;
    let waw := @Rules.Scale.nat 2;
    let wax := (@Rules.npowLit false (rab) 40 rfl).2;
    let way := @Monomial.Proof.single (raa);
    let waz := @Monomial.Proof.single (-c);
    let waA := @Monomial.Proof.right (raa * 1);
    let waB := @Monomial.Proof.left (raa * 1);
    let waC := @Monomial.Proof.single c;
    let waD := step (step war);
    let waE := @Rules.Scale.mul 1 (2⁻¹) false 1 1 false 1 2 @Rules.Scale.one (@Rules.Scale.inv 2 false 2 1 waw);
    let waF := plusW (step wap);
    let waG := @RealTerm.reflex wai;
    let waH := @Asym.envelopeRight wai wae wah waG;
    let waI := stack (1 * 2⁻¹) (stack 1 (@Pack.Slots.nil 12));
    let waJ := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waI;
    let waK := step (start waI);
    let waL := sP 1048576 was;
    let waM := @RealTerm.zero;
    let waN := stack wai (stack 1 (@Pack.Slots.nil 4194308));
    let waO := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) waN;
    let waP := step (start waN);
    let waQ := @RealTerm.weaken waM wai (endLT (Pack.zeroP waO) (minusW (start waN)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM waO) (plusW waP) wat)) (testLE (sM 1048576 (minusW waP)) (plusW (start waN)) ((@Asym.costSpecs wai 1048576 1 (@Asym.envelopeLeft wai
       wae wah waG)).1))) rfl);
    let waR := @Rules.mul_rules false c (rab ^ 40);
    Classical.byContradiction (fun hB580 => endW (sumW (sumW (sumW (sumW (mulW 3 (testLT (sM 100 (minusW waq)) (sP 70 was) @Rules.log_two_false.2)) (mulW 9444660907045740399820519 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 1)))))))))))))))))) waj)) was wat))) (sumW (mulW
       4503599627370495999 (testLT (minusW (step wap)) (plusW wao) (@Asym.wideHead false wai 0 wad (@Asym.wideTail false wai 0 wac wav)))) (mulW 4722366482869645187481599 (testRev (sM 2 (minusW (step war))) (plusW (step waq)) (@Rules.Scale.linear 2 1 false 2 0
       waw))))) (sumW (sumW (mulW 399 (testEq (minusW (step wan)) (plusW wan) ((@Rules.exp_false (-c * raa)).2))) (mulW 26214399 (testEq (minusW (step wam)) (plusW wam) (@Rules.L_neg false c)))) (sumW (mulW 26214399 (testRev (sM 40 (minusW wap)) (plusW (step
       wal)) wax.2.1)) (sumW (mulW 399 (testEq (minusW wan) (minusW wal) (@Monomial.Proof.dist (raa) (-c) (@RealTerm.neg c) (-c * raa) (@RealTerm.neg (raa * c)) (@Monomial.Proof.join (raa * -c) (-c * raa) (-c * (raa * 1)) (@Monomial.Proof.merge (raa) (-c) (raa
       * 1) (-c * 1) (-c * (raa * 1)) way waz (@Monomial.Proof.takeR (-c) (raa * 1) 1 (raa * 1) waA)) (@Monomial.Proof.merge (-c) (raa) (-c * 1) (raa * 1) (-c * (raa * 1)) waz way (@Monomial.Proof.takeL (-c) 1 (raa * 1) (raa * 1) waB))) (@Monomial.Proof.neg
       (raa) c (raa * c) (@Monomial.Proof.rfl' (raa * c))) (@Rules.neg_rule c)))) (mulW 26214399 (testRev (minusW wak) (plusW (step wak)) (@Rules.compareEq false (raa * c) (c * rab ^ 40) (@Monomial.Proof.dist c (raa) (rab ^ 40) (raa * c) (c * rab ^ 40)
       (@Monomial.Proof.join (c * raa) (raa * c) (c * (raa * 1)) (@Monomial.Proof.merge c (raa) (c * 1) (raa * 1) (c * (raa * 1)) waC way (@Monomial.Proof.takeL c 1 (raa * 1) (raa * 1) waB)) (@Monomial.Proof.merge (raa) c (raa * 1) (c * 1) (c * (raa * 1)) way
       waC (@Monomial.Proof.takeR c (raa * 1) 1 (raa * 1) waA))) (@Monomial.Proof.rfl' (c * rab ^ 40)) (@Rules.nat_pow z 40))))))))) (sumW (sumW (sumW (mulW 399 (testRev (minusW waD) (plusW (start waj)) (@Rules.Scale.liftUnit false (1 * 2⁻¹) false 1 2 waE)))
       (mulW 399 (testRev (nM (plusW war)) (plusW waD) (@Rules.Scale.Kinv false 2)))) (sumW (mulW 399 (testEq (minusW war) (plusW waq) (@Rules.Scale.K2 false))) (sumW (mulW 4503599627370495974 (testLE (sM 1048576 (minusW (step waq))) waF ((@Asym.costSpecs wai
       1048576 2 (@Asym.envelopeLeft wai waf wag waH)).1))) (mulW 24 (testLE (sM 1048576 (nM (plusW (step wam)))) waF ((@Asym.costSpecs wai 1048576 waa (@Asym.envelopeRight wai waf wag waH)).2)))))) (sumW (sumW (mulW 399 (testLT (minusW (start waj)) (plusW
       (step wan)) (@liftLt false (1 * 2⁻¹) (Real.exp (-c * raa)) (@Asym.realNLe (Real.exp (-c * raa)) (1 / 2) hB580) (endLT (Pack.zeroP waJ) (minusW (start waI)) 1 (sumW (testLT (Pack.zeroM waJ) (plusW waK) wat) (testRev (minusW waK) (sP 2 (plusW (start
       waI))) (@Rules.Scale.linear (1 * 2⁻¹) 1 false 1 1 waE))) rfl)))) (mulW 1048575999 (testLT (sM 65536 (minusW (step wao))) (aP (plusW wap) waL) (((@Rules.log_rules false wab).2).1 (@RealTerm.weaken waM wab (@chainWS waM wai wab waQ (@Asym.wideHead false
       wai 2 wab wau))))))) (sumW (mulW 68719476735999 (testLT (sM 65536 (minusW wao)) (aP (plusW (step wao)) waL) (((@Rules.log_rules false wac).2).1 (@RealTerm.weaken waM wac (@chainWS waM wai wac waQ (@Asym.wideHead false wai 1 wac wav)))))) (sumW (mulW
       26214399 (testRev (aM (minusW wam) (minusW (step wal))) (plusW wak) (waR.2.2.2.2.2.2.2.2.2.2.1 (waR.1 hc (wax.1 (@chainWS waM wai (rab) waQ (@Asym.wideHead false wai 3 (rab) (id evt295)))))))) (mulW 399 (testLT (sM 65536 (minusW (step wak))) (aP (plusW
       wal) waL) (((@Rules.log_rules false (raa * c)).2).1 ((((((@Rules.mul_rules false (raa) c).2).2).2).2).1 ((@Rules.nat_rules (z ^ 40)).1) (@RealTerm.weaken waM c hc)))))))))) rfl))

end
end OAI.NumberTheory.Transcendence.Exponential.ME

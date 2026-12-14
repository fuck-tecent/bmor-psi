import Conjectures.Erdos.Ms19VojtaProductCount.BasePowers
import Conjectures.Erdos.Ms19VojtaProductCount.JetAgreement
import Conjectures.Erdos.Ms19VojtaProductCount.TargetSplitting
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities10

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Gluing Correction

open OAI.Linear.GluingCorrection

open OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

variable (p) in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def input (i : Option a.ι) : MvPolynomial a.Axis (W p a.s (ZMod p)) :=
  MvPolynomial.map (Int.castRingHom _) (a.code i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def pull : (WP (Option a.ι) a.s (ZMod p)) →ₐ[ZMod p] (WP a.Axis a.s (ZMod p)) :=
  waeval (fun i => expandW (a.input p i))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma eval_input (x : a.Axis → ℤ) (i) :
    eval (center p a.s x) (a.input p i) = center p a.s (a.decode x) i := by
  unfold center input decode
  simpa only [Function.comp_def, Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p a.s (ZMod p))) x (a.code i)).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma eval_pull (x : a.Axis → ℤ) (f : (WP (Option a.ι) a.s (ZMod p))) :
    waeval (center p a.s x) (a.pull f) = waeval (center p a.s (a.decode x)) f := by
  simp only [pull, algHom_waeval, map_waeval_expandW_self, eval_input]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma jet_pull (x : a.Axis → ℤ) {f g : (WP (Option a.ι) a.s (ZMod p))} {d : ℝ}
    (h : Jet (center p a.s (a.decode x)) d f g) :
    Jet (center p a.s x) d (a.pull f) (a.pull g) := by
  apply Jet.expandW
  simpa only [eval_input] using h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma pull_base (i) :
    a.pull (basePower p a.s i) = (aeval (fun j => X (j, 0)) (a.code i)) ^ (lastWeight p a.s) := by
  rw [basePower, map_pow, pull, waeval_X, ← W.base_apply, base_expandW, input, MvPolynomial.map_map,
    rename_eq_aeval, Subsingleton.elim (W.base.comp _) (algebraMap ℤ (ZMod p)),
    aeval_map_algebraMap]
  rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma pull_large :
    a.pull (basePower p a.s none ^ a.L * (basePower p a.s (some a.d))) = (basePower p a.s (ι := a.Axis) none) ^ a.L * a.pull (basePower p a.s (some a.d)) := by
  rw [map_mul, map_pow, pull_base, code, Option.elim_none, aeval_X]
  rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma pull_mult :
    (aeval (fun j => X (j, 0)) a.mult) ^ (lastWeight p a.s) = a.pull (basePower p a.s none ^ a.L * (basePower p a.s (some a.d))) := by
  rw [pull_large, pull_base, mult, map_mul, map_pow, aeval_X, mul_pow, pow_right_comm]
  rfl

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma cost {r : ℝ} (h : Deg (scaledWt p a.size) (r * (lastWeight p a.s)) f) :
    DegreeEnergyBounds (K * r + B) (B ^ 3 / 2) (a.pull f) := by
  constructor
  · let w := fun i => K * a.size i + 1
    have eq : scaledWt p (s := a.s) w = K • scaledWt p a.size + wt p := by
      funext
      simp [w, scaledWt, add_mul, mul_assoc]
    have hs : Deg (scaledWt p w) ((K * r + B) * (lastWeight p a.s)) f := by
      rw [eq, add_mul, mul_assoc]
      exact (h.scaled g.Kpos.le).add_weight hf
    exact hs.waeval_scaled fun i =>
      (((Deg.total _).mono (a.degree_code g i)).map _).expandW
  · refine (hf.to_energy.mono ?_).waeval_energy fun _ => WEnergy.expandW _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (let wLP0 : ℕ := a.s; let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := (wLP1 - 1); let wLP3 : ℝ := (wLP2 * B); let wLP4 : ℝ := (B ^ 3); let wLP5 : ℝ := (wLP4 / 2); (@Classical.byContradiction (wLP3 ≤ wLP5) (fun (hLP6 : (¬wLP3 ≤ wLP5)) => let vLP7 := @Rules.L true wLP1; let vLP8 := @Rules.L true B; let vLP9 := @Rules.L true (2); let vLP10 := @Rules.L true wLP4; let wLP11 : ℝ := (10 ^ 10); let vLP12 := @Rules.L true wLP11; let vLP13 := @Rules.Scale.K true 10000000000 1; let vLP14 := @Rules.Scale.K true 2 1; let vLP15 := @Rules.Scale.K true 9765625 1; let vLP16 := @Rules.Scale.K true 1 2; let vLP17 := @Rules.Scale.K true 5 1; let wLP18 : ℝ := ((2)⁻¹); let wLP19 : ℝ := (wLP4 * wLP18); let vLP20 := @Rules.L true wLP19; let vLP21 := @Rules.L true wLP3; let vLP22 := @Rules.L true wLP2; let wLP23 : ℝ := (B * wLP1); let vLP24 := @chainWW (0 : ℝ) wLP1 B ((Transcendence.Arith.Scl.Rules.nat_rules wLP0).1) a.hs'; let vLP25 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP26 := linearBound65085994082540919 wLP11 Rules.one_rule (@Rules.Scale.linear wLP11 (1) false 10000000000 0 vLP25); let vLP27 := @chainSW (0 : ℝ) wLP11 B lLP26 g.hB; let vLP28 := ((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.1) vLP27; have lLP29 := linearBound2526176192146890826 wLP19 wLP4 vLP28 (@Rules.Scale.linear wLP19 wLP4 false 1 1 (@Rules.Scale.right wLP4 wLP18 false 1 2 (@Rules.Scale.inv (2) false 2 1 (@Rules.Scale.nat 2)))); let vLP30 := @Asym.realNLe wLP3 wLP5 hLP6; let vLP31 := @chainWS (0 : ℝ) wLP19 wLP3 (@RealTerm.weaken (0 : ℝ) wLP19 lLP29) vLP30; let wLP32 : ℝ := (B * wLP2); let wLP33 : ℝ := (wLP2 * 1); let wLP34 : ℝ := (B * wLP33); let wLP35 : ℝ := (B * 1); let vLP36 := @Monomial.Proof.single B; let vLP37 := @Monomial.Proof.single wLP2; let vLP38 := @Rules.sub_rule wLP1 (1); have lLP39 := linearBound14804004244595793938 wLP23 B wLP3 vLP27 (@RealTerm.weaken (0 : ℝ) wLP3 vLP31) (@Monomial.Proof.dist B wLP2 (wLP1 + (-(1))) wLP3 (wLP23 + (-B)) (@Monomial.Proof.join wLP32 wLP3 wLP34 (@Monomial.Proof.merge B wLP2 wLP35 wLP33 wLP34 vLP36 vLP37 (@Monomial.Proof.takeL B (1) wLP33 wLP33 (@Monomial.Proof.left wLP33))) (@Monomial.Proof.merge wLP2 B wLP33 wLP35 wLP34 vLP37 vLP36 (@Monomial.Proof.takeR B wLP33 (1) wLP33 (@Monomial.Proof.right wLP33)))) (@Monomial.Proof.add B wLP1 (-(1)) wLP23 (-B) (@Monomial.Proof.rfl' wLP23) (@Monomial.Proof.neg B (1) B (@Monomial.Proof.join wLP35 B wLP35 (@Monomial.Proof.merge B (1) wLP35 (1) wLP35 vLP36 (@Monomial.Proof.rfl' (1)) (@Monomial.Proof.right wLP35)) vLP36))) vLP38); let vLP40 := @RealTerm.le wLP2 (0 : ℝ); have lLP41 := linearBound9193211819757123052 Rules.one_rule; have lLP42 := linearBound850954296105024931 wLP2 wLP1 vLP38 lLP41; have lLP43 := linearBound5108418946177304603 vLP7 vLP8 vLP9 vLP10 vLP12 vLP13 vLP14 vLP15 vLP16 vLP17 vLP20 vLP21 vLP22 (@liftLe true wLP1 B a.hs' (@RealTerm.notLe wLP1 (0 : ℝ) (@revLe (@RealTerm.le wLP1 (0 : ℝ)) wLP23 (0 : ℝ) (((Transcendence.Arith.Scl.Rules.mul_rules true B wLP1).2.2.2.2.2.1) vLP24) lLP39))) Rules.one_rule (@Rules.Scale.linear vLP9 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP11 false 10000000000 1 vLP25) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.Kinv true 2) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP11 B g.hB lLP26) (((Transcendence.Arith.Scl.Rules.Scale.lift true wLP19 wLP4 false 1 2 (Transcendence.Arith.Scl.Rules.Scale.right wLP4 wLP18 false 1 2 (Transcendence.Arith.Scl.Rules.Scale.inv (2) false 2 1 (Transcendence.Arith.Scl.Rules.Scale.nat 2))) (Eq.refl true)).1) vLP28) (@liftLt true wLP19 wLP3 vLP30 lLP29) (((Transcendence.Arith.Scl.Rules.mul_rules true wLP2 B).2.2.2.2.2.2.2.2.2.2.1) vLP31) (@Rules.compareLe true false false 0 0 wLP2 wLP1 (@RealTerm.notLe wLP2 (0 : ℝ) (@revLe vLP40 wLP3 (0 : ℝ) (@skipGuard vLP40 (@RealTerm.le (0 : ℝ) B) (@RealTerm.le wLP3 (0 : ℝ)) ((Transcendence.Arith.Scl.Rules.mul_rules true wLP2 B).2.2.2.2.2.2.1) vLP24) vLP31)) lLP42); lLP43)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma rough : DegreeEnergyBounds ((B ^ 3 * K) / 2) (B ^ 3 / 2) (a.pull f) := by
  have h : Deg (scaledWt p a.size) (B ^ 2 * (lastWeight p a.s)) f := by
    rw [sq, mul_assoc]
    exact (hf.scaled g.Bpos.le).mono_weight fun i =>
      mul_le_mul_of_nonneg_right (a.size_le g _) (wt_nonneg p i)
  exact (a.cost g hf h).mono (by exact (let wLP0 : ℝ := (B ^ 2); let wLP1 : ℝ := (K * wLP0); let wLP2 : ℝ := (wLP1 + B); let wLP3 : ℝ := (B ^ 3); let wLP4 : ℝ := (wLP3 * K); let wLP5 : ℝ := (wLP4 / 2); (@Classical.byContradiction (wLP2 ≤ wLP5) (fun (hLP6 : (¬wLP2 ≤ wLP5)) => let vLP7 := @Rules.L true (2); let vLP8 := @Rules.Scale.K true 5 1; let vLP9 := @Rules.L true (1); let vLP10 := @Rules.L true wLP0; let vLP11 := @Rules.L true B; let wLP12 : ℝ := (10 ^ 10); let vLP13 := @Rules.L true wLP12; let vLP14 := @Rules.Scale.K true 10000000000 1; let vLP15 := @Rules.Scale.K true 2 1; let vLP16 := @Rules.Scale.K true 9765625 1; let vLP17 := @Rules.L true K; let vLP18 := @Rules.L true wLP1; let vLP19 := @Rules.Scale.linear vLP7 (1) false 1 0 Rules.Scale.logTwo; let vLP20 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP21 := @Rules.Scale.liftUnit true wLP12 false 10000000000 1 vLP20; let vLP22 := @Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); let vLP23 := @Rules.Scale.K2 true; let vLP24 := @Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true); have lLP25 := linearBound65085994082540919 wLP12 Rules.one_rule (@Rules.Scale.linear wLP12 (1) false 10000000000 0 vLP20); let vLP26 := @liftLe true wLP12 B g.hB lLP25; let vLP27 := @chainSW (0 : ℝ) (1) K Rules.one_rule (Scale.oneK g); let vLP28 := @chainSW (0 : ℝ) wLP12 B lLP25 g.hB; let vLP29 := ((Transcendence.Arith.Scl.Rules.mul_rules true K wLP0).1) vLP27 (((Transcendence.Arith.Scl.Rules.npowLit true B (2) (Eq.refl true)).2.1) vLP28); let vLP30 := ((Transcendence.Arith.Scl.Rules.mul_rules true K wLP0).2.2.2.2.2.2.2.2.2.2.1) vLP29; let wLP31 : ℝ := ((2)⁻¹); let wLP32 : ℝ := (wLP4 * wLP31); let vLP33 := @Rules.L true wLP4; let vLP34 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP3 K).1) (((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.1) vLP28) vLP27; let vLP35 := @Rules.L true wLP3; have lLP36 := linearBound13337158297543666714 vLP18 vLP7 vLP33 vLP8 vLP35 vLP11 vLP10 vLP13 vLP14 vLP15 vLP16 vLP17 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule vLP19 ((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true B (2) (Eq.refl true)).2.2.1) vLP21 vLP22 vLP23 vLP24 vLP26 (((Transcendence.Arith.Scl.Rules.mul_rules true wLP3 K).2.2.2.2.2.2.2.2.2.2.1) vLP34) vLP30; have lLP37 := linearBound10749140368869475713 wLP1 B wLP32 wLP2 wLP4 (@Asym.realNLe wLP2 wLP5 hLP6) (@Rules.Scale.linear wLP32 wLP4 false 1 1 (@Rules.Scale.right wLP4 wLP31 false 1 2 (@Rules.Scale.inv (2) false 2 1 (@Rules.Scale.nat 2)))) (@Rules.add_rule wLP1 B) (@RealTerm.notLe wLP4 (4 * wLP1) (@revLe (@RealTerm.le wLP4 (4 * wLP1)) vLP33 (vLP18 + (2 * vLP7)) (@Rules.compareLe true false false 0 2 wLP4 wLP1 vLP34) lLP36)); have lLP38 := linearBound17624953282958625348 vLP7 vLP8 vLP9 vLP10 vLP11 vLP13 vLP14 vLP15 vLP16 vLP17 vLP18 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule (@Rules.log_one_rule true) vLP19 ((Transcendence.Arith.Scl.Rules.npowLit true B (2) (Eq.refl true)).2.2.1) vLP21 vLP22 vLP23 vLP24 vLP26 (@liftLe true (1) K (Scale.oneK g) Rules.one_rule) vLP30 (@Rules.compareLe true false false 0 0 wLP1 B vLP29 lLP37); lLP38)))) le_rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma cost_away : Deg (scaledWt p away) (B ^ 3 / 2 * (lastWeight p a.s)) (a.pull f) := by
  refine (hf.mono ?_).waeval_wt fun i => ((a.away_code i).map _).expandW_scaled
  exact mul_le_mul_of_nonneg_right (by exact (let wLP0 : ℝ := (B ^ 3); let wLP1 : ℝ := (wLP0 / 2); (@Classical.byContradiction (B ≤ wLP1) (fun (hLP2 : (¬B ≤ wLP1)) => let wLP3 : ℝ := ((2)⁻¹); let wLP4 : ℝ := (wLP0 * wLP3); let vLP5 := @Rules.L true wLP4; let vLP6 := @Rules.L true B; let vLP7 := @Rules.L true (2); let vLP8 := @Rules.L true wLP0; let wLP9 : ℝ := (10 ^ 10); let vLP10 := @Rules.L true wLP9; let vLP11 := @Rules.Scale.K true 10000000000 1; let vLP12 := @Rules.Scale.K true 2 1; let vLP13 := @Rules.Scale.K true 9765625 1; let vLP14 := @Rules.Scale.K true 1 2; let vLP15 := @Rules.Scale.K true 5 1; let vLP16 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP17 := linearBound65085994082540919 wLP9 Rules.one_rule (@Rules.Scale.linear wLP9 (1) false 10000000000 0 vLP16); let vLP18 := ((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP9 B lLP17 g.hB); have lLP19 := linearBound2526176192146890826 wLP4 wLP0 vLP18 (@Rules.Scale.linear wLP4 wLP0 false 1 1 (@Rules.Scale.right wLP0 wLP3 false 1 2 (@Rules.Scale.inv (2) false 2 1 (@Rules.Scale.nat 2)))); have lLP20 := linearBound6257371747775231558 vLP5 vLP6 vLP7 vLP8 vLP10 vLP11 vLP12 vLP13 vLP14 vLP15 (@liftLt true wLP4 B (@Asym.realNLe B wLP1 hLP2) lLP19) Rules.one_rule (@Rules.Scale.linear vLP7 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP9 false 10000000000 1 vLP16) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.Kinv true 2) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP9 B g.hB lLP17) (((Transcendence.Arith.Scl.Rules.Scale.lift true wLP4 wLP0 false 1 2 (Transcendence.Arith.Scl.Rules.Scale.right wLP0 wLP3 false 1 2 (Transcendence.Arith.Scl.Rules.Scale.inv (2) false 2 1 (Transcendence.Arith.Scl.Rules.Scale.nat 2))) (Eq.refl true)).1) vLP18); lLP20)))) (Nat.cast_nonneg _)

end

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma room :
    B ^ 3 + (K * (a.T - 1 / B) + B) ≤ ((a.T - 1 / B ^ 3) * K) := by
  have gap : B ^ 3 + B + K / B ^ 3 ≤ K / B := by exact (let wLP0 : ℝ := (B ^ 3); let wLP1 : ℝ := (wLP0 + B); let wLP2 : ℝ := (K / wLP0); let wLP3 : ℝ := (wLP1 + wLP2); let wLP4 : ℝ := (K / B); (@Classical.byContradiction (wLP3 ≤ wLP4) (fun (hLP5 : (¬wLP3 ≤ wLP4)) => let wLP6 : ℝ := B⁻¹; let wLP7 : ℝ := (K * wLP6); let vLP8 := @Rules.L false wLP7; let wLP9 : ℝ := wLP0⁻¹; let wLP10 : ℝ := (K * wLP9); let vLP11 := @Rules.L false wLP10; let vLP12 := @Rules.L false (2); let vLP13 := @Rules.L false wLP6; let vLP14 := @Rules.L false B; let vLP15 := @Rules.L false wLP0; let vLP16 := @Rules.L false wLP9; let wLP17 : ℝ := (10 ^ 10); let vLP18 := @Rules.L false wLP17; let vLP19 := @Rules.Scale.K false 10000000000 1; let vLP20 := @Rules.Scale.K false 2 1; let vLP21 := @Rules.Scale.K false 9765625 1; let vLP22 := @Rules.Scale.K false 5 1; let vLP23 := @Rules.L false K; let wLP24 : ℝ := (Real.exp B); let vLP25 := @chainSW (0 : ℝ) wLP24 K ((Transcendence.Arith.Scl.Rules.exp_false B).1) (Scale.expB g); let vLP26 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP27 := @Rules.Scale.linear wLP17 (1) false 10000000000 0 vLP26; have lLP28 := linearBound65085994082540919 wLP17 Rules.one_rule vLP27; let vLP29 := @chainSW (0 : ℝ) wLP17 B lLP28 g.hB; let vLP30 := ((Transcendence.Arith.Scl.Rules.mul_rules false K wLP6).1) vLP25 (((Transcendence.Arith.Scl.Rules.inv_rules false B).2.1) vLP29); let vLP31 := @Rules.L false wLP24; let vLP32 := ((Transcendence.Arith.Scl.Rules.log_rules false B).2.1) (@RealTerm.weaken (0 : ℝ) B vLP29); let vLP33 := @liftLe false wLP24 K (Scale.expB g) ((Transcendence.Arith.Scl.Rules.exp_false B).1); let vLP34 := ((Transcendence.Arith.Scl.Rules.mul_rules false K wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP30; let vLP35 := @Rules.L false (1); let vLP36 := ((Transcendence.Arith.Scl.Rules.npowLit false B (3) (Eq.refl true)).2.1) vLP29; have lLP37 := linearBound17793059364664089148 vLP12 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP38 := @Rules.Scale.K2 false; have lLP39 := linearBound14098799684080148085 vLP20 vLP12 Transcendence.Arith.Scl.Rules.log_two_false.1 vLP38; have lLP40 := linearBound6497414349204489324 vLP22 vLP12 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); let vLP41 := @Rules.Scale.Kpower false 9765625 10 5 (Eq.refl true); have lLP42 := linearBound1737373841077408677 vLP21 vLP22 lLP40 vLP41; let vLP43 := @Rules.Scale.Kproduct false 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); have lLP44 := linearBound9084418815546127095 vLP19 vLP20 vLP21 lLP39 lLP42 vLP43; let vLP45 := @Rules.Scale.liftUnit false wLP17 false 10000000000 1 vLP26; have lLP46 := linearBound3531707819143201180 vLP18 vLP19 lLP44 vLP45; let vLP47 := @liftLe false wLP17 B g.hB lLP28; have lLP48 := linearBound12693047097452605422 vLP14 vLP18 lLP46 vLP47; have lLP49 := linearBound17171061640992732147 vLP15 vLP14 lLP48 ((Transcendence.Arith.Scl.Rules.npowLit false B (3) (Eq.refl true)).2.2.1); have lLP50 := linearBound10774122376559986004 vLP35 vLP12 vLP15 (@RealTerm.eqLe vLP35 (0 : ℝ) (@Rules.log_one_rule false)) lLP37 lLP49 Rules.one_rule; have lLP51 := linearBound4956314328578557942 vLP15 vLP12 vLP8 vLP14 B wLP17 vLP31 vLP13 vLP23 vLP32 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 g.hB vLP27 ((Transcendence.Arith.Scl.Rules.exp_false B).2) ((Transcendence.Arith.Scl.Rules.inv_rules false B).1) ((Transcendence.Arith.Scl.Rules.npowLit false B (3) (Eq.refl true)).2.2.1) vLP33 vLP34; have lLP52 := linearBound9145415437100028932 wLP7 wLP10 vLP14 B wLP3 vLP31 wLP1 vLP13 wLP0 vLP23 vLP8 vLP32 Rules.one_rule (@Asym.realNLe wLP3 wLP4 hLP5) ((Transcendence.Arith.Scl.Rules.exp_false B).2) (@Rules.add_rule wLP1 wLP2) ((Transcendence.Arith.Scl.Rules.inv_rules false B).1) (@Rules.add_rule wLP0 B) vLP33 vLP34 (((Transcendence.Arith.Scl.Rules.log_rules false wLP7).2.1) (@RealTerm.weaken (0 : ℝ) wLP7 vLP30)) (@RealTerm.notLe wLP0 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP0 (18446744073709551616 * (1))) vLP15 (vLP35 + (64 * vLP12)) (@Rules.compareLe false false false 0 64 wLP0 (1) vLP36) lLP50)) (@RealTerm.notLe wLP7 (4 * wLP0) (@revLe (@RealTerm.le wLP7 (4 * wLP0)) vLP8 (vLP15 + (2 * vLP12)) (@Rules.compareLe false false false 0 2 wLP7 wLP0 vLP30) lLP51)); have lLP53 := linearBound9604492826888601905 vLP8 vLP11 vLP12 vLP13 vLP14 vLP15 vLP16 vLP18 vLP19 vLP20 vLP21 vLP22 vLP23 (@Rules.compareLe false false false 0 2 wLP7 wLP10 vLP30 lLP52) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.inv_rules false B).1) ((Transcendence.Arith.Scl.Rules.npowLit false B (3) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP0).1) vLP45 vLP43 vLP38 vLP41 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) vLP47 vLP34 (((Transcendence.Arith.Scl.Rules.mul_rules false K wLP9).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false K wLP9).1) vLP25 (((Transcendence.Arith.Scl.Rules.inv_rules false wLP0).2.1) vLP36))); lLP53)))
  linear_combination gap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma term {x₀ : a.Axis → ℤ} (hx₀ : (x₀ none : ZMod p) ≠ 0)
    {M Y Z : (WP (Option a.ι) a.s (ZMod p))} (hM : Deg (wt p) (B * (lastWeight p a.s)) M) (hY : Deg (wt p) (B * (lastWeight p a.s)) Y)
    (hZ : Deg (wt p) (B * (lastWeight p a.s)) Z)
    (hy : Deg (scaledWt p a.size) ((a.size (some a.d) - 1 / B) * (lastWeight p a.s)) Y) :
    ∃ c d : (WP a.Axis a.s (ZMod p)), DegreeEnergyBounds ((a.T - 1 / B ^ 3) * K) (B ^ 3) c ∧ DegreeEnergyBounds (B ^ 3 * K) (B ^ 3) d ∧
      waeval (center p a.s x₀) c = 0 ∧
      ∀ x : a.Axis → ℤ,
        Jet (center p a.s (a.decode x)) ((lastWeight p a.s) / 2) Y ((basePower p a.s (some a.d)) * Z) →
        Jet (center p a.s x) ((lastWeight p a.s) / 2) (a.pull (M * Y) - c) (a.pull (basePower p a.s none ^ a.L * (basePower p a.s (some a.d))) * d) := by
  have hb := g.Bpos
  have hk := g.Kpos
  obtain ⟨r, q, hr, hq, zero, mq⟩ := (a.rough g hM).split
    (a.cost_away g hM) (by positivity) (by positivity) a.L hx₀
  refine ⟨r * a.pull Y, q * a.pull Z, ?_, ?_, by rw [map_mul, zero, zero_mul], ?_⟩
  · refine (hr.mul (a.cost g hY hy)).mono ?_ (add_halves _).le
    rw [add_halves]

    linear_combination a.size_L g + a.room g
  · exact (hq.mul (a.rough g hZ)).mono (add_halves _).le (add_halves _).le
  · intro x h
    rw [map_mul, mq, add_mul, add_sub_cancel_left, pull_large,
      mul_mul_mul_comm _ (a.pull (basePower p a.s (some a.d))), ← map_mul (a.pull) (basePower p a.s (some a.d))]
    exact (a.jet_pull x h).mul_left _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma correct {x₀ : a.Axis → ℤ} (hx : a.decode x₀ = a.z₀)
    (ne : (x₀ none : ZMod p) ≠ 0) (F : Finset (a.Axis → ℤ))
    (discrepancy : HasDiscrepancy p a.s B a.T H a.d a.L a.z₀ (F.image a.decode)) :
    ∃ f u : (WP a.Axis a.s (ZMod p)), Obstruction.HasAgreement (B ^ 3) a.T K a.mult x₀ F f u := by
  obtain ⟨I, fin, V, W', M, Y, Z, hV, hW, hM, hY, hZ, v, y, nv, jet⟩ := discrepancy
  choose c d hc hd zero terms using fun i =>
    a.term g ne (hM i) (hY i) (hZ i) (y i)
  let f := a.pull V - ∑ i, c i
  let u := a.pull W' + ∑ i, d i

  have hb := g.Bpos
  have hk := g.Kpos
  have he : B ^ 3 / 2 ≤ B ^ 3 := half_le_self (by positivity)
  have hf : DegreeEnergyBounds ((a.T - 1 / B ^ 3) * K) (B ^ 3) f := by
    refine ((a.cost g hV v).mono ?_ he).sub (DegreeEnergyBounds.sum hc)
    exact (le_add_of_nonneg_left (by positivity)).trans (a.room g)
  have hu : DegreeEnergyBounds (B ^ 3 * K) (B ^ 3) u :=
    ((a.rough g hW).mono (half_le_self (by positivity)) he).add (DegreeEnergyBounds.sum hd)
  refine ⟨f, u, hf.deg, hf.en, hu.deg, hu.en, ?_, ?_⟩
  ·
    change waeval (center p a.s x₀) f ≠ 0
    simpa only [f, map_sub, map_sum, zero, Finset.sum_const_zero, sub_zero,
      eval_pull, hx] using nv
  ·
    intro x hxF
    obtain ⟨hv, hy⟩ := jet _ (Finset.mem_image_of_mem _ hxF)
    refine ((a.jet_pull x hv).sub (Jet.refl _)).trans ?_
    unfold u
    rw [show p ^ (a.s - 1) = (lastWeight p a.s) from rfl, pull_mult, map_add, map_mul, map_sum, add_sub_assoc, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    exact (Jet.refl _).add (Jet.sum fun i _ => terms i x (hy i))

end Augmented

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem nonempty_jetAgreement (g : Scale B K H) (a : Augmented B K H) : Nonempty Obstruction.JetAgreement := by
  obtain ⟨x, hx, small⟩ := a.target g
  have val := a.value_mult hx
  have one := g.oneB.trans g.cube
  refine ⟨{
    C := B ^ 3
    d := a.T
    K := K
    H := H
    hC := g.hB.trans g.cube
    hd := (div_le_one_of_le₀ one (zero_le_one.trans one)).trans a.hT
    hd' := a.hT'.trans g.cube
    hK := g.hK
    hH := g.hH
    s := a.s
    hs := a.hs
    hs' := a.hs'.trans g.cube
    σ := a.Axis
    card := a.card_axis g
    label := a.label ∘ a.decode
    z₀ := x
    good := show a.label (a.decode x) from hx.symm ▸ a.good
    small := small
    e := a.e
    e_ne := a.e_ne
    e_le := a.e_le.trans (Real.exp_monotone (mul_le_mul_of_nonneg_right g.cube g.Hpos.le))
    lift := a.lift_digits g hx
    m₀ := a.mult
    degree := a.degree_mult g
    norm := a.norm_mult g
    value := by rw [val, Real.log_exp]
    nonvanishing := ?_
    agree := ?_
  }⟩
  · exact_mod_cast (abs_pos.mp (val.symm ▸ Real.exp_pos _))
  · intro F hF
    have good : ∀ z ∈ F.image a.decode, a.label z := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact hF w hw
    have ne : x none ≠ 0 := by
      rw [← a.decode_none x, hx]
      exact_mod_cast a.base_pos.ne'
    refine ((a.jets _ good).and_eventually (eventually_cast_ne ne)).mono ?_
    rintro p ⟨⟨inst, discrepancy⟩, hp⟩
    exact ⟨inst, a.correct g hx hp F discrepancy⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

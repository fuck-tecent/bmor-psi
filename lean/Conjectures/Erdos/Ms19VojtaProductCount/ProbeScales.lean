import Conjectures.Erdos.Ms19VojtaProductCount.JetAgreement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities3

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Probe Scales

open OAI.Linear.ProbeScales

open OAI.NumberTheory.Transcendence.Arith.Scl

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def R : ℝ := exp (exp g.K)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def Q : ℕ := 2 ^ ⌈g.R⌉₊

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma Q_pos : 0 < g.Q := by unfold Q; positivity

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def scale : OAI.NumberTheory.ABC.Scale where
  S := g.C ^ 4
  hS := by exact (let wLP0 : ℝ := (10 ^ 10); let wLP1 : ℝ := g.C; let wLP2 : ℝ := (wLP1 ^ 4); (@Classical.byContradiction (wLP0 ≤ wLP2) (fun (hLP3 : (¬wLP0 ≤ wLP2)) => let vLP4 := @Rules.L true wLP1; let vLP5 := @Rules.L true wLP2; let vLP6 := @Rules.L true wLP0; let vLP7 := @Rules.Scale.K true 10000000000 1; let vLP8 := @Rules.Scale.K true 2 1; let vLP9 := @Rules.Scale.K true 9765625 1; let vLP10 := @Rules.L true (2); let vLP11 := @Rules.Scale.linear vLP10 (1) false 1 0 Rules.Scale.logTwo; let vLP12 := @RealTerm.eqGe vLP10 (1) vLP11; let vLP13 := @Rules.Scale.K2 true; let vLP14 := @Rules.Scale.K true 5 1; have lLP15 := linearBound15981870790374341977 vLP14 vLP10 vLP12 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); let vLP16 := @Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true); have lLP17 := linearBound7323668552080256655 vLP9 vLP14 lLP15 vLP16; let vLP18 := @Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); have lLP19 := linearBound12257532415795490489 vLP7 vLP8 vLP9 (@chainWW (1) vLP10 vLP8 vLP12 (@RealTerm.eqGe vLP8 vLP10 vLP13)) lLP17 vLP18; let vLP20 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP21 := @Rules.Scale.liftUnit true wLP0 false 10000000000 1 vLP20; have lLP22 := linearBound12936076637513486913 vLP6 vLP7 lLP19 vLP21; have lLP23 := linearBound65085994082540919 wLP0 Rules.one_rule (@Rules.Scale.linear wLP0 (1) false 10000000000 0 vLP20); have lLP24 := linearBound15782057639392457543 vLP4 vLP6 lLP22 (@liftLe true wLP0 wLP1 g.hC lLP23); let vLP25 := @RealTerm.eqLe vLP10 (1) vLP11; have lLP26 := linearBound3622383974836048819 vLP14 vLP10 vLP25 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).2); have lLP27 := linearBound15340195664594917362 vLP9 vLP14 lLP26 vLP16; have lLP28 := linearBound1895853691916310011 vLP7 vLP8 vLP9 (@chainWW vLP8 vLP10 (1) (@RealTerm.eqLe vLP8 vLP10 vLP13) vLP25) lLP27 vLP18; have lLP29 := linearBound7698911742150238417 vLP6 vLP7 lLP28 vLP21; have lLP30 := linearBound10170478096368087999 vLP5 vLP6 lLP29 (@liftLt true wLP2 wLP0 (@Asym.realNLe wLP0 wLP2 hLP3) (((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (4) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP0 wLP1 lLP23 g.hC))); have lLP31 := linearBound1278068616658494818 vLP4 vLP5 lLP24 lLP30 Rules.one_rule ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (4) (Eq.refl true)).2.2.1); lLP31)))
  n := g.Q ^ 2
  hn := Nat.one_le_pow _ _ g.Q_pos

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def size : ℝ := g.scale.n * g.scale.B

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def height : ℝ := 4 * g.C * g.H

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma scale_S : g.scale.S = g.C ^ 4 := rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma scale_n : g.scale.n = g.Q ^ 2 := rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma tower_mono : Monotone fun n ↦ exp^[n] :=
  Function.monotone_iterate_of_id_le fun x ↦ le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp x)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma K_lo : exp (exp (exp g.scale.S)) ≤ g.K := by
  refine le_trans ?_ ((tower_mono (show 4 ≤ 20 by norm_num) _).trans g.hK)
  have : g.scale.S ≤ exp g.C := by rw [g.scale_S]; exact (let wLP0 : ℝ := g.C; let wLP1 : ℝ := (wLP0 ^ 4); let wLP2 : ℝ := (exp wLP0); (@Classical.byContradiction (wLP1 ≤ wLP2) (fun (hLP3 : (¬wLP1 ≤ wLP2)) => let vLP4 := @Rules.L false wLP0; let wLP5 : ℝ := (10 ^ 10); let vLP6 := @Rules.L false wLP2; let vLP7 := @Rules.L false wLP1; let vLP8 := @Rules.Scale.linear wLP5 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)); have lLP9 := linearBound65085994082540919 wLP5 Rules.one_rule vLP8; have lLP10 := linearBound4969951119339327213 vLP4 wLP0 wLP5 vLP6 vLP7 (((Transcendence.Arith.Scl.Rules.log_rules false wLP0).2.1) (@RealTerm.weaken (0 : ℝ) wLP0 (@chainSW (0 : ℝ) wLP5 wLP0 lLP9 g.hC))) Rules.one_rule g.hC vLP8 ((Transcendence.Arith.Scl.Rules.exp_false wLP0).2) ((Transcendence.Arith.Scl.Rules.npowLit false wLP0 (4) (Eq.refl true)).2.2.1) (@liftLt false wLP2 wLP1 (@Asym.realNLe wLP1 wLP2 hLP3) ((Transcendence.Arith.Scl.Rules.exp_false wLP0).1)); lLP10)))
  exact Real.exp_monotone (Real.exp_monotone (Real.exp_monotone this))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma K_big : g.C ^ 100 ≤ g.K := by
  refine le_trans ?_ ((tower_mono (show 1 ≤ 20 by norm_num) _).trans g.hK)
  change _ ≤ exp g.C
  exact (let wLP0 : ℝ := g.C; let wLP1 : ℝ := (wLP0 ^ 100); let wLP2 : ℝ := (exp wLP0); (@Classical.byContradiction (wLP1 ≤ wLP2) (fun (hLP3 : (¬wLP1 ≤ wLP2)) => let vLP4 := @Rules.L false wLP0; let wLP5 : ℝ := (10 ^ 10); let vLP6 := @Rules.L false wLP2; let vLP7 := @Rules.L false wLP1; let vLP8 := @Rules.Scale.linear wLP5 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)); have lLP9 := linearBound65085994082540919 wLP5 Rules.one_rule vLP8; have lLP10 := linearBound14009989948293274322 vLP4 wLP0 wLP5 vLP6 vLP7 (((Transcendence.Arith.Scl.Rules.log_rules false wLP0).2.1) (@RealTerm.weaken (0 : ℝ) wLP0 (@chainSW (0 : ℝ) wLP5 wLP0 lLP9 g.hC))) Rules.one_rule g.hC vLP8 ((Transcendence.Arith.Scl.Rules.exp_false wLP0).2) ((Transcendence.Arith.Scl.Rules.npowLit false wLP0 (100) (Eq.refl true)).2.2.1) (@liftLt false wLP2 wLP1 (@Asym.realNLe wLP1 wLP2 hLP3) ((Transcendence.Arith.Scl.Rules.exp_false wLP0).1)); lLP10)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma K_large : 10 ^ 10 ≤ g.K := by exact (let wLP0 : ℝ := (10 ^ 10); let wLP1 : ℝ := g.K; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let wLP4 : ℝ := g.C; let wLP5 : ℝ := (wLP4 ^ 100); let vLP6 := @Rules.L true wLP5; let vLP7 := @Rules.L true wLP0; let vLP8 := @Rules.Scale.K true 10000000000 1; let vLP9 := @Rules.Scale.K true 2 1; let vLP10 := @Rules.Scale.K true 9765625 1; let vLP11 := @Rules.L true (2); let vLP12 := @Rules.Scale.K2 true; let vLP13 := @Rules.Scale.linear vLP11 (1) false 1 0 Rules.Scale.logTwo; let vLP14 := @RealTerm.eqLe vLP11 (1) vLP13; let vLP15 := @Rules.Scale.K true 5 1; have lLP16 := linearBound3622383974836048819 vLP15 vLP11 vLP14 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).2); let vLP17 := @Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true); have lLP18 := linearBound15340195664594917362 vLP10 vLP15 lLP16 vLP17; let vLP19 := @Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); have lLP20 := linearBound1895853691916310011 vLP8 vLP9 vLP10 (@chainWW vLP9 vLP11 (1) (@RealTerm.eqLe vLP9 vLP11 vLP12) vLP14) lLP18 vLP19; let vLP21 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP22 := @Rules.Scale.liftUnit true wLP0 false 10000000000 1 vLP21; have lLP23 := linearBound7698911742150238417 vLP7 vLP8 lLP20 vLP22; have lLP24 := linearBound65085994082540919 wLP0 Rules.one_rule (@Rules.Scale.linear wLP0 (1) false 10000000000 0 vLP21); let vLP25 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP4 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP0 wLP4 lLP24 g.hC); have lLP26 := linearBound10170478096368087999 vLP3 vLP7 lLP23 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (@chainSW (0 : ℝ) wLP5 wLP1 vLP25 (K_big g))); let vLP27 := @Rules.L true wLP4; let vLP28 := @RealTerm.eqGe vLP11 (1) vLP13; have lLP29 := linearBound15981870790374341977 vLP15 vLP11 vLP28 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP30 := linearBound7323668552080256655 vLP10 vLP15 lLP29 vLP17; have lLP31 := linearBound12257532415795490489 vLP8 vLP9 vLP10 (@chainWW (1) vLP11 vLP9 vLP28 (@RealTerm.eqGe vLP9 vLP11 vLP12)) lLP30 vLP19; have lLP32 := linearBound12936076637513486913 vLP7 vLP8 lLP31 vLP22; have lLP33 := linearBound15782057639392457543 vLP27 vLP7 lLP32 (@liftLe true wLP0 wLP4 g.hC lLP24); have lLP34 := linearBound17372956783125584790 vLP6 vLP27 lLP33 ((Transcendence.Arith.Scl.Rules.npowLit true wLP4 (100) (Eq.refl true)).2.2.1); have lLP35 := linearBound3369662518939293212 vLP3 vLP6 lLP26 lLP34 Rules.one_rule (@liftLe true wLP5 wLP1 (K_big g) vLP25); lLP35)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma R_big : g.K ^ 100 ≤ g.R := by exact (let wLP0 : ℝ := g.K; let wLP1 : ℝ := (wLP0 ^ 100); let wLP2 : ℝ := (exp wLP0); let wLP3 : ℝ := (exp wLP2); (@Classical.byContradiction (wLP1 ≤ wLP3) (fun (hLP4 : (¬wLP1 ≤ wLP3)) => let vLP5 := @Rules.L false wLP0; let wLP6 : ℝ := (10 ^ 10); let vLP7 := @Rules.L false wLP3; let vLP8 := @Rules.L false wLP1; let vLP9 := @Rules.L false wLP2; let vLP10 := @Rules.Scale.linear wLP6 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)); have lLP11 := linearBound65085994082540919 wLP6 Rules.one_rule vLP10; have lLP12 := linearBound7768837507988654411 vLP5 wLP0 wLP6 vLP7 wLP2 vLP8 vLP9 (((Transcendence.Arith.Scl.Rules.log_rules false wLP0).2.1) (@RealTerm.weaken (0 : ℝ) wLP0 (@chainSW (0 : ℝ) wLP6 wLP0 lLP11 (K_large g)))) Rules.one_rule (K_large g) vLP10 ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) ((Transcendence.Arith.Scl.Rules.npowLit false wLP0 (100) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP0).2) (@liftLt false wLP3 wLP1 (@Asym.realNLe wLP1 wLP3 hLP4) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).1)) (((Transcendence.Arith.Scl.Rules.log_rules false wLP2).2.1) (@RealTerm.weaken (0 : ℝ) wLP2 ((Transcendence.Arith.Scl.Rules.exp_false wLP0).1))); lLP12)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma R_large : 10 ^ 10 ≤ g.R := by exact (let wLP0 : ℝ := (10 ^ 10); let wLP1 : ℝ := g.R; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let wLP4 : ℝ := g.K; let wLP5 : ℝ := (wLP4 ^ 100); let vLP6 := @Rules.L true wLP5; let vLP7 := @Rules.L true wLP0; let vLP8 := @Rules.Scale.K true 10000000000 1; let vLP9 := @Rules.Scale.K true 2 1; let vLP10 := @Rules.Scale.K true 9765625 1; let vLP11 := @Rules.L true (2); let vLP12 := @Rules.Scale.K2 true; let vLP13 := @Rules.Scale.linear vLP11 (1) false 1 0 Rules.Scale.logTwo; let vLP14 := @RealTerm.eqLe vLP11 (1) vLP13; let vLP15 := @Rules.Scale.K true 5 1; have lLP16 := linearBound3622383974836048819 vLP15 vLP11 vLP14 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).2); let vLP17 := @Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true); have lLP18 := linearBound15340195664594917362 vLP10 vLP15 lLP16 vLP17; let vLP19 := @Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); have lLP20 := linearBound1895853691916310011 vLP8 vLP9 vLP10 (@chainWW vLP9 vLP11 (1) (@RealTerm.eqLe vLP9 vLP11 vLP12) vLP14) lLP18 vLP19; let vLP21 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP22 := @Rules.Scale.liftUnit true wLP0 false 10000000000 1 vLP21; have lLP23 := linearBound7698911742150238417 vLP7 vLP8 lLP20 vLP22; have lLP24 := linearBound65085994082540919 wLP0 Rules.one_rule (@Rules.Scale.linear wLP0 (1) false 10000000000 0 vLP21); let vLP25 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP4 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP0 wLP4 lLP24 (K_large g)); have lLP26 := linearBound10170478096368087999 vLP3 vLP7 lLP23 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (@chainSW (0 : ℝ) wLP5 wLP1 vLP25 (R_big g))); let vLP27 := @Rules.L true wLP4; let vLP28 := @RealTerm.eqGe vLP11 (1) vLP13; have lLP29 := linearBound15981870790374341977 vLP15 vLP11 vLP28 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP30 := linearBound7323668552080256655 vLP10 vLP15 lLP29 vLP17; have lLP31 := linearBound12257532415795490489 vLP8 vLP9 vLP10 (@chainWW (1) vLP11 vLP9 vLP28 (@RealTerm.eqGe vLP9 vLP11 vLP12)) lLP30 vLP19; have lLP32 := linearBound12936076637513486913 vLP7 vLP8 lLP31 vLP22; have lLP33 := linearBound15782057639392457543 vLP27 vLP7 lLP32 (@liftLe true wLP0 wLP4 (K_large g) lLP24); have lLP34 := linearBound17372956783125584790 vLP6 vLP27 lLP33 ((Transcendence.Arith.Scl.Rules.npowLit true wLP4 (100) (Eq.refl true)).2.2.1); have lLP35 := linearBound3369662518939293212 vLP3 vLP6 lLP26 lLP34 Rules.one_rule (@liftLe true wLP5 wLP1 (R_big g) vLP25); lLP35)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma Q_big : g.R ^ 100 ≤ g.Q := by exact (let wLP0 : ℝ := g.R; let wLP1 : ℝ := (wLP0 ^ 100); let wLP2 : ℕ := ⌈wLP0⌉₊; let wLP3 : ℕ := (2 ^ wLP2); let wLP4 : ℝ := wLP3.cast; (@Classical.byContradiction (wLP1 ≤ wLP4) (fun (hLP5 : (¬wLP1 ≤ wLP4)) => let vLP6 := @Rules.L true wLP0; let wLP7 : ℝ := (10 ^ 10); let vLP8 := @Rules.L true wLP4; let wLP9 : ℝ := (Nat.cast (2)); let wLP10 : ℝ := (wLP9 ^ wLP2); let vLP11 := @Rules.L true wLP10; let vLP12 := @Rules.L true wLP1; let wLP13 : ℝ := wLP2.cast; let vLP14 := @Rules.Scale.linear wLP7 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)); have lLP15 := linearBound65085994082540919 wLP7 Rules.one_rule vLP14; let vLP16 := @Rules.nat_pow (2) wLP2; have lLP17 := linearBound5563299200705168475 vLP6 wLP0 wLP7 vLP8 vLP11 vLP12 wLP13 (((Transcendence.Arith.Scl.Rules.log_rules true wLP0).2.1) (@RealTerm.weaken (0 : ℝ) wLP0 (@chainSW (0 : ℝ) wLP7 wLP0 lLP15 (R_large g)))) Rules.one_rule (R_large g) vLP14 (@Rules.compareEq true wLP4 wLP10 vLP16) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowTwo wLP9 wLP2 (Eq.refl wLP9)).2) ((Transcendence.Arith.Scl.Rules.nat_ceil wLP0).1) (@liftLt true wLP4 wLP1 (@Asym.realNLe wLP1 wLP4 hLP5) (@chainSW (0 : ℝ) wLP10 wLP4 ((Transcendence.Arith.Scl.Rules.npowTwo wLP9 wLP2 (Eq.refl wLP9)).1) (@RealTerm.eqGe wLP4 wLP10 vLP16))); lLP17)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma n_big : g.R ^ 100 ≤ g.scale.n := by
  rw [g.scale_n]
  exact g.Q_big.trans (Nat.cast_le.mpr (Nat.le_self_pow (by decide) _))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma n_lo : exp g.K ≤ g.scale.n :=
  (show exp g.K ≤ g.R ^ 100 by exact (let wLP0 : ℝ := g.K; let wLP1 : ℝ := (exp wLP0); let wLP2 : ℝ := (exp wLP1); let wLP3 : ℝ := (wLP2 ^ 100); (@Classical.byContradiction (wLP1 ≤ wLP3) (fun (hLP4 : (¬wLP1 ≤ wLP3)) => let wLP5 : ℝ := (10 ^ 10); let vLP6 := @Rules.L false wLP3; let vLP7 := @Rules.L false wLP2; let vLP8 := @Rules.L false wLP1; have lLP9 := linearBound15353583798008684018 wLP3 wLP1 wLP5 wLP0 vLP6 vLP7 vLP8 (@Asym.realNLe wLP1 wLP3 hLP4) Rules.one_rule (K_large g) (@Rules.Scale.linear wLP5 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))) ((Transcendence.Arith.Scl.Rules.npowLit false wLP2 (100) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP0).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2) ((Transcendence.Arith.Scl.Rules.log_rules false wLP3).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP2 (100) (Transcendence.Arith.Scl.Rules.powEven 50)).1) (((Transcendence.Arith.Scl.Rules.log_rules false wLP1).2.1) (@RealTerm.weaken (0 : ℝ) wLP1 ((Transcendence.Arith.Scl.Rules.exp_false wLP0).1))); lLP9)))).trans g.n_big

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma n_le : (g.scale.n : ℝ) ≤ g.size := by
  unfold size
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.scale.hS)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma size_big : g.R ^ 100 ≤ g.size := g.n_big.trans g.n_le

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma size_large : 10 ^ 10 ≤ g.size := by exact (let wLP0 : ℝ := (10 ^ 10); let wLP1 : ℝ := g.size; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let wLP4 : ℝ := g.R; let wLP5 : ℝ := (wLP4 ^ 100); let vLP6 := @Rules.L true wLP5; let vLP7 := @Rules.L true wLP0; let vLP8 := @Rules.Scale.K true 10000000000 1; let vLP9 := @Rules.Scale.K true 2 1; let vLP10 := @Rules.Scale.K true 9765625 1; let vLP11 := @Rules.L true (2); let vLP12 := @Rules.Scale.K2 true; let vLP13 := @Rules.Scale.linear vLP11 (1) false 1 0 Rules.Scale.logTwo; let vLP14 := @RealTerm.eqLe vLP11 (1) vLP13; let vLP15 := @Rules.Scale.K true 5 1; have lLP16 := linearBound3622383974836048819 vLP15 vLP11 vLP14 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).2); let vLP17 := @Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true); have lLP18 := linearBound15340195664594917362 vLP10 vLP15 lLP16 vLP17; let vLP19 := @Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); have lLP20 := linearBound1895853691916310011 vLP8 vLP9 vLP10 (@chainWW vLP9 vLP11 (1) (@RealTerm.eqLe vLP9 vLP11 vLP12) vLP14) lLP18 vLP19; let vLP21 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP22 := @Rules.Scale.liftUnit true wLP0 false 10000000000 1 vLP21; have lLP23 := linearBound7698911742150238417 vLP7 vLP8 lLP20 vLP22; have lLP24 := linearBound65085994082540919 wLP0 Rules.one_rule (@Rules.Scale.linear wLP0 (1) false 10000000000 0 vLP21); let vLP25 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP4 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP0 wLP4 lLP24 (R_large g)); have lLP26 := linearBound10170478096368087999 vLP3 vLP7 lLP23 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (@chainSW (0 : ℝ) wLP5 wLP1 vLP25 (size_big g))); let vLP27 := @Rules.L true wLP4; let vLP28 := @RealTerm.eqGe vLP11 (1) vLP13; have lLP29 := linearBound15981870790374341977 vLP15 vLP11 vLP28 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP30 := linearBound7323668552080256655 vLP10 vLP15 lLP29 vLP17; have lLP31 := linearBound12257532415795490489 vLP8 vLP9 vLP10 (@chainWW (1) vLP11 vLP9 vLP28 (@RealTerm.eqGe vLP9 vLP11 vLP12)) lLP30 vLP19; have lLP32 := linearBound12936076637513486913 vLP7 vLP8 lLP31 vLP22; have lLP33 := linearBound15782057639392457543 vLP27 vLP7 lLP32 (@liftLe true wLP0 wLP4 (R_large g) lLP24); have lLP34 := linearBound17372956783125584790 vLP6 vLP27 lLP33 ((Transcendence.Arith.Scl.Rules.npowLit true wLP4 (100) (Eq.refl true)).2.2.1); have lLP35 := linearBound3369662518939293212 vLP3 vLP6 lLP26 lLP34 Rules.one_rule (@liftLe true wLP5 wLP1 (size_big g) vLP25); lLP35)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma size_le : 10 ^ 5 * g.size ≤ exp (exp g.R) := by
  unfold size
  rw [OAI.NumberTheory.ABC.Scale.B_eq]
  rw [g.scale_S, g.scale_n]
  have hCR : g.C ≤ g.R := by exact (let wLP0 : ℝ := g.C; let wLP1 : ℝ := g.R; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let vLP4 := @Rules.L true wLP0; let vLP5 := @Rules.L true (2); let wLP6 : ℝ := (wLP0 ^ 100); let vLP7 := @Rules.L true wLP6; let wLP8 : ℝ := g.K; let wLP9 : ℝ := (wLP8 ^ 100); let vLP10 := @Rules.L true wLP9; let vLP11 := @Rules.L true wLP8; let wLP12 : ℝ := (10 ^ 10); let vLP13 := @Rules.L true wLP12; let vLP14 := @Rules.Scale.K true 10000000000 1; let vLP15 := @Rules.Scale.K true 2 1; let vLP16 := @Rules.Scale.K true 9765625 1; let vLP17 := @Rules.Scale.K true 5 1; let vLP18 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP19 := linearBound65085994082540919 wLP12 Rules.one_rule (@Rules.Scale.linear wLP12 (1) false 10000000000 0 vLP18); let vLP20 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP12 wLP0 lLP19 g.hC); let vLP21 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP8 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP6 wLP8 vLP20 (K_big g)); have lLP22 := linearBound15930221647308539924 vLP3 vLP4 vLP5 vLP7 vLP10 vLP11 vLP13 vLP14 vLP15 vLP16 vLP17 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (@chainSW (0 : ℝ) wLP9 wLP1 vLP21 (R_big g))) Rules.one_rule (@Rules.Scale.linear vLP5 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true wLP8 (100) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP12 false 10000000000 1 vLP18) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP12 wLP0 g.hC lLP19) (@liftLe true wLP6 wLP8 (K_big g) vLP20) (@liftLe true wLP9 wLP1 (R_big g) vLP21); lLP22)))
  exact (let wLP0 : ℝ := (10 ^ 5); let wLP1 : ℝ := g.R; let wLP2 : ℕ := ⌈wLP1⌉₊; let wLP3 : ℕ := (2 ^ wLP2); let wLP4 : ℕ := (wLP3 ^ 2); let wLP5 : ℝ := wLP4.cast; let wLP6 : ℝ := g.C; let wLP7 : ℝ := (wLP6 ^ 4); let wLP8 : ℝ := (wLP7 ^ 200); let wLP9 : ℝ := (wLP5 * wLP8); let wLP10 : ℝ := (wLP0 * wLP9); let wLP11 : ℝ := (exp wLP1); let wLP12 : ℝ := (exp wLP11); (@Classical.byContradiction (wLP10 ≤ wLP12) (fun (hLP13 : (¬wLP10 ≤ wLP12)) => let wLP14 : ℝ := (max wLP1 (0)); let vLP15 := @Rules.L false (2); let vLP16 := @Rules.L false wLP12; let vLP17 := @Rules.L false wLP11; let vLP18 := @Rules.L false wLP5; let wLP19 : ℝ := wLP3.cast; let wLP20 : ℝ := (wLP19 ^ 2); let vLP21 := @Rules.L false wLP20; let vLP22 := @Rules.L false wLP8; let vLP23 := @Rules.L false wLP7; let vLP24 := @Rules.L false wLP19; let vLP25 := @Rules.L false wLP6; let wLP26 : ℝ := (Nat.cast (2)); let wLP27 : ℝ := (wLP26 ^ wLP2); let vLP28 := @Rules.L false wLP27; let wLP29 : ℝ := wLP2.cast; let vLP30 := @HMul.hMul ℝ ℝ ℝ instHMul wLP29 (@Rules.L false wLP26); let vLP31 := @Rules.Scale.K false 100000 1; let vLP32 := @Rules.Scale.K false 2 1; let vLP33 := @Rules.Scale.K false 3125 1; let vLP34 := @Rules.Scale.K false 5 1; let vLP35 := @Rules.L false wLP10; let vLP36 := @Rules.L false wLP9; let wLP37 : ℝ := (10 ^ 10); let vLP38 := @Rules.Scale.nat 10; let vLP39 := @Rules.Scale.linear wLP37 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP38); have lLP40 := linearBound65085994082540919 wLP37 Rules.one_rule vLP39; let vLP41 := @chainSW (0 : ℝ) wLP37 wLP6 lLP40 g.hC; let vLP42 := @chainSW (0 : ℝ) wLP6 wLP1 vLP41 hCR; let vLP43 := @Asym.realNLe wLP10 wLP12 hLP13; have lLP44 := linearBound12607857330139094271 wLP9 wLP10 (@chainWS (0 : ℝ) wLP12 wLP10 (@RealTerm.weaken (0 : ℝ) wLP12 ((Transcendence.Arith.Scl.Rules.exp_false wLP11).1)) vLP43) (@Rules.Scale.linear wLP10 wLP9 false 100000 0 (@Rules.Scale.left wLP0 wLP9 false 100000 1 (@Rules.Scale.pow (10) (5) 10 1 vLP38))); let vLP45 := @Rules.L false (1); have lLP46 := linearBound17793059364664089148 vLP15 Transcendence.Arith.Scl.Rules.log_two_false.2; have lLP47 := linearBound17619565904403732664 vLP45 vLP15 vLP17 (@RealTerm.eqLe vLP45 (0 : ℝ) (@Rules.log_one_rule false)) lLP46 (@chainWW (10000000000 * (1)) wLP1 vLP17 (@chainWW (10000000000 * (1)) wLP6 wLP1 (@chainWW (10000000000 * (1)) wLP37 wLP6 (@RealTerm.eqGe wLP37 (10000000000 * (1)) vLP39) g.hC) hCR) (@RealTerm.eqGe vLP17 wLP1 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2))) Rules.one_rule; let wLP48 : ℝ := (wLP29 * 1); let vLP49 := @HMul.hMul ℝ ℝ ℝ instHMul vLP15 wLP48; let vLP50 := @Monomial.Proof.single wLP29; let vLP51 := @Monomial.Proof.right wLP48; let vLP52 := @Monomial.Proof.merge wLP29 vLP15 wLP48 (@HMul.hMul ℝ ℝ ℝ instHMul vLP15 (1)) vLP49 vLP50 (@Monomial.Proof.single vLP15) (@Monomial.Proof.takeR vLP15 wLP48 (1) wLP48 vLP51); have lLP53 := linearBound12676536924912890001 wLP14 wLP1 vLP15 wLP6 vLP16 wLP11 vLP17 vLP18 vLP21 vLP22 vLP23 vLP24 vLP25 vLP28 vLP30 wLP29 vLP31 vLP32 vLP33 vLP34 vLP35 vLP36 (((Transcendence.Arith.Scl.Rules.max_rules wLP1 (0)).2.2.2) (@RealTerm.weaken (0 : ℝ) wLP1 vLP42)) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 hCR ((Transcendence.Arith.Scl.Rules.exp_false wLP11).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2) (@Rules.compareEq false wLP5 wLP20 (@Rules.nat_pow wLP3 (2))) ((Transcendence.Arith.Scl.Rules.npowLit false wLP7 (200) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP19 (2) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP6 (4) (Eq.refl true)).2.2.1) (@Rules.compareEq false wLP19 wLP27 (@Rules.nat_pow (2) wLP2)) ((Transcendence.Arith.Scl.Rules.pow_rules false wLP26 wLP2).2.2.1) ((Transcendence.Arith.Scl.Rules.nat_ceil wLP1).2.1) (@Rules.Scale.Kproduct false 100000 5 2 3125 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 false) (@Rules.Scale.Kpower false 3125 5 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).2) (@liftLt false wLP12 wLP10 vLP43 ((Transcendence.Arith.Scl.Rules.exp_false wLP11).1)) (((Transcendence.Arith.Scl.Rules.log_rules false wLP11).2.1) (@RealTerm.weaken (0 : ℝ) wLP11 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP6).2.1) (@RealTerm.weaken (0 : ℝ) wLP6 vLP41)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP5 wLP8).2.2.2.2.2.2.2.2.2.2.1) lLP44) (((Transcendence.Arith.Scl.Rules.Scale.lift false wLP10 wLP9 false 100000 1 (Transcendence.Arith.Scl.Rules.Scale.left wLP0 wLP9 false 100000 1 (Transcendence.Arith.Scl.Rules.Scale.pow (10) (5) 10 1 (Transcendence.Arith.Scl.Rules.Scale.nat 10))) (Eq.refl true)).1) lLP44) (@RealTerm.notLe wLP11 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP11 (18446744073709551616 * (1))) vLP17 (vLP45 + (64 * vLP15)) (@Rules.compareLe false false false 0 64 wLP11 (1) ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1)) lLP47)) (@Project.posLt wLP29 (10 * vLP15) (7 * (1)) (10 * vLP30) (7 * wLP29) (@Monomial.Proof.scale wLP29 10 vLP15 vLP30 (@Monomial.Proof.join (@HMul.hMul ℝ ℝ ℝ instHMul wLP29 vLP15) vLP30 vLP49 vLP52 vLP52)) (@Monomial.Proof.scale wLP29 7 (1) wLP29 (@Monomial.Proof.join wLP48 wLP29 wLP48 (@Monomial.Proof.merge wLP29 (1) wLP48 (1) wLP48 vLP50 (@Monomial.Proof.rfl' (1)) vLP51) vLP50)) (@chainSW (0 : ℝ) wLP1 wLP29 vLP42 ((Transcendence.Arith.Scl.Rules.nat_ceil wLP1).1)) lLP46); lLP53)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma tower_big : exp (exp (10 ^ 5 * g.size)) ≤ exp^[30] g.K :=
  (Real.exp_monotone (Real.exp_monotone g.size_le)).trans
    (tower_mono (show 6 ≤ 30 by norm_num) _)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma H_big : exp (10 ^ 5 * g.size) ≤ g.H :=
  (tower_mono (show 1 ≤ 2 by decide) _).trans (g.tower_big.trans g.hH)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma H_large : 10 ^ 10 ≤ g.H := by exact (let wLP0 : ℝ := (10 ^ 10); let wLP1 : ℝ := g.H; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L false wLP1; let wLP4 : ℝ := (10 ^ 5); let wLP5 : ℝ := g.size; let wLP6 : ℝ := (wLP4 * wLP5); let wLP7 : ℝ := (exp wLP6); let vLP8 := @Rules.L false wLP7; let vLP9 := @Rules.Scale.nat 10; let vLP10 := @Rules.Scale.linear wLP0 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP9); have lLP11 := linearBound18133367941509407579 vLP3 wLP1 (@chainSW wLP1 wLP0 (10000000000 * (1)) (@Asym.realNLe wLP0 wLP1 hLP2) (@RealTerm.eqLe wLP0 (10000000000 * (1)) vLP10)) (((Transcendence.Arith.Scl.Rules.log_rules false wLP1).2.1) (@RealTerm.weaken (0 : ℝ) wLP1 (@chainSW (0 : ℝ) wLP7 wLP1 ((Transcendence.Arith.Scl.Rules.exp_false wLP6).1) (H_big g)))); have lLP12 := linearBound7817862111626150184 wLP6 wLP5 (@chainWW (10000000000 * (1)) wLP0 wLP5 (@RealTerm.eqGe wLP0 (10000000000 * (1)) vLP10) (size_large g)) (@Rules.Scale.linear wLP6 wLP5 false 100000 0 (@Rules.Scale.left wLP4 wLP5 false 100000 1 (@Rules.Scale.pow (10) (5) 10 1 vLP9))); have lLP13 := linearBound17488485657117397622 vLP3 vLP8 lLP11 (@chainWW (1000000000000000 * (1)) wLP6 vLP8 lLP12 (@RealTerm.eqGe vLP8 wLP6 ((Transcendence.Arith.Scl.Rules.exp_false wLP6).2))) Rules.one_rule (@liftLe false wLP7 wLP1 (H_big g) ((Transcendence.Arith.Scl.Rules.exp_false wLP6).1)); lLP13)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma H_le : g.H ≤ g.height := by exact (let wLP0 : ℝ := g.H; let wLP1 : ℝ := g.C; let wLP2 : ℝ := (4 * wLP1); let wLP3 : ℝ := (wLP2 * wLP0); (@Classical.byContradiction (wLP0 ≤ wLP3) (fun (hLP4 : (¬wLP0 ≤ wLP3)) => let vLP5 := @Rules.L true wLP3; let vLP6 := @Rules.L true wLP0; let vLP7 := @Rules.L true (2); let vLP8 := @Rules.Scale.K true 4 1; let vLP9 := @Rules.Scale.K true 2 1; let wLP10 : ℝ := (10 ^ 10); let vLP11 := @Rules.L true wLP10; let vLP12 := @Rules.Scale.K true 10000000000 1; let vLP13 := @Rules.Scale.K true 9765625 1; let vLP14 := @Rules.Scale.K true 5 1; let vLP15 := @Rules.L true wLP1; let vLP16 := @Rules.L true wLP2; let vLP17 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP18 := linearBound65085994082540919 wLP10 Rules.one_rule (@Rules.Scale.linear wLP10 (1) false 10000000000 0 vLP17); let vLP19 := @chainSW (0 : ℝ) wLP10 wLP1 lLP18 g.hC; have lLP20 := linearBound2905013424863439817 wLP2 wLP1 vLP19 (@Rules.Scale.linear wLP2 wLP1 false 4 0 (@Rules.Scale.left (4) wLP1 false 4 1 (@Rules.Scale.nat 4))); let vLP21 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP2 wLP0).1) lLP20 (@chainSW (0 : ℝ) wLP10 wLP0 lLP18 (H_large g)); have lLP22 := linearBound16348552662261974487 vLP5 vLP6 vLP7 vLP8 vLP9 vLP11 vLP12 vLP13 vLP14 vLP15 vLP16 (@liftLt true wLP3 wLP0 (@Asym.realNLe wLP0 wLP3 hLP4) vLP21) Rules.one_rule (@Rules.Scale.linear vLP7 (1) false 1 0 Rules.Scale.logTwo) (@Rules.Scale.Kpower true 4 2 2 (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.liftUnit true wLP10 false 10000000000 1 vLP17) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP10 wLP1 g.hC lLP18) (((Transcendence.Arith.Scl.Rules.Scale.lift true wLP2 wLP1 false 4 1 (Transcendence.Arith.Scl.Rules.Scale.left (4) wLP1 false 4 1 (Transcendence.Arith.Scl.Rules.Scale.nat 4)) (Eq.refl true)).1) vLP19) (((Transcendence.Arith.Scl.Rules.mul_rules true wLP2 wLP0).2.2.2.2.2.2.2.2.2.2.1) vLP21); lLP22)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma height_big : exp (10 ^ 5 * g.size) ≤ g.height := g.H_big.trans g.H_le

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma H_lo : exp (exp g.scale.n) ≤ g.height := by
  refine le_trans ?_ ((g.tower_big.trans g.hH).trans g.H_le)
  exact Real.exp_monotone (Real.exp_monotone
    (g.n_le.trans (le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 10 ^ 10).trans g.size_large)
      (by norm_num))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma C_pos : 0 < g.C := lt_of_lt_of_le (by norm_num) g.hC

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma K_pos : 0 < g.K := lt_of_lt_of_le (by norm_num) g.K_large

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma H_pos : 0 < g.H := lt_of_lt_of_le (by norm_num) g.H_large

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma height_pos : 0 < g.height := g.H_pos.trans_le g.H_le

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma CK_order : g.C ≤ g.K := by exact (let wLP0 : ℝ := g.C; let wLP1 : ℝ := g.K; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let vLP4 := @Rules.L true wLP0; let vLP5 := @Rules.L true (2); let wLP6 : ℝ := (wLP0 ^ 100); let vLP7 := @Rules.L true wLP6; let wLP8 : ℝ := (10 ^ 10); let vLP9 := @Rules.L true wLP8; let vLP10 := @Rules.Scale.K true 10000000000 1; let vLP11 := @Rules.Scale.K true 2 1; let vLP12 := @Rules.Scale.K true 9765625 1; let vLP13 := @Rules.Scale.K true 5 1; let vLP14 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP15 := linearBound65085994082540919 wLP8 Rules.one_rule (@Rules.Scale.linear wLP8 (1) false 10000000000 0 vLP14); let vLP16 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP8 wLP0 lLP15 g.hC); have lLP17 := linearBound943982839063129947 vLP3 vLP4 vLP5 vLP7 vLP9 vLP10 vLP11 vLP12 vLP13 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (@chainSW (0 : ℝ) wLP6 wLP1 vLP16 (K_big g))) Rules.one_rule (@Rules.Scale.linear vLP5 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP8 false 10000000000 1 vLP14) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP8 wLP0 g.hC lLP15) (@liftLe true wLP6 wLP1 (K_big g) vLP16); lLP17)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma KR_order : g.K ≤ g.R := by exact (let wLP0 : ℝ := g.K; let wLP1 : ℝ := g.R; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let vLP4 := @Rules.L true wLP0; let vLP5 := @Rules.L true (2); let wLP6 : ℝ := (wLP0 ^ 100); let vLP7 := @Rules.L true wLP6; let wLP8 : ℝ := (10 ^ 10); let vLP9 := @Rules.L true wLP8; let vLP10 := @Rules.Scale.K true 10000000000 1; let vLP11 := @Rules.Scale.K true 2 1; let vLP12 := @Rules.Scale.K true 9765625 1; let vLP13 := @Rules.Scale.K true 5 1; let vLP14 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP15 := linearBound65085994082540919 wLP8 Rules.one_rule (@Rules.Scale.linear wLP8 (1) false 10000000000 0 vLP14); let vLP16 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP8 wLP0 lLP15 (K_large g)); have lLP17 := linearBound943982839063129947 vLP3 vLP4 vLP5 vLP7 vLP9 vLP10 vLP11 vLP12 vLP13 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (@chainSW (0 : ℝ) wLP6 wLP1 vLP16 (R_big g))) Rules.one_rule (@Rules.Scale.linear vLP5 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP8 false 10000000000 1 vLP14) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP8 wLP0 (K_large g) lLP15) (@liftLe true wLP6 wLP1 (R_big g) vLP16); lLP17)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma R_size : g.R ≤ g.size := by exact (let wLP0 : ℝ := g.R; let wLP1 : ℝ := g.size; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let vLP4 := @Rules.L true wLP0; let vLP5 := @Rules.L true (2); let wLP6 : ℝ := (wLP0 ^ 100); let vLP7 := @Rules.L true wLP6; let wLP8 : ℝ := (10 ^ 10); let vLP9 := @Rules.L true wLP8; let vLP10 := @Rules.Scale.K true 10000000000 1; let vLP11 := @Rules.Scale.K true 2 1; let vLP12 := @Rules.Scale.K true 9765625 1; let vLP13 := @Rules.Scale.K true 5 1; let vLP14 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP15 := linearBound65085994082540919 wLP8 Rules.one_rule (@Rules.Scale.linear wLP8 (1) false 10000000000 0 vLP14); let vLP16 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP8 wLP0 lLP15 (R_large g)); have lLP17 := linearBound943982839063129947 vLP3 vLP4 vLP5 vLP7 vLP9 vLP10 vLP11 vLP12 vLP13 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (@chainSW (0 : ℝ) wLP6 wLP1 vLP16 (size_big g))) Rules.one_rule (@Rules.Scale.linear vLP5 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (100) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP8 false 10000000000 1 vLP14) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP8 wLP0 (R_large g) lLP15) (@liftLe true wLP6 wLP1 (size_big g) vLP16); lLP17)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma K_size : g.K ≤ g.size := g.KR_order.trans g.R_size

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma K_H : g.K ≤ g.H := by exact (let wLP0 : ℝ := g.K; let wLP1 : ℝ := g.H; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let wLP3 : ℝ := (10 ^ 5); let wLP4 : ℝ := g.size; let wLP5 : ℝ := (wLP3 * wLP4); let wLP6 : ℝ := (exp wLP5); let wLP7 : ℝ := (10 ^ 10); let vLP8 := @Rules.L false wLP6; let vLP9 := @Rules.Scale.nat 10; have lLP10 := linearBound14200035629897383742 wLP6 wLP1 wLP0 wLP4 wLP7 vLP8 wLP5 (H_big g) Rules.one_rule (K_size g) (size_large g) (@Asym.realNLe wLP0 wLP1 hLP2) (@Rules.Scale.linear wLP7 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP9)) ((Transcendence.Arith.Scl.Rules.exp_false wLP5).2) (@Rules.Scale.linear wLP5 wLP4 false 100000 0 (@Rules.Scale.left wLP3 wLP4 false 100000 1 (@Rules.Scale.pow (10) (5) 10 1 vLP9))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP6).2.1) (@RealTerm.weaken (0 : ℝ) wLP6 ((Transcendence.Arith.Scl.Rules.exp_false wLP5).1))); lLP10)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma card_le : (Fintype.card g.σ : ℝ) ≤ g.R := g.card

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

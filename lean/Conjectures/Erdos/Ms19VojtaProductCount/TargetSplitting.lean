import Conjectures.Erdos.Ms19VojtaProductCount.BasePowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part099ProbesMain
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities8
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Target Digits

section

open OAI.Linear.TargetDigits

open OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def away {ι : Type} (i : Option ι) : ℝ := i.elim 0 (fun _ => 1)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

section

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def size (i : Option a.ι) : ℝ := sizes H a.z₀ i

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def len (i : a.ι) : ℕ := ⌊K * a.size (some i)⌋₊ + 1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
abbrev Axis := Option ((i : a.ι) × Fin (a.len i))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def code (i : Option a.ι) : MvPolynomial a.Axis ℤ :=
  i.elim (X none) (fun j => Digits.poly none (fun k => some ⟨j, k⟩))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def decode (x : a.Axis → ℤ) (i : Option a.ι) : ℤ := eval x (a.code i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def mult : MvPolynomial a.Axis ℤ := X none ^ a.L * a.code (some a.d)

end

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma decode_none (x : a.Axis → ℤ) : a.decode x none = x none := eval_X ..

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma base_pos : (0 : ℝ) < a.z₀ none :=
  (Real.exp_pos _).trans_le a.base.1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma away_code (i : Option a.ι) : Deg away 1 (a.code i) := by
  cases i with
  | none => exact Deg.X zero_le_one
  | some i =>
    simp only [code, Option.elim_some, Digits.poly]
    refine Deg.sum fun k _ => ?_
    rw [← add_zero (1 : ℝ)]
    refine (Deg.X le_rfl).mul (((Deg.X le_rfl).pow _).mono ?_)
    exact (mul_zero _).le

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma value_mult {x : a.Axis → ℤ} (hx : a.decode x = a.z₀) :
    |(eval x a.mult : ℝ)| = exp (a.T * H) := by
  rw [mult, map_mul, map_pow, eval_X, ← a.decode_none x, ← decode, hx]
  exact a.value

variable (g : Scale B K H)
include g

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma size_nonneg (i) : 0 ≤ a.size i := sizes_nonneg g.Hpos.le _ _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma size_le (i) : a.size i ≤ B := sizes_le g.Hpos g.Bpos.le (a.small i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma size_L : a.L + K * a.size (some a.d) ≤ K * a.T := by
  have eq := a.value
  push_cast at eq
  have hn : (a.z₀ none : ℝ) ^ a.L * a.z₀ (some a.d) ≠ 0 :=
    abs_pos.mp (eq.symm ▸ Real.exp_pos _)
  have h := congrArg log eq
  rw [Real.log_abs, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_pow, Real.log_exp] at h
  have hL := mul_le_mul_of_nonneg_left
    ((Real.le_log_iff_exp_le a.base_pos).mpr a.base.1) (Nat.cast_nonneg a.L)
  have hk := g.Kpos
  have hh := g.Hpos
  unfold size sizes
  field_simp at hL ⊢
  linear_combination hL + K * h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma len_le (i) : a.len i ≤ K * a.size (some i) + 1 := by
  rw [len, Nat.cast_add_one]
  exact add_le_add (Nat.floor_le (mul_nonneg g.Kpos.le (a.size_nonneg g _))) le_rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma step (i) : K * a.size i + 1 ≤ K * B + 1 := add_le_add (mul_le_mul_of_nonneg_left (a.size_le g i) g.Kpos.le) le_rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma len_le' (i) : a.len i ≤ K * B + 1 :=
  (a.len_le g i).trans (a.step g _)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma degree_code (i) : (a.code i).totalDegree ≤ K * a.size i + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, totalDegree_X, Nat.cast_one]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le (a.size_nonneg g _))
  | some i => exact (Nat.cast_le.mpr (Digits.degree ..)).trans (a.len_le g i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma degree_code' (i) : (a.code i).totalDegree ≤ K * B + 1 :=
  (a.degree_code g i).trans (a.step g _)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma norm_code (i) : ‖a.code i‖ ≤ K * B + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, norm_X]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le g.Bpos.le)
  | some i => exact (Digits.norm_le ..).trans (a.len_le' g i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma degree_mult : a.mult.totalDegree ≤ B ^ 3 * K := by
  rw [mult]
  refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
  rw [totalDegree_X_pow, Nat.cast_add]
  refine (add_le_add le_rfl (a.degree_code g _)).trans ?_
  rw [← add_assoc]
  refine (add_le_add (a.size_L g) le_rfl).trans ?_
  exact (let wLP0 : ℝ := a.T; let wLP1 : ℝ := (K * wLP0); let wLP2 : ℝ := (wLP1 + 1); let wLP3 : ℝ := (B ^ 3); let wLP4 : ℝ := (wLP3 * K); (@Classical.byContradiction (wLP2 ≤ wLP4) (fun (hLP5 : (¬wLP2 ≤ wLP4)) => let vLP6 := @Rules.L true wLP0; let vLP7 := @Rules.L true B; let vLP8 := @Rules.L true (2); let vLP9 := @Rules.L true wLP3; let wLP10 : ℝ := (10 ^ 10); let vLP11 := @Rules.L true wLP10; let vLP12 := @Rules.Scale.K true 10000000000 1; let vLP13 := @Rules.Scale.K true 2 1; let vLP14 := @Rules.Scale.K true 9765625 1; let vLP15 := @Rules.Scale.K true 5 1; let vLP16 := @Rules.L true wLP4; let vLP17 := @Rules.L true wLP2; let vLP18 := @Rules.L true K; let vLP19 := @Rules.L true wLP1; let vLP20 := @chainSW (0 : ℝ) (1) K Rules.one_rule (Scale.oneK g); let vLP21 := @Rules.Scale.linear vLP8 (1) false 1 0 Rules.Scale.logTwo; let vLP22 := @RealTerm.eqGe vLP8 (1) vLP21; let vLP23 := @Rules.Scale.K2 true; have lLP24 := linearBound15981870790374341977 vLP15 vLP8 vLP22 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); let vLP25 := @Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true); have lLP26 := linearBound7323668552080256655 vLP14 vLP15 lLP24 vLP25; let vLP27 := @Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true); have lLP28 := linearBound12257532415795490489 vLP12 vLP13 vLP14 (@chainWW (1) vLP8 vLP13 vLP22 (@RealTerm.eqGe vLP13 vLP8 vLP23)) lLP26 vLP27; let vLP29 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP30 := @Rules.Scale.liftUnit true wLP10 false 10000000000 1 vLP29; have lLP31 := linearBound12936076637513486913 vLP11 vLP12 lLP28 vLP30; have lLP32 := linearBound65085994082540919 wLP10 Rules.one_rule (@Rules.Scale.linear wLP10 (1) false 10000000000 0 vLP29); let vLP33 := @liftLe true wLP10 B g.hB lLP32; have lLP34 := linearBound15782057639392457543 vLP7 vLP11 lLP31 vLP33; have lLP35 := linearBound875593524144348444 vLP9 vLP7 lLP34 ((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.2.1); let vLP36 := @Rules.L true (1); let vLP37 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP3 K).1) (((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP10 B lLP32 g.hB)) vLP20; let vLP38 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP3 K).2.2.2.2.2.2.2.2.2.2.1) vLP37; have lLP39 := linearBound5838230160214779499 vLP16 vLP9 vLP18 lLP35 (@chainWW (0 : ℝ) vLP36 vLP18 (@RealTerm.eqGe vLP36 (0 : ℝ) (@Rules.log_one_rule true)) (@liftLe true (1) K (Scale.oneK g) Rules.one_rule)) vLP38; let vLP40 := @RealTerm.weaken (0 : ℝ) wLP4 vLP37; have lLP41 := linearBound8128271667086897772 wLP4 vLP16 lLP39 (((Transcendence.Arith.Scl.Rules.log_rules true wLP4).2.1) vLP40); let vLP42 := @Asym.realNLe wLP2 wLP4 hLP5; let vLP43 := @Rules.add_rule wLP1 (1); have lLP44 := linearBound3917392293747654918 wLP1 wLP2 (@chainSW (5479424 * (1)) wLP4 wLP2 lLP41 (@RealTerm.weaken wLP4 wLP2 vLP42)) vLP43; have lLP45 := linearBound3713160824895058506 wLP1 lLP44 Rules.one_rule; have lLP46 := linearBound11942977075264077321 wLP1 lLP44 Rules.one_rule; have lLP47 := linearBound1067645308095894131 wLP2 wLP1 vLP43 lLP46; have lLP48 := linearBound1499488599673080162 vLP6 vLP7 vLP8 vLP9 vLP11 vLP12 vLP13 vLP14 vLP15 vLP16 vLP17 vLP18 vLP19 (@liftLe true wLP0 B a.hT' (@RealTerm.notLe wLP0 (0 : ℝ) (@revLe (@RealTerm.le wLP0 (0 : ℝ)) wLP1 (0 : ℝ) (((Transcendence.Arith.Scl.Rules.mul_rules true K wLP0).2.2.2.2.2.1) (@RealTerm.weaken (0 : ℝ) K vLP20)) lLP45))) Rules.one_rule vLP21 ((Transcendence.Arith.Scl.Rules.npowLit true B (3) (Eq.refl true)).2.2.1) vLP30 vLP27 vLP23 vLP25 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) vLP33 (@liftLt true wLP4 wLP2 vLP42 vLP37) vLP38 (((Transcendence.Arith.Scl.Rules.mul_rules true K wLP0).2.2.2.2.2.2.2.2.2.2.1) lLP45) (@Rules.compareLe true false false 0 1 wLP2 wLP1 (@chainWS (0 : ℝ) wLP4 wLP2 vLP40 vLP42) lLP47); lLP48)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma norm_mult : ‖a.mult‖ ≤ exp (exp^[2] K) := by
  refine (norm_mul_le ..).trans ((mul_le_mul (norm_pow_le ..) (a.norm_code g _)
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [norm_X, one_pow, one_mul]
  change _ ≤ exp (exp (exp K))
  exact (let wLP0 : ℝ := (K * B); let wLP1 : ℝ := (wLP0 + 1); let wLP2 : ℝ := (exp K); let wLP3 : ℝ := (exp wLP2); let wLP4 : ℝ := (exp wLP3); (@Classical.byContradiction (wLP1 ≤ wLP4) (fun (hLP5 : (¬wLP1 ≤ wLP4)) => let vLP6 := @Rules.L false K; let vLP7 := @Rules.L false (2); let vLP8 := @Rules.L false wLP4; let vLP9 := @Rules.L false wLP3; let vLP10 := @Rules.L false wLP2; let vLP11 := @Rules.L false wLP1; let vLP12 := @Rules.L false B; let vLP13 := @Rules.L false wLP0; let wLP14 : ℝ := (10 ^ 10); let vLP15 := @Rules.Scale.linear wLP14 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10)); have lLP16 := linearBound65085994082540919 wLP14 Rules.one_rule vLP15; let vLP17 := @chainSW (0 : ℝ) wLP14 B lLP16 g.hB; let vLP18 := @chainSW (0 : ℝ) B K vLP17 (Scale.BK g); let vLP19 := @Asym.realNLe wLP1 wLP4 hLP5; let vLP20 := @liftLt false wLP4 wLP1 vLP19 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).1); let vLP21 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP3).2.1) (@RealTerm.weaken (0 : ℝ) wLP3 ((Transcendence.Arith.Scl.Rules.exp_false wLP2).1)); let vLP22 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP2).2.1) (@RealTerm.weaken (0 : ℝ) wLP2 ((Transcendence.Arith.Scl.Rules.exp_false K).1)); let vLP23 := @Rules.L false (1); have lLP24 := linearBound17793059364664089148 vLP7 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP25 := @chainWW (10000000000 * (1)) K vLP10 (@chainWW (10000000000 * (1)) B K (@chainWW (10000000000 * (1)) wLP14 B (@RealTerm.eqGe wLP14 (10000000000 * (1)) vLP15) g.hB) (Scale.BK g)) (@RealTerm.eqGe vLP10 K ((Transcendence.Arith.Scl.Rules.exp_false K).2)); have lLP26 := linearBound17619565904403732664 vLP23 vLP7 vLP10 (@RealTerm.eqLe vLP23 (0 : ℝ) (@Rules.log_one_rule false)) lLP24 vLP25 Rules.one_rule; let vLP27 := @chainWS (0 : ℝ) wLP4 wLP1 (@RealTerm.weaken (0 : ℝ) wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).1)) vLP19; let vLP28 := @Rules.add_rule wLP0 (1); have lLP29 := linearBound3570190404458065528 wLP2 vLP10 vLP25 vLP22; have lLP30 := linearBound1817558996856708669 wLP3 vLP9 (@chainSW (655359998951424 * (1)) wLP2 vLP9 lLP29 (@RealTerm.eqGe vLP9 wLP2 ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2))) vLP21; have lLP31 := linearBound16512790459452012654 wLP1 vLP11 (@chainSW (42949672891279474688 * (1)) vLP8 vLP11 (@chainSW (42949672891279474688 * (1)) wLP3 vLP8 lLP30 (@RealTerm.eqGe vLP8 wLP3 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).2))) (@RealTerm.weaken vLP8 vLP11 vLP20)) (((Transcendence.Arith.Scl.Rules.log_rules false wLP1).2.1) (@RealTerm.weaken (0 : ℝ) wLP1 vLP27)); have lLP32 := linearBound5246783460159615825 wLP0 wLP1 lLP31 vLP28; have lLP33 := linearBound16560473636135439509 wLP0 lLP32 Rules.one_rule; have lLP34 := linearBound1067645308095894131 wLP1 wLP0 vLP28 lLP33; have lLP35 := linearBound8324532173568174473 vLP6 K vLP7 B vLP8 wLP3 vLP9 wLP2 vLP10 vLP11 vLP12 vLP13 (((Transcendence.Arith.Scl.Rules.log_rules false K).2.1) (@RealTerm.weaken (0 : ℝ) K vLP18)) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (Scale.BK g) ((Transcendence.Arith.Scl.Rules.exp_false wLP3).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) ((Transcendence.Arith.Scl.Rules.exp_false K).2) vLP20 vLP21 vLP22 (((Transcendence.Arith.Scl.Rules.log_rules false B).2.1) (@RealTerm.weaken (0 : ℝ) B vLP17)) (((Transcendence.Arith.Scl.Rules.mul_rules false K B).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false K B).1) vLP18 vLP17)) (@RealTerm.notLe wLP2 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP2 (18446744073709551616 * (1))) vLP10 (vLP23 + (64 * vLP7)) (@Rules.compareLe false false false 0 64 wLP2 (1) ((Transcendence.Arith.Scl.Rules.exp_false K).1)) lLP26)) (@Rules.compareLe false false false 0 1 wLP1 wLP0 vLP27 lLP34); lLP35)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma card_axis : Fintype.card a.Axis ≤ exp^[2] K := by
  rw [Fintype.card_option, Fintype.card_sigma, Nat.cast_add_one, Nat.cast_sum]
  simp only [Fintype.card_fin]
  refine (add_le_add (Finset.sum_le_sum fun i _ => a.len_le' g i) le_rfl).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ ≤ exp (exp K)
  exact (let wLP0 : ℕ := (Fintype.card a.ι); let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := (K * B); let wLP3 : ℝ := (wLP2 + 1); let wLP4 : ℝ := (wLP1 * wLP3); let wLP5 : ℝ := (wLP4 + 1); let wLP6 : ℝ := (exp K); let wLP7 : ℝ := (exp wLP6); (@Classical.byContradiction (wLP5 ≤ wLP7) (fun (hLP8 : (¬wLP5 ≤ wLP7)) => let vLP9 := @Rules.L false wLP3; let vLP10 := @Rules.L false wLP2; let vLP11 := @Rules.L false (2); let wLP12 : ℝ := wLP0.cast; let vLP13 := @Rules.L false wLP7; let vLP14 := @Rules.L false wLP6; let vLP15 := @Rules.L false wLP5; let vLP16 := @Rules.L false wLP12; let vLP17 := @Rules.L false B; let vLP18 := @Rules.L false K; let vLP19 := @Rules.L false wLP4; let wLP20 : ℝ := (10 ^ 10); let vLP21 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP22 := @Rules.Scale.linear wLP20 (1) false 10000000000 0 vLP21; have lLP23 := linearBound65085994082540919 wLP20 Rules.one_rule vLP22; let vLP24 := @chainSW (0 : ℝ) wLP20 B lLP23 g.hB; let vLP25 := @chainSW (0 : ℝ) B K vLP24 (Scale.BK g); let vLP26 := ((Transcendence.Arith.Scl.Rules.mul_rules false K B).1) vLP25 vLP24; let vLP27 := @Rules.add_rule wLP2 (1); have lLP28 := linearBound3475387689998181290 wLP3 wLP2 vLP26 (@RealTerm.weaken (0 : ℝ) (1) Rules.one_rule) vLP27; let vLP29 := @Rules.L false wLP20; let vLP30 := @Rules.Scale.K false 10000000000 1; let vLP31 := @Rules.Scale.K false 2 1; let vLP32 := @Rules.Scale.K false 9765625 1; have lLP33 := linearBound14098799684080148085 vLP31 vLP11 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP34 := @Rules.Scale.K false 5 1; have lLP35 := linearBound6497414349204489324 vLP34 vLP11 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP36 := linearBound1737373841077408677 vLP32 vLP34 lLP35 (@Rules.Scale.Kpower false 9765625 10 5 (Eq.refl true)); have lLP37 := linearBound9084418815546127095 vLP30 vLP31 vLP32 lLP33 lLP36 (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)); have lLP38 := linearBound3531707819143201180 vLP29 vLP30 lLP37 (@Rules.Scale.liftUnit false wLP20 false 10000000000 1 vLP21); have lLP39 := linearBound12693047097452605422 vLP17 vLP29 lLP38 (@liftLe false wLP20 B g.hB lLP23); have lLP40 := linearBound12693047097452605422 vLP18 vLP17 lLP39 (@liftLe false B K (Scale.BK g) vLP24); let vLP41 := ((Transcendence.Arith.Scl.Rules.mul_rules false K B).2.2.2.2.2.2.2.2.2.2.1) vLP26; have lLP42 := linearBound16379250029558036636 vLP10 vLP18 vLP17 lLP40 lLP39 vLP41; have lLP43 := linearBound3430125991414802197 wLP2 vLP10 lLP42 (((Transcendence.Arith.Scl.Rules.log_rules false wLP2).2.1) (@RealTerm.weaken (0 : ℝ) wLP2 vLP26)); have lLP44 := linearBound6993790565203437267 wLP2 lLP43 Rules.one_rule; have lLP45 := linearBound1067645308095894131 wLP3 wLP2 vLP27 lLP44; let vLP46 := @Asym.realNLe wLP5 wLP7 hLP8; let vLP47 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP6).2.1) (@RealTerm.weaken (0 : ℝ) wLP6 ((Transcendence.Arith.Scl.Rules.exp_false K).1)); let vLP48 := @chainWW (10000000000 * (1)) K vLP14 (@chainWW (10000000000 * (1)) B K (@chainWW (10000000000 * (1)) wLP20 B (@RealTerm.eqGe wLP20 (10000000000 * (1)) vLP22) g.hB) (Scale.BK g)) (@RealTerm.eqGe vLP14 K ((Transcendence.Arith.Scl.Rules.exp_false K).2)); have lLP49 := linearBound3570190404458065528 wLP6 vLP14 vLP48 vLP47; let vLP50 := @RealTerm.weaken (0 : ℝ) wLP7 ((Transcendence.Arith.Scl.Rules.exp_false wLP6).1); have lLP51 := linearBound1817558996856708669 wLP7 vLP13 (@chainSW (655359998951424 * (1)) wLP6 vLP13 lLP49 (@RealTerm.eqGe vLP13 wLP6 ((Transcendence.Arith.Scl.Rules.exp_false wLP6).2))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP7).2.1) vLP50); let vLP52 := @Rules.add_rule wLP4 (1); have lLP53 := linearBound14334340617147332953 wLP4 wLP5 (@chainSW (42949672891279474688 * (1)) wLP7 wLP5 lLP51 (@RealTerm.weaken wLP7 wLP5 vLP46)) vLP52; have lLP54 := linearBound8137181481580703720 wLP4 lLP53 Rules.one_rule; let vLP55 := @Rules.L false (1); have lLP56 := linearBound17793059364664089148 vLP11 Transcendence.Arith.Scl.Rules.log_two_false.2; have lLP57 := linearBound17619565904403732664 vLP55 vLP11 vLP14 (@RealTerm.eqLe vLP55 (0 : ℝ) (@Rules.log_one_rule false)) lLP56 vLP48 Rules.one_rule; have lLP58 := linearBound4230131424215383302 wLP4 lLP53 Rules.one_rule; have lLP59 := linearBound1067645308095894131 wLP5 wLP4 vLP52 lLP58; have lLP60 := linearBound14831586580399508610 vLP9 vLP10 vLP11 wLP12 B K vLP13 wLP6 vLP14 vLP15 vLP16 vLP17 vLP18 vLP19 (@Rules.compareLe false false false 0 1 wLP3 wLP2 lLP28 lLP45) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 a.card (Scale.BK g) ((Transcendence.Arith.Scl.Rules.exp_false wLP6).2) ((Transcendence.Arith.Scl.Rules.exp_false K).2) (@liftLt false wLP7 wLP5 vLP46 ((Transcendence.Arith.Scl.Rules.exp_false wLP6).1)) vLP47 ((Transcendence.Arith.Scl.Rules.log_rules false wLP12).2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP0).1) (((Transcendence.Arith.Scl.Rules.log_rules false B).2.1) (@chainWW (0 : ℝ) wLP12 B ((Transcendence.Arith.Scl.Rules.nat_rules wLP0).1) a.card)) (((Transcendence.Arith.Scl.Rules.log_rules false K).2.1) (@RealTerm.weaken (0 : ℝ) K vLP25)) vLP41 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP3).2.2.2.2.2.2.2.2.2.2.1) lLP54) (@RealTerm.notLe wLP6 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP6 (18446744073709551616 * (1))) vLP14 (vLP55 + (64 * vLP11)) (@Rules.compareLe false false false 0 64 wLP6 (1) ((Transcendence.Arith.Scl.Rules.exp_false K).1)) lLP57)) (@Rules.compareLe false false false 0 1 wLP5 wLP4 (@chainWS (0 : ℝ) wLP7 wLP5 vLP50 vLP46) lLP59); lLP60)))

omit g in

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma signed {z b : ℤ} {n : ℕ} (hb : 0 ≤ b) (h : |z| < b ^ n) :
    ∃ d : Fin n → ℤ, (∑ i, d i * b ^ i.val) = z ∧ ∀ i, |d i| ≤ b := by
  lift b to ℕ using hb
  have h' : z.natAbs < b ^ n := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Nat.cast_pow]
    exact h
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨z.natAbs, h'⟩ : Fin (b ^ n))
  refine ⟨fun i => z.sign * (c i).val, ?_, fun i => ?_⟩
  · have e : ∑ i, (c i).val * b ^ i.val = z.natAbs := by
      rw [← finFunctionFinEquiv_apply, hc]
    simp only [mul_assoc, ← Finset.mul_sum]
    refine Eq.trans ?_ (Int.sign_mul_natAbs _)
    rw [← e]
    push_cast
    rfl
  · have hi : ((c i).val : ℤ) ≤ b := by exact_mod_cast (c i).isLt.le
    rcases Int.sign_trichotomy z with h | h | h <;> simp [h, hi]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma fits (i : a.ι) : |a.z₀ (some i)| < a.z₀ none ^ a.len i := by
  have h : K * a.size (some i) < a.len i := by
    rw [len, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  rw [size, sizes, ← mul_div_assoc, div_lt_iff₀ g.Hpos, mul_comm K,
    ← lt_div_iff₀ g.Kpos, mul_div_assoc] at h
  rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_pow]
  refine (Real.le_exp_log _).trans_lt ?_
  rw [Real.log_abs]
  refine (Real.exp_lt_exp.mpr h).trans_le ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le a.base.1 _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma target :
    ∃ x, a.decode x = a.z₀ ∧ ∀ j, |(x j : ℝ)| ≤ 2 * exp (H / K) := by
  have hb := a.base_pos.le
  choose d hd small using fun i => signed (by exact_mod_cast hb) (a.fits g i)
  let x : a.Axis → ℤ := fun v => v.elim (a.z₀ none) (fun p => d p.1 p.2)
  refine ⟨x, funext ?_, fun j => le_trans ?_ a.base.2⟩
  · rintro (_ | i)
    · exact a.decode_none x
    · simp only [decode, code, Option.elim_some, Digits.poly, map_sum, map_mul, map_pow, eval_X]
      exact hd i
  · rcases j with _ | ⟨i, k⟩
    · exact (abs_of_nonneg hb).le
    · exact_mod_cast small i k

omit g in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma eval_congr {σ : Type} {x y : σ → ℤ} {q : ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD q]) (f : MvPolynomial σ ℤ) :
    eval x f ≡ eval y f [ZMOD q] := by
  induction f using MvPolynomial.induction_on with
  | C => rw [eval_C, eval_C]
  | add _ _ hf hg => rw [map_add, map_add]; exact hf.add hg
  | mul_X _ i hf => rw [map_mul, map_mul, eval_X, eval_X]; exact hf.mul (h i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) : a.Axis → ℤ :=
  fun v => x v + v.elim 0 (fun p => if p.2.val = 0 then t p.1 else 0)

omit g in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma decode_adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) (i : a.ι) :
    a.decode (a.adjust x t) (some i) = a.decode x (some i) + t i := by
  have : NeZero (a.len i) := ⟨Nat.succ_ne_zero _⟩
  simp [decode, code, Digits.poly, adjust, add_mul, Finset.sum_add_distrib, ite_mul]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma size_decode {x : a.Axis → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (i) :
    ‖a.decode x i‖ ≤ exp (exp K * J) := by
  have hj := zero_le_one.trans hJ
  refine (norm_eval_le_pow (Real.one_le_exp (by positivity)) hx _).trans ?_
  refine (mul_le_mul_of_nonneg_right (a.norm_code g i) (by positivity)).trans ?_
  exact (let wLP0 : ℝ := (K * B); let wLP1 : ℝ := (wLP0 + 1); let wLP2 : ℝ := (K ^ 2); let wLP3 : ℝ := (wLP2 * J); let wLP4 : ℝ := (exp wLP3); let wLP5 : ℕ := ((a.code i).totalDegree); let wLP6 : ℝ := (wLP4 ^ wLP5); let wLP7 : ℝ := (wLP1 * wLP6); let wLP8 : ℝ := (exp K); let wLP9 : ℝ := (wLP8 * J); let wLP10 : ℝ := (exp wLP9); (@Classical.byContradiction (wLP7 ≤ wLP10) (fun (hLP11 : (¬wLP7 ≤ wLP10)) => let wLP12 : ℕ := ((a.code i).totalDegree); let wLP13 : ℝ := wLP12.cast; let vLP14 := @Rules.L false wLP13; let vLP15 := @Rules.L false wLP1; let vLP16 := @Rules.L false (2); let wLP17 : ℝ := (10 ^ 10); let vLP18 := @Rules.L false wLP8; let vLP19 := @Rules.L false wLP4; let vLP20 := @Rules.L false vLP19; let vLP21 := @Rules.L false wLP3; let vLP22 := @Rules.L false wLP2; let vLP23 := @Rules.L false K; let vLP24 := @Rules.L false wLP9; let vLP25 := @Rules.L false J; let vLP26 := @Rules.L false B; let vLP27 := @Rules.L false wLP0; let wLP28 : ℝ := wLP5.cast; let vLP29 := @HMul.hMul ℝ ℝ ℝ instHMul wLP28 vLP19; let vLP30 := @Rules.L false vLP29; let vLP31 := @Rules.L false (1); let vLP32 := @Rules.log_one_rule false; let vLP33 := @RealTerm.eqGe vLP31 (0 : ℝ) vLP32; have lLP34 := linearBound5811928107307658890 vLP16 (@RealTerm.weaken (0 : ℝ) (1) Rules.one_rule) Transcendence.Arith.Scl.Rules.log_two_false.1; let vLP35 := @Rules.L false wLP17; let vLP36 := @Rules.Scale.K false 10000000000 1; let vLP37 := @Rules.Scale.K false 2 1; let vLP38 := @Rules.Scale.K false 9765625 1; have lLP39 := linearBound14098799684080148085 vLP37 vLP16 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP40 := @Rules.Scale.K false 5 1; have lLP41 := linearBound6497414349204489324 vLP40 vLP16 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP42 := linearBound1737373841077408677 vLP38 vLP40 lLP41 (@Rules.Scale.Kpower false 9765625 10 5 (Eq.refl true)); have lLP43 := linearBound9084418815546127095 vLP36 vLP37 vLP38 lLP39 lLP42 (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)); let vLP44 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP45 := linearBound3531707819143201180 vLP35 vLP36 lLP43 (@Rules.Scale.liftUnit false wLP17 false 10000000000 1 vLP44); let vLP46 := @Rules.Scale.linear wLP17 (1) false 10000000000 0 vLP44; have lLP47 := linearBound65085994082540919 wLP17 Rules.one_rule vLP46; have lLP48 := linearBound12693047097452605422 vLP26 vLP35 lLP45 (@liftLe false wLP17 B g.hB lLP47); let vLP49 := @chainSW (0 : ℝ) wLP17 B lLP47 g.hB; have lLP50 := linearBound12693047097452605422 vLP23 vLP26 lLP48 (@liftLe false B K (Scale.BK g) vLP49); let vLP51 := @chainSW (0 : ℝ) B K vLP49 (Scale.BK g); let vLP52 := ((Transcendence.Arith.Scl.Rules.mul_rules false K B).1) vLP51 vLP49; let vLP53 := ((Transcendence.Arith.Scl.Rules.mul_rules false K B).2.2.2.2.2.2.2.2.2.2.1) vLP52; have lLP54 := linearBound16379250029558036636 vLP27 vLP23 vLP26 lLP50 lLP48 vLP53; have lLP55 := linearBound3430125991414802197 wLP0 vLP27 lLP54 (((Transcendence.Arith.Scl.Rules.log_rules false wLP0).2.1) (@RealTerm.weaken (0 : ℝ) wLP0 vLP52)); let vLP56 := @Rules.add_rule wLP0 (1); have lLP57 := linearBound18061867196657910458 wLP1 wLP0 lLP55 vLP56; have lLP58 := linearBound659475876085337279 wLP1 lLP57 Rules.one_rule; have lLP59 := linearBound1758726008953809136 vLP15 vLP31 vLP16 vLP33 (@RealTerm.weaken (0 : ℝ) vLP16 lLP34) (@Rules.compareLt false false false 20 0 (1) wLP1 Rules.one_rule lLP58); let vLP60 := @chainSW (0 : ℝ) (1) J Rules.one_rule hJ; let vLP61 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 J).1) ((Transcendence.Arith.Scl.Rules.exp_false K).1) vLP60; let vLP62 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 J).2.2.2.2.2.2.2.2.2.2.1) vLP61; let vLP63 := ((Transcendence.Arith.Scl.Rules.log_rules false B).2.1) (@RealTerm.weaken (0 : ℝ) B vLP49); let vLP64 := ((Transcendence.Arith.Scl.Rules.log_rules false K).2.1) (@RealTerm.weaken (0 : ℝ) K vLP51); let vLP65 := @RealTerm.le wLP1 (0 : ℝ); let vLP66 := @Asym.realNLe wLP7 wLP10 hLP11; let vLP67 := @chainWS (0 : ℝ) wLP10 wLP7 (@RealTerm.weaken (0 : ℝ) wLP10 ((Transcendence.Arith.Scl.Rules.exp_false wLP9).1)) vLP66; have lLP68 := linearBound6993790565203437267 wLP0 lLP55 Rules.one_rule; have lLP69 := linearBound1067645308095894131 wLP1 wLP0 vLP56 lLP68; let vLP70 := @Rules.compareLe false false false 0 1 wLP1 wLP0 (@RealTerm.notLe wLP1 (0 : ℝ) (@revLe vLP65 wLP7 (0 : ℝ) (@skipGuard vLP65 (@RealTerm.le (0 : ℝ) wLP6) (@RealTerm.le wLP7 (0 : ℝ)) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP6).2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.pow_rules false wLP4 wLP5).1) (@RealTerm.weaken (0 : ℝ) wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).1)))) vLP67)) lLP69; let vLP71 := @Rules.L false wLP10; let vLP72 := @Rules.L false wLP6; let vLP73 := @Rules.L false wLP7; let vLP74 := @liftLe false (1) J hJ Rules.one_rule; let vLP75 := @liftLt false wLP10 wLP7 vLP66 ((Transcendence.Arith.Scl.Rules.exp_false wLP9).1); let vLP76 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP1 wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP67; let vLP77 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP9).2.1) (@RealTerm.weaken (0 : ℝ) wLP9 vLP61); have lLP78 := linearBound17793059364664089148 vLP16 Transcendence.Arith.Scl.Rules.log_two_false.2; have lLP79 := linearBound14461443220003268532 vLP24 vLP18 vLP25 (@chainWW (10000000000 * (1)) K vLP18 (@chainWW (10000000000 * (1)) B K (@chainWW (10000000000 * (1)) wLP17 B (@RealTerm.eqGe wLP17 (10000000000 * (1)) vLP46) g.hB) (Scale.BK g)) (@RealTerm.eqGe vLP18 K ((Transcendence.Arith.Scl.Rules.exp_false K).2))) (@chainWW (0 : ℝ) vLP31 vLP25 vLP33 vLP74) vLP62; have lLP80 := linearBound17619565904403732664 vLP31 vLP16 vLP24 (@RealTerm.eqLe vLP31 (0 : ℝ) vLP32) lLP78 lLP79 Rules.one_rule; let vLP81 := @RealTerm.notLe wLP9 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP9 (18446744073709551616 * (1))) vLP24 (vLP31 + (64 * vLP16)) (@Rules.compareLe false false false 0 64 wLP9 (1) vLP61) lLP80); have lLP82 := linearBound17008519791655624348 vLP29 vLP16 vLP31 B K vLP71 wLP9 vLP72 vLP18 vLP25 vLP73 vLP15 vLP24 vLP26 vLP23 vLP27 Transcendence.Arith.Scl.Rules.log_two_false.2 Rules.one_rule vLP32 (Scale.BK g) ((Transcendence.Arith.Scl.Rules.exp_false wLP9).2) ((Transcendence.Arith.Scl.Rules.pow_rules false wLP4 wLP5).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false K).2) vLP74 vLP75 vLP76 vLP62 vLP63 vLP77 vLP64 vLP53 vLP81 vLP70; let wLP83 : ℝ := (Transcendence.Arith.Scl.Rules.L false wLP4); have lLP84 := linearBound13537241560423904021 wLP9 vLP29 vLP31 vLP25 vLP16 B K vLP71 vLP72 vLP18 vLP73 vLP15 vLP24 vLP26 vLP23 vLP27 vLP74 Rules.one_rule vLP32 Transcendence.Arith.Scl.Rules.log_two_false.2 (Scale.BK g) ((Transcendence.Arith.Scl.Rules.exp_false wLP9).2) ((Transcendence.Arith.Scl.Rules.pow_rules false wLP4 wLP5).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false K).2) vLP75 vLP76 vLP62 vLP63 vLP77 vLP64 vLP53 vLP81 vLP70; have lLP85 := linearBound6291222451538495537 vLP14 vLP15 vLP16 wLP17 B K vLP18 vLP20 vLP21 vLP22 vLP23 vLP24 vLP25 vLP26 vLP27 vLP30 (@Rules.weak_le false wLP13 wLP1 (degree_code' a g i) ((Transcendence.Arith.Scl.Rules.nat_rules wLP12).1) (@RealTerm.weaken (0 : ℝ) vLP15 lLP59)) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 g.hB (Scale.BK g) vLP46 ((Transcendence.Arith.Scl.Rules.exp_false K).2) (@Rules.compareEq false vLP19 wLP3 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).2)) ((Transcendence.Arith.Scl.Rules.npowLit false K (2) (Eq.refl true)).2.2.1) vLP62 vLP63 vLP64 vLP53 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP2 J).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP2 J).1) (((Transcendence.Arith.Scl.Rules.npowLit false K (2) (Eq.refl true)).2.1) vLP51) vLP60)) vLP70 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP28 wLP83).2.2.2.2.2.2.2.2.2.2.1) lLP82) (@Rules.compareLe false false false 0 1 wLP9 vLP29 vLP61 lLP84); lLP85)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma size_adjust {x : a.Axis → ℤ} {z : Option a.ι → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (hz : ∀ i, ‖z i‖ ≤ exp (K ^ 2 * J)) (v) :
    ‖a.adjust x (fun i => z (some i) - a.decode x (some i)) v‖ ≤ exp (exp^[2] K * J) := by
  have room : exp (K ^ 2 * J) + (exp (K ^ 2 * J) + exp (exp K * J)) ≤
      exp (exp (exp K) * J) := by
    exact (let wLP0 : ℝ := (K ^ 2); let wLP1 : ℝ := (wLP0 * J); let wLP2 : ℝ := (exp wLP1); let wLP3 : ℝ := (exp K); let wLP4 : ℝ := (wLP3 * J); let wLP5 : ℝ := (exp wLP4); let wLP6 : ℝ := (wLP2 + wLP5); let wLP7 : ℝ := (wLP2 + wLP6); let wLP8 : ℝ := (exp wLP3); let wLP9 : ℝ := (wLP8 * J); let wLP10 : ℝ := (exp wLP9); (@Classical.byContradiction (wLP7 ≤ wLP10) (fun (hLP11 : (¬wLP7 ≤ wLP10)) => let vLP12 := @Rules.L false wLP2; let vLP13 := @Rules.L false wLP5; let vLP14 := @chainSW (0 : ℝ) (1) J Rules.one_rule hJ; let vLP15 := @Rules.L false wLP4; let vLP16 := @Rules.L false wLP1; let vLP17 := @Rules.L false (2); let vLP18 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 J).1) ((Transcendence.Arith.Scl.Rules.exp_false K).1) vLP14; let wLP19 : ℝ := (10 ^ 10); let vLP20 := @Rules.L false wLP3; let vLP21 := @Rules.L false wLP0; let vLP22 := @Rules.L false K; let vLP23 := @Rules.L false J; let vLP24 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); let vLP25 := @Rules.Scale.linear wLP19 (1) false 10000000000 0 vLP24; let vLP26 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 J).2.2.2.2.2.2.2.2.2.2.1) vLP18; have lLP27 := linearBound65085994082540919 wLP19 Rules.one_rule vLP25; let vLP28 := @chainSW (0 : ℝ) wLP19 B lLP27 g.hB; let vLP29 := @chainSW (0 : ℝ) B K vLP28 (Scale.BK g); let vLP30 := ((Transcendence.Arith.Scl.Rules.npowLit false K (2) (Eq.refl true)).2.1) vLP29; have lLP31 := linearBound17066125740806413985 vLP16 vLP17 vLP15 wLP19 B K vLP20 vLP21 vLP22 vLP23 g.hB Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (Scale.BK g) vLP25 ((Transcendence.Arith.Scl.Rules.exp_false K).2) ((Transcendence.Arith.Scl.Rules.npowLit false K (2) (Eq.refl true)).2.2.1) vLP26 (((Transcendence.Arith.Scl.Rules.log_rules false K).2.1) (@RealTerm.weaken (0 : ℝ) K vLP29)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP0 J).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP0 J).1) vLP30 vLP14)); let vLP32 := @RealTerm.notLe wLP4 (256 * wLP1) (@revLe (@RealTerm.le wLP4 (256 * wLP1)) vLP15 (vLP16 + (8 * vLP17)) (@Rules.compareLe false false false 0 8 wLP4 wLP1 vLP18) lLP31); let vLP33 := @Rules.add_rule wLP2 wLP5; let vLP34 := @Rules.L false wLP6; have lLP35 := linearBound7765831755110475137 wLP6 wLP2 wLP5 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1) (@RealTerm.weaken (0 : ℝ) wLP5 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).1)) vLP33; let vLP36 := @Rules.L false (1); let vLP37 := @Rules.L false wLP10; let vLP38 := @Rules.L false wLP8; let vLP39 := @Rules.L false wLP7; let vLP40 := @Rules.L false wLP9; let vLP41 := @Rules.log_one_rule false; let vLP42 := @Asym.realNLe wLP7 wLP10 hLP11; let vLP43 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 J).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP3).1) vLP14; let vLP44 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 J).2.2.2.2.2.2.2.2.2.2.1) vLP43; have lLP45 := linearBound17793059364664089148 vLP17 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP46 := @Rules.L false B; let vLP47 := @Rules.L false wLP19; let vLP48 := @Rules.Scale.K false 10000000000 1; let vLP49 := @Rules.Scale.K false 2 1; let vLP50 := @Rules.Scale.K false 9765625 1; have lLP51 := linearBound14098799684080148085 vLP49 vLP17 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP52 := @Rules.Scale.K false 5 1; have lLP53 := linearBound6497414349204489324 vLP52 vLP17 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP54 := linearBound1737373841077408677 vLP50 vLP52 lLP53 (@Rules.Scale.Kpower false 9765625 10 5 (Eq.refl true)); have lLP55 := linearBound9084418815546127095 vLP48 vLP49 vLP50 lLP51 lLP54 (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)); have lLP56 := linearBound3531707819143201180 vLP47 vLP48 lLP55 (@Rules.Scale.liftUnit false wLP19 false 10000000000 1 vLP24); have lLP57 := linearBound12693047097452605422 vLP46 vLP47 lLP56 (@liftLe false wLP19 B g.hB lLP27); have lLP58 := linearBound12693047097452605422 vLP22 vLP46 lLP57 (@liftLe false B K (Scale.BK g) vLP28); have lLP59 := linearBound10569073033453427164 vLP21 vLP22 lLP58 ((Transcendence.Arith.Scl.Rules.npowLit false K (2) (Eq.refl true)).2.2.1); have lLP60 := linearBound11805576535911779601 vLP36 vLP17 vLP21 (@RealTerm.eqLe vLP36 (0 : ℝ) vLP41) lLP45 lLP59 Rules.one_rule; let vLP61 := @RealTerm.notLe wLP0 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP0 (18446744073709551616 * (1))) vLP21 (vLP36 + (64 * vLP17)) (@Rules.compareLe false false false 0 64 wLP0 (1) vLP30) lLP60); have lLP62 := linearBound16413960987493410544 wLP7 wLP6 wLP5 wLP2 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).1) (@Rules.add_rule wLP2 wLP6) vLP33; let wLP63 : ℝ := (J * wLP3); let wLP64 : ℝ := (wLP3 * 1); let wLP65 : ℝ := (J * wLP64); let wLP66 : ℝ := (J * 1); let vLP67 := @Monomial.Proof.single J; let vLP68 := @Monomial.Proof.single wLP3; let wLP69 : ℝ := (J * wLP0); let wLP70 : ℝ := (wLP0 * 1); let wLP71 : ℝ := (J * wLP70); let vLP72 := @Monomial.Proof.single wLP0; let vLP73 := @RealTerm.notLe wLP3 (256 * wLP0) (@revLe (@RealTerm.le wLP3 (256 * wLP0)) wLP4 (256 * wLP1) (@Project.posLe J wLP3 (256 * wLP0) wLP4 (256 * wLP1) (@Monomial.Proof.join wLP63 wLP4 wLP65 (@Monomial.Proof.merge J wLP3 wLP66 wLP64 wLP65 vLP67 vLP68 (@Monomial.Proof.takeL J (1) wLP64 wLP64 (@Monomial.Proof.left wLP64))) (@Monomial.Proof.merge wLP3 J wLP64 wLP66 wLP65 vLP68 vLP67 (@Monomial.Proof.takeR J wLP64 (1) wLP64 (@Monomial.Proof.right wLP64)))) (@Monomial.Proof.scale J 256 wLP0 wLP1 (@Monomial.Proof.join wLP69 wLP1 wLP71 (@Monomial.Proof.merge J wLP0 wLP66 wLP70 wLP71 vLP67 vLP72 (@Monomial.Proof.takeL J (1) wLP70 wLP70 (@Monomial.Proof.left wLP70))) (@Monomial.Proof.merge wLP0 J wLP70 wLP66 wLP71 vLP72 vLP67 (@Monomial.Proof.takeR J wLP70 (1) wLP70 (@Monomial.Proof.right wLP70))))) vLP14) vLP32); have lLP74 := linearBound14840920871692910485 vLP15 vLP17 vLP40 vLP38 wLP3 vLP20 vLP23 wLP0 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((Transcendence.Arith.Scl.Rules.exp_false wLP3).2) (((Transcendence.Arith.Scl.Rules.log_rules false wLP3).2.1) (@RealTerm.weaken (0 : ℝ) wLP3 ((Transcendence.Arith.Scl.Rules.exp_false K).1))) vLP44 vLP26 vLP61 vLP73; have lLP75 := linearBound10244075481762001975 vLP13 vLP17 vLP34 vLP36 vLP37 wLP9 vLP38 wLP3 wLP4 vLP23 vLP39 vLP40 wLP0 Rules.one_rule vLP41 Transcendence.Arith.Scl.Rules.log_two_false.2 ((Transcendence.Arith.Scl.Rules.exp_false wLP9).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP3).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) (@liftLe false (1) J hJ Rules.one_rule) (@liftLt false wLP10 wLP7 vLP42 ((Transcendence.Arith.Scl.Rules.exp_false wLP9).1)) vLP44 (((Transcendence.Arith.Scl.Rules.log_rules false wLP9).2.1) (@RealTerm.weaken (0 : ℝ) wLP9 vLP43)) vLP61 (@Rules.compareLt false false false 0 1 wLP7 wLP6 (@chainWS (0 : ℝ) wLP10 wLP7 (@RealTerm.weaken (0 : ℝ) wLP10 ((Transcendence.Arith.Scl.Rules.exp_false wLP9).1)) vLP42) lLP62) vLP73 (@RealTerm.notLe wLP9 (256 * wLP4) (@revLe (@RealTerm.le wLP9 (256 * wLP4)) vLP40 (vLP15 + (8 * vLP17)) (@Rules.compareLe false false false 0 8 wLP9 wLP4 vLP43) lLP74)); have lLP76 := linearBound10837235886753204393 wLP5 wLP2 wLP6 vLP33 (@RealTerm.notLe wLP6 (2 * wLP5) (@revLe (@RealTerm.le wLP6 (2 * wLP5)) vLP34 (vLP13 + (1 * vLP17)) (@Rules.compareLe false false false 0 1 wLP6 wLP5 lLP35) lLP75)); have lLP77 := linearBound4131944681008756180 wLP1 vLP12 vLP13 wLP4 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP0 J).2.2.2.2.1) ((Transcendence.Arith.Scl.Rules.powEvenRules K (2) (Transcendence.Arith.Scl.Rules.powEven 1)).1) (@RealTerm.weaken (0 : ℝ) J vLP14)) ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) vLP32 (@Rules.compareLe false false false 0 0 wLP5 wLP2 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).1) lLP76); lLP77)))
  refine (norm_add_le ..).trans (le_trans (add_le_add (hx v) ?_) room)
  rcases v with _ | ⟨i, j⟩
  · rw [Option.elim_none, norm_zero]
    positivity
  rw [Option.elim_some]
  split
  · exact (norm_sub_le ..).trans (add_le_add (hz _) (a.size_decode g hJ hx _))
  · rw [norm_zero]
    positivity

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma lift_digits {x₀ : a.Axis → ℤ} (hx₀ : a.decode x₀ = a.z₀)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ a.e) :
    ∃ y, a.label (a.decode y) ∧ (∀ v, (ℓ : ℤ) ^ a.s ∣ y v - x₀ v) ∧
      ∀ v, |(y v : ℝ)| ≤ exp (exp^[2] K * liftBound K H ℓ) := by
  obtain ⟨z, good, red, small⟩ := a.lift ℓ hℓ he
  rw [← hx₀] at red

  let q := (ℓ : ℤ) ^ a.s
  let x : a.Axis → ℤ := fun v => v.elim (z none) (fun _ => x₀ v % q)
  have xb : x none ≡ x₀ none [ZMOD q] := by
    rw [← a.decode_none x₀]
    exact red none
  have hx (v) : x v ≡ x₀ v [ZMOD q] := by
    cases v
    · exact xb
    · exact Int.mod_modEq ..

  let t (i) := z (some i) - a.decode x (some i)
  have ht (i) : t i ≡ 0 [ZMOD q] := by
    rw [← sub_self (a.decode x₀ (some i))]
    exact (red (some i)).sub (eval_congr hx _)
  have eq : a.decode (a.adjust x t) = z := by
    funext j
    cases j with
    | none => rw [decode_none, adjust, Option.elim_none, add_zero]; rfl
    | some i => rw [decode_adjust]; exact add_sub_cancel ..
  refine ⟨a.adjust x t, eq.symm ▸ good, ?_, ?_⟩
  · intro v
    apply Int.modEq_iff_dvd.mp
    symm
    rw [← add_zero (x₀ v)]
    refine (hx v).add ?_
    rcases v with _ | ⟨i, j⟩
    · rfl
    rw [Option.elim_some]
    split
    · exact ht i
    · rfl
  · intro v
    rw [← Int.norm_eq_abs]
    simp only [← Int.norm_eq_abs] at small
    apply a.size_adjust g (g.one_le_liftBound _) _ small
    rintro (_ | j)
    · exact small none
    · rw [Int.norm_eq_abs]
      exact g.abs_residue hℓ.pos ((a.hs'.trans g.BK).trans
        (le_self_pow₀ g.oneK (by decide))) _

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

end
end

-- Target Splitting

section

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {s p : ℕ} {ι : Type} {D E D' E' : ℝ}

structure DegreeEnergyBounds (D E : ℝ) (f : WP ι s (ZMod p)) : Prop where
  deg : Deg (wt p) (D * lastWeight p s) f
  en : Deg (energy p) (E * lastWeight p s) f

namespace DegreeEnergyBounds

section

variable {f g : WP ι s (ZMod p)}

lemma mono (h : DegreeEnergyBounds D E f) (hd : D ≤ D') (he : E ≤ E') : DegreeEnergyBounds D' E' f :=
  ⟨h.deg.mono (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)),
    h.en.mono (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))⟩

lemma add (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D E g) : DegreeEnergyBounds D E (f + g) :=
  ⟨h.deg.add k.deg, h.en.add k.en⟩

lemma sub (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D E g) : DegreeEnergyBounds D E (f - g) :=
  ⟨h.deg.sub k.deg, h.en.sub k.en⟩

lemma mul (h : DegreeEnergyBounds D E f) (k : DegreeEnergyBounds D' E' g) : DegreeEnergyBounds (D + D') (E + E') (f * g) :=
  ⟨by rw [add_mul]; exact h.deg.mul k.deg,
    by rw [add_mul]; exact h.en.mul k.en⟩

lemma sum {α : Type} [Fintype α] {F : α → WP ι s (ZMod p)}
    (h : ∀ i, DegreeEnergyBounds D E (F i)) : DegreeEnergyBounds D E (∑ i, F i) :=
  ⟨Deg.sum fun i _ => (h i).deg, Deg.sum fun i _ => (h i).en⟩

end

private lemma support_rem {σ : Type} {f : MvPolynomial σ (ZMod p)} {v : σ} {n : ℕ}
    {m : σ →₀ ℕ} (hm : m ∈ (modMonomial f (Finsupp.single v n)).support) :
    m ∈ f.support ∧ m v ≤ n := by
  rw [mem_support_iff] at hm
  have h : ¬ Finsupp.single v n ≤ m := fun h => hm (coeff_modMonomial_of_le f h)
  rw [coeff_modMonomial_of_not_le f h] at hm
  rw [Finsupp.single_le_iff] at h
  exact ⟨mem_support_iff.mpr hm, le_of_not_ge h⟩

variable [NeZero s]

private lemma compare (p : ℕ) (m : Option ι × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m ≤ m (none, 0) +
      (Finsupp.weight (scaledWt p away) m + Finsupp.weight (energy p) m) := by
  classical
  have h : (m (none, 0) : ℝ) = Finsupp.weight (Pi.single (none, 0) 1) m := by
    rw [Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
  rw [h, ← weight_add, ← weight_add]
  apply weight_mono
  rintro ⟨_ | i, k⟩
  · by_cases h : k = 0
    · simp [h, wt, energy, scaledWt, away]
    · have hk : k.val ≠ 0 := by simpa
      simpa [h, energy, scaledWt, away] using
        le_mul_of_one_le_left (wt_nonneg p ((none : Option ι), k))
          (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk))
  · simp [scaledWt, away, energy_nonneg]

private lemma divide {f : (WP (Option ι) s (ZMod p))} (h : DegreeEnergyBounds D E f)
    (ha : Deg (scaledWt p away) (E * lastWeight p s) f) (L : ℕ) :
    ∃ r q : (WP (Option ι) s (ZMod p)), DegreeEnergyBounds (L + (E + E)) E r ∧ DegreeEnergyBounds D E q ∧ f = r + (basePower p s (ι := Option ι) none) ^ L * q := by
  let v := Finsupp.single ((none : Option ι), (0 : Fin s)) (lastWeight p s * L)
  refine ⟨modMonomial f v, divMonomial f v, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro m hm
    obtain ⟨hm', low⟩ := support_rem hm
    rw [add_mul, add_mul, mul_comm (L : ℝ)]
    exact (compare p m).trans
      (add_le_add (by exact_mod_cast low) (add_le_add (ha m hm') (h.en m hm')))
  · exact fun m hm => h.en m (support_rem hm).1
  · exact (h.deg.divMonomial _).mono (sub_le_self _
      (weight_nonneg (wt_nonneg p) _))
  · exact (h.en.divMonomial _).mono (sub_le_self _
      (weight_nonneg (energy_nonneg p) _))
  · rw [basePower, ← pow_mul, X_pow_eq_monomial]
    exact (modMonomial_add_divMonomial f v).symm

lemma split [Fact p.Prime] {f : (WP (Option ι) s (ZMod p))} (h : DegreeEnergyBounds D E f)
    (ha : Deg (scaledWt p away) (E * lastWeight p s) f) (hd : 0 ≤ D) (he : 0 ≤ E) (L : ℕ)
    {x : Option ι → ℤ} (hx : (x none : ZMod p) ≠ 0) :
    ∃ r q : (WP (Option ι) s (ZMod p)), DegreeEnergyBounds (L + (E + E)) E r ∧ DegreeEnergyBounds D E q ∧
      waeval (center p s x) r = 0 ∧ f = r + (basePower p s (ι := Option ι) none) ^ L * q := by
  obtain ⟨r, q, hr, hq, eq⟩ := divide h ha L
  let c := waeval (center p s x) r / (x none : ZMod p) ^ L
  refine ⟨r - C c * (basePower p s (ι := Option ι) none) ^ L, q + C c, hr.sub ?_, hq.add ?_, ?_, ?_⟩
  · have cost : DegreeEnergyBounds L 0 (C c * (basePower p s (ι := Option ι) none) ^ L) := by
      refine ⟨((deg_basePower _ _ _).pow L).C_mul _, ?_⟩
      simpa [energy] using ((deg_basePower_of_weight p s (energy p) (ι := Option ι) none).pow L).C_mul c
    exact cost.mono (le_add_of_nonneg_right (add_nonneg he he)) he
  · exact ⟨Deg.C (by positivity), Deg.C (by positivity)⟩
  · rw [map_sub, map_mul, map_pow, eval_basePower]
    simp [c, pow_ne_zero L hx]
  · rw [eq, mul_add, mul_comm _ (C c)]
    abel

end DegreeEnergyBounds
end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

end
end

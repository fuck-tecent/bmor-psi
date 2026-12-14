import Conjectures.Erdos.Ms19VojtaProductCount.PaddedPath
import Conjectures.Erdos.Ms19VojtaProductCount.HermiteCost
import Conjectures.Erdos.Ms19VojtaProductCount.SmallMasks
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part043Slot
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities4
import Conjectures.Erdos.Ms19VojtaProductCount.TransportSchedule
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part078BoxMain
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part092ExpansionMain

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Elementary Transport

section

open OAI.Linear.ElementaryTransport

open OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
local instance projectElementaryTransports_ne_zero : (fun {α : Sort _} (_ : α) => α) @s_ne_zero := @s_ne_zero

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def shift (t : ℤ) (i : Label P) : ℤ :=
  if i = P.star then t else t % (P.prime i ^ P.s : ℕ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma shift_zero (i : Label P) : shift 0 i = 0 := by simp [shift]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma shift_star (t : ℤ) : shift t P.star = t := ite_eq_left rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma small_shift (t : ℤ) {i : Label P} (hi : i ≠ P.star) :
    |(shift t i : ℝ)| ≤ exp (span P 385) := by
  rw [shift, ite_eq_right hi]
  exact small_mod P hi t

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private def point (g : Mask P) (k : Fin P.s) (t : ℤ) (j : A.J) (i : Label P) :
    Mask P :=
  rep g i * simple k (shift t i + A.node j)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma fits_point (g : Mask P) (k : Fin P.s) (t : ℤ) (j : A.J) :
    FitsLabel (point A g k t j) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · have bound : |((shift t i + A.node j : ℤ) : ℝ)| ≤ exp (span P 383) := by
      rw [Int.cast_add]
      refine (abs_add_le ..).trans ?_
      exact (let wLP0 : ℤ := (shift t i); let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := |wLP1|; let wLP3 : ℤ := (A.node j); let wLP4 : ℝ := wLP3.cast; let wLP5 : ℝ := |wLP4|; let wLP6 : ℝ := (wLP2 + wLP5); let wLP7 : ℝ := (-383); let wLP8 : ℝ := P.X; let wLP9 : ℝ := (wLP7 * wLP8); let wLP10 : ℝ := (rexp wLP9); let wLP11 : ℝ := P.H; let wLP12 : ℝ := (wLP10 * wLP11); let wLP13 : ℝ := (rexp wLP12); (@Classical.byContradiction (wLP6 ≤ wLP13) (fun (hLP14 : (¬wLP6 ≤ wLP13)) => let wLP15 : ℝ := wLP0.cast; let wLP16 : ℝ := |wLP15|; let wLP18 : ℝ := (Transcendence.Arith.Scl.RealTerm.scale 2 wLP16); (@splitGuard wLP13 (2 * wLP16) (fun (hLP17 : (Transcendence.Arith.Scl.RealTerm.le wLP13 wLP18)) => let vLP19 := @Rules.L false wLP12; let wLP20 : ℝ := (-385); let wLP21 : ℝ := (wLP20 * wLP8); let wLP22 : ℝ := (rexp wLP21); let wLP23 : ℝ := (wLP22 * wLP11); let vLP24 := @Rules.L false wLP23; let vLP25 := @Rules.L false (2); let wLP26 : ℝ := P.σ.S; let wLP27 : ℝ := (wLP26 ^ 300); let vLP28 := @Rules.L false wLP22; let vLP29 := @Rules.L false wLP10; let vLP30 := @Rules.L false wLP11; let wLP31 : ℝ := (10000 * wLP8); let wLP32 : ℝ := (rexp wLP31); let vLP33 := @chainSW (0 : ℝ) wLP32 wLP11 ((Transcendence.Arith.Scl.Rules.exp_false wLP31).1) ((scale_bounds P).2.2.2); let vLP34 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP10 wLP11).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP9).1) vLP33; let vLP35 := @Rules.L false wLP32; let wLP36 : ℝ := (rexp wLP23); let vLP37 := @Rules.L false wLP36; let vLP38 := @Rules.L false wLP13; let vLP39 := @Rules.L false wLP16; let vLP40 := @Rules.Scale.linear wLP9 wLP8 true 383 0 (@Rules.Scale.left wLP7 wLP8 true 383 1 (@Rules.Scale.negate (383) false 383 1 (@Rules.Scale.nat 383))); let vLP41 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP10 wLP11).2.2.2.2.2.2.2.2.2.2.1) vLP34; let vLP42 := @Rules.L false wLP27; let vLP43 := @Rules.L false (1); let wLP44 : ℕ := P.s; let wLP45 : ℝ := wLP44.cast; let wLP46 : ℕ := (10 ^ 6); let wLP47 : ℝ := wLP46.cast; let vLP48 := @Rules.Scale.nat wLP46; have lLP49 := linearBound1641831491450980595 wLP47 Rules.one_rule (@Rules.Scale.linear wLP47 (1) false 1000000 0 vLP48); let vLP50 := @Asym.natLe wLP46 wLP44 ((scale_bounds P).1); let vLP51 := @chainSW (0 : ℝ) wLP47 wLP45 lLP49 vLP50; have lLP52 := linearBound17793059364664089148 vLP25 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP53 := @Rules.L false wLP26; let vLP54 := @Rules.L false wLP45; let vLP55 := @Rules.L false wLP47; let vLP56 := @Rules.Scale.K false 1000000 1; let vLP57 := @Rules.Scale.K false 2 1; let vLP58 := @Rules.Scale.K false 15625 1; have lLP59 := linearBound14098799684080148085 vLP57 vLP25 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP60 := @Rules.Scale.K false 5 1; have lLP61 := linearBound6497414349204489324 vLP60 vLP25 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP62 := linearBound17579110205602800253 vLP58 vLP60 lLP61 (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)); have lLP63 := linearBound5453296106465186747 vLP56 vLP57 vLP58 lLP59 lLP62 (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)); have lLP64 := linearBound8334996119584232403 vLP55 vLP56 lLP63 (@Rules.Scale.liftUnit false wLP47 false 1000000 1 vLP48); have lLP65 := linearBound16692554440304503606 vLP54 vLP55 lLP64 (@liftLe false wLP47 wLP45 vLP50 lLP49); have lLP66 := linearBound16692554440304503606 vLP53 vLP54 lLP65 (@liftLe false wLP45 wLP26 ((scale_bounds P).2.1) vLP51); have lLP67 := linearBound2195068009318849335 vLP42 vLP53 lLP66 ((Transcendence.Arith.Scl.Rules.npowLit false wLP26 (300) (Eq.refl true)).2.2.1); have lLP68 := linearBound15131096269418115979 vLP43 vLP25 vLP42 (@RealTerm.eqLe vLP43 (0 : ℝ) (@Rules.log_one_rule false)) lLP52 lLP67 Rules.one_rule; let vLP69 := @RealTerm.notLe wLP27 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP27 (18446744073709551616 * (1))) vLP42 (vLP43 + (64 * vLP25)) (@Rules.compareLe false false false 0 64 wLP27 (1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP26 (300) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP45 wLP26 vLP51 ((scale_bounds P).2.1)))) lLP68); let vLP70 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP22 wLP11).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP21).1) vLP33; have lLP71 := linearBound6653081069076674745 wLP12 wLP23 vLP25 wLP27 wLP8 vLP35 wLP31 vLP37 vLP38 vLP29 wLP9 vLP30 vLP19 vLP39 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP31).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP23).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP12).2) (@Rules.Scale.linear wLP31 wLP8 false 10000 0 (@Rules.Scale.left (10000) wLP8 false 10000 1 (@Rules.Scale.nat 10000))) ((Transcendence.Arith.Scl.Rules.exp_false wLP9).2) vLP40 (@liftLe false wLP32 wLP11 ((scale_bounds P).2.2.2) ((Transcendence.Arith.Scl.Rules.exp_false wLP31).1)) vLP41 (((Transcendence.Arith.Scl.Rules.log_rules false wLP12).2.1) (@RealTerm.weaken (0 : ℝ) wLP12 vLP34)) vLP69 (@Rules.weak_le false wLP16 wLP36 (small_shift t hi) ((Transcendence.Arith.Scl.Rules.abs_rules false wLP15).1) (@RealTerm.weaken (0 : ℝ) vLP37 (@chainSW (0 : ℝ) wLP23 vLP37 vLP70 (@RealTerm.eqGe vLP37 wLP23 ((Transcendence.Arith.Scl.Rules.exp_false wLP23).2))))) (@Rules.compareLe false false false 0 1 wLP13 wLP16 ((Transcendence.Arith.Scl.Rules.exp_false wLP12).1) hLP17); have lLP72 := linearBound16420242658879099852 vLP19 vLP24 vLP25 wLP27 wLP8 vLP28 wLP21 vLP29 wLP9 vLP30 (@Rules.compareLe false false false 0 1 wLP12 wLP23 vLP34 lLP71) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP21).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP9).2) (@Rules.Scale.linear wLP21 wLP8 true 385 0 (@Rules.Scale.left wLP20 wLP8 true 385 1 (@Rules.Scale.negate (385) false 385 1 (@Rules.Scale.nat 385)))) vLP40 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP22 wLP11).2.2.2.2.2.2.2.2.2.2.1) vLP70) vLP41 vLP69; lLP72) (fun (hLP73 : (Transcendence.Arith.Scl.RealTerm.lt wLP18 wLP13)) => let wLP74 : ℝ := wLP3.cast; let wLP75 : ℝ := |wLP74|; let vLP76 := @Rules.L false wLP75; let wLP77 : ℝ := (3 * wLP8); let wLP78 : ℝ := (rexp wLP77); let vLP79 := @Rules.L false wLP78; let vLP80 := @Rules.L false (2); let wLP81 : ℝ := P.σ.S; let wLP82 : ℝ := (wLP81 ^ 300); let wLP83 : ℝ := (10000 * wLP8); let wLP84 : ℝ := (rexp wLP83); let vLP85 := @Rules.L false wLP84; let vLP86 := @Rules.L false wLP13; let vLP87 := @Rules.L false wLP10; let vLP88 := @Rules.L false wLP11; let vLP89 := @Rules.L false wLP12; let vLP90 := @Rules.Scale.linear wLP77 wLP8 false 3 0 (@Rules.Scale.left (3) wLP8 false 3 1 (@Rules.Scale.nat 3)); have lLP91 := linearBound3767828527730364039 wLP77 wLP8 (@chainWW (0 : ℝ) wLP82 wLP8 ((Transcendence.Arith.Scl.Rules.powEvenRules wLP81 (300) (Transcendence.Arith.Scl.Rules.powEven 150)).1) ((scale_bounds P).2.2.1)) vLP90; let vLP92 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP10 wLP11).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP9).1) (@chainSW (0 : ℝ) wLP84 wLP11 ((Transcendence.Arith.Scl.Rules.exp_false wLP83).1) ((scale_bounds P).2.2.2)); let vLP93 := @Rules.L false wLP82; let vLP94 := @Rules.L false (1); let wLP95 : ℕ := P.s; let wLP96 : ℝ := wLP95.cast; let wLP97 : ℕ := (10 ^ 6); let wLP98 : ℝ := wLP97.cast; let vLP99 := @Rules.Scale.nat wLP97; have lLP100 := linearBound1641831491450980595 wLP98 Rules.one_rule (@Rules.Scale.linear wLP98 (1) false 1000000 0 vLP99); let vLP101 := @Asym.natLe wLP97 wLP95 ((scale_bounds P).1); let vLP102 := @chainSW (0 : ℝ) wLP98 wLP96 lLP100 vLP101; have lLP103 := linearBound17793059364664089148 vLP80 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP104 := @Rules.L false wLP81; let vLP105 := @Rules.L false wLP96; let vLP106 := @Rules.L false wLP98; let vLP107 := @Rules.Scale.K false 1000000 1; let vLP108 := @Rules.Scale.K false 2 1; let vLP109 := @Rules.Scale.K false 15625 1; have lLP110 := linearBound14098799684080148085 vLP108 vLP80 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP111 := @Rules.Scale.K false 5 1; have lLP112 := linearBound6497414349204489324 vLP111 vLP80 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP113 := linearBound17579110205602800253 vLP109 vLP111 lLP112 (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)); have lLP114 := linearBound5453296106465186747 vLP107 vLP108 vLP109 lLP110 lLP113 (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)); have lLP115 := linearBound8334996119584232403 vLP106 vLP107 lLP114 (@Rules.Scale.liftUnit false wLP98 false 1000000 1 vLP99); have lLP116 := linearBound16692554440304503606 vLP105 vLP106 lLP115 (@liftLe false wLP98 wLP96 vLP101 lLP100); have lLP117 := linearBound16692554440304503606 vLP104 vLP105 lLP116 (@liftLe false wLP96 wLP81 ((scale_bounds P).2.1) vLP102); have lLP118 := linearBound2195068009318849335 vLP93 vLP104 lLP117 ((Transcendence.Arith.Scl.Rules.npowLit false wLP81 (300) (Eq.refl true)).2.2.1); have lLP119 := linearBound15131096269418115979 vLP94 vLP80 vLP93 (@RealTerm.eqLe vLP94 (0 : ℝ) (@Rules.log_one_rule false)) lLP103 lLP118 Rules.one_rule; have lLP120 := linearBound12796074346051368013 wLP13 wLP75 wLP6 wLP16 (@Asym.realNLe wLP6 wLP13 hLP14) (@Rules.add_rule wLP2 wLP5) hLP73; have lLP121 := linearBound15302411238826466931 vLP76 vLP79 vLP80 wLP82 wLP8 vLP85 wLP83 wLP77 vLP86 wLP12 vLP87 wLP9 vLP88 vLP89 (@Rules.weak_le false wLP75 wLP78 (A.small j) ((Transcendence.Arith.Scl.Rules.abs_rules false wLP74).1) (@chainWW (0 : ℝ) wLP77 vLP79 lLP91 (@RealTerm.eqGe vLP79 wLP77 ((Transcendence.Arith.Scl.Rules.exp_false wLP77).2)))) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP83).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP77).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP12).2) (@Rules.Scale.linear wLP83 wLP8 false 10000 0 (@Rules.Scale.left (10000) wLP8 false 10000 1 (@Rules.Scale.nat 10000))) vLP90 ((Transcendence.Arith.Scl.Rules.exp_false wLP9).2) (@Rules.Scale.linear wLP9 wLP8 true 383 0 (@Rules.Scale.left wLP7 wLP8 true 383 1 (@Rules.Scale.negate (383) false 383 1 (@Rules.Scale.nat 383)))) (@liftLe false wLP84 wLP11 ((scale_bounds P).2.2.2) ((Transcendence.Arith.Scl.Rules.exp_false wLP83).1)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP10 wLP11).2.2.2.2.2.2.2.2.2.2.1) vLP92) (((Transcendence.Arith.Scl.Rules.log_rules false wLP12).2.1) (@RealTerm.weaken (0 : ℝ) wLP12 vLP92)) (@RealTerm.notLe wLP82 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP82 (18446744073709551616 * (1))) vLP93 (vLP94 + (64 * vLP80)) (@Rules.compareLe false false false 0 64 wLP82 (1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP81 (300) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP96 wLP81 vLP102 ((scale_bounds P).2.1)))) lLP119)) (@Rules.compareLe false false false 0 1 wLP13 wLP75 ((Transcendence.Arith.Scl.Rules.exp_false wLP12).1) lLP120); lLP121)))))
    rw [point, rep, ite_eq_right hi]
    refine ((tiny_reduce P hi g).mul (Tiny.simple k (span_pos P _).le bound)).mono ?_
    exact (let wLP0 : ℕ := P.s; let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := (-385); let wLP3 : ℝ := P.X; let wLP4 : ℝ := (wLP2 * wLP3); let wLP5 : ℝ := (rexp wLP4); let wLP6 : ℝ := P.H; let wLP7 : ℝ := (wLP5 * wLP6); let wLP8 : ℝ := (wLP1 + wLP7); let wLP9 : ℝ := (-383); let wLP10 : ℝ := (wLP9 * wLP3); let wLP11 : ℝ := (rexp wLP10); let wLP12 : ℝ := (wLP11 * wLP6); let wLP13 : ℝ := (wLP8 + wLP12); let wLP14 : ℝ := (-380); let wLP15 : ℝ := (wLP14 * wLP3); let wLP16 : ℝ := (rexp wLP15); let wLP17 : ℝ := (wLP16 * wLP6); (@Classical.byContradiction (wLP13 ≤ wLP17) (fun (hLP18 : (¬wLP13 ≤ wLP17)) => let vLP19 := @Rules.L false (2); let wLP20 : ℝ := P.σ.S; let wLP21 : ℝ := (wLP20 ^ 300); let vLP22 := @Rules.L false wLP21; let vLP23 := @Rules.L false wLP20; let wLP24 : ℝ := (10000 * wLP3); let wLP25 : ℝ := (rexp wLP24); let vLP26 := @Rules.L false wLP25; let vLP27 := @Rules.L false wLP5; let vLP28 := @Rules.L false wLP6; let vLP29 := @Rules.L false wLP1; let vLP30 := @Rules.L false wLP7; let vLP31 := @Rules.Scale.linear wLP4 wLP3 true 385 0 (@Rules.Scale.left wLP2 wLP3 true 385 1 (@Rules.Scale.negate (385) false 385 1 (@Rules.Scale.nat 385))); let wLP32 : ℕ := (10 ^ 6); let wLP33 : ℝ := wLP32.cast; let vLP34 := @Rules.Scale.nat wLP32; have lLP35 := linearBound1641831491450980595 wLP33 Rules.one_rule (@Rules.Scale.linear wLP33 (1) false 1000000 0 vLP34); let vLP36 := @Asym.natLe wLP32 wLP0 ((scale_bounds P).1); let vLP37 := @chainSW (0 : ℝ) wLP33 wLP1 lLP35 vLP36; let vLP38 := @liftLe false wLP1 wLP20 ((scale_bounds P).2.1) vLP37; let vLP39 := @chainSW (0 : ℝ) wLP25 wLP6 ((Transcendence.Arith.Scl.Rules.exp_false wLP24).1) ((scale_bounds P).2.2.2); let vLP40 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP5 wLP6).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).1) vLP39; let vLP41 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP5 wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP40; let vLP42 := @Rules.L false (1); have lLP43 := linearBound17793059364664089148 vLP19 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP44 := @Rules.L false wLP33; let vLP45 := @Rules.Scale.K false 1000000 1; let vLP46 := @Rules.Scale.K false 2 1; let vLP47 := @Rules.Scale.K false 15625 1; have lLP48 := linearBound14098799684080148085 vLP46 vLP19 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP49 := @Rules.Scale.K false 5 1; have lLP50 := linearBound6497414349204489324 vLP49 vLP19 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP51 := linearBound17579110205602800253 vLP47 vLP49 lLP50 (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)); have lLP52 := linearBound5453296106465186747 vLP45 vLP46 vLP47 lLP48 lLP51 (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)); have lLP53 := linearBound8334996119584232403 vLP44 vLP45 lLP52 (@Rules.Scale.liftUnit false wLP33 false 1000000 1 vLP34); have lLP54 := linearBound16692554440304503606 vLP29 vLP44 lLP53 (@liftLe false wLP33 wLP1 vLP36 lLP35); have lLP55 := linearBound16692554440304503606 vLP23 vLP29 lLP54 vLP38; have lLP56 := linearBound2195068009318849335 vLP22 vLP23 lLP55 ((Transcendence.Arith.Scl.Rules.npowLit false wLP20 (300) (Eq.refl true)).2.2.1); have lLP57 := linearBound15131096269418115979 vLP42 vLP19 vLP22 (@RealTerm.eqLe vLP42 (0 : ℝ) (@Rules.log_one_rule false)) lLP43 lLP56 Rules.one_rule; let vLP58 := @RealTerm.notLe wLP21 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP21 (18446744073709551616 * (1))) vLP22 (vLP42 + (64 * vLP19)) (@Rules.compareLe false false false 0 64 wLP21 (1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP20 (300) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP1 wLP20 vLP37 ((scale_bounds P).2.1)))) lLP57); let vLP59 := @Rules.L false wLP17; let vLP60 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP16 wLP6).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).1) vLP39; let vLP61 := @Rules.L false wLP16; let vLP62 := @Rules.Scale.linear wLP15 wLP3 true 380 0 (@Rules.Scale.left wLP14 wLP3 true 380 1 (@Rules.Scale.negate (380) false 380 1 (@Rules.Scale.nat 380))); let vLP63 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP16 wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP60; have lLP64 := linearBound37847830698654605 vLP30 vLP19 vLP59 wLP21 wLP3 vLP61 wLP15 vLP27 wLP4 vLP28 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) vLP62 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) vLP31 vLP63 vLP41 vLP58; let vLP65 := @Rules.L false wLP12; let vLP66 := @Rules.L false wLP11; have lLP67 := linearBound16121809083245458435 vLP65 vLP19 vLP59 wLP21 wLP3 vLP61 wLP15 vLP66 wLP10 vLP28 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) vLP62 ((Transcendence.Arith.Scl.Rules.exp_false wLP10).2) (@Rules.Scale.linear wLP10 wLP3 true 383 0 (@Rules.Scale.left wLP9 wLP3 true 383 1 (@Rules.Scale.negate (383) false 383 1 (@Rules.Scale.nat 383)))) vLP63 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP11 wLP6).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP11 wLP6).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP10).1) vLP39)) vLP58; have lLP68 := linearBound16993249908602289066 wLP7 wLP1 wLP17 wLP13 wLP8 wLP12 (@Asym.realNLe wLP13 wLP17 hLP18) (@Rules.add_rule wLP8 wLP12) (@Rules.add_rule wLP1 wLP7) (@RealTerm.notLe wLP17 (4 * wLP7) (@revLe (@RealTerm.le wLP17 (4 * wLP7)) vLP59 (vLP30 + (2 * vLP19)) (@Rules.compareLe false false false 0 2 wLP17 wLP7 vLP60) lLP64)) (@RealTerm.notLe wLP17 (4 * wLP12) (@revLe (@RealTerm.le wLP17 (4 * wLP12)) vLP59 (vLP65 + (2 * vLP19)) (@Rules.compareLe false false false 0 2 wLP17 wLP12 vLP60) lLP67)); have lLP69 := linearBound2159976835978739589 vLP19 wLP21 wLP3 vLP22 vLP23 vLP26 wLP24 vLP27 wLP4 vLP28 vLP29 vLP30 Transcendence.Arith.Scl.Rules.log_two_false.1 Rules.one_rule ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP20 (300) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP24).2) (@Rules.Scale.linear wLP24 wLP3 false 10000 0 (@Rules.Scale.left (10000) wLP3 false 10000 1 (@Rules.Scale.nat 10000))) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) vLP31 (@liftLe false wLP25 wLP6 ((scale_bounds P).2.2.2) ((Transcendence.Arith.Scl.Rules.exp_false wLP24).1)) ((Transcendence.Arith.Scl.Rules.log_rules false wLP21).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP20 (300) (Transcendence.Arith.Scl.Rules.powEven 150)).1) vLP38 vLP41 vLP58 (@Rules.compareLe false false false 1 0 wLP7 wLP1 vLP40 lLP68); lLP69)))
  · simp only [point, shift, rep, ite_eq_right hi, ite_eq_left, map_mul,
      reduceHom_reduce, reduceHom_simple, Int.cast_add, ZMod.intCast_mod]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma raw (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i j => point A g k 0 j i)
      (fun i j => point A g k t j i)
      (f ^ 4) := by
  simp only [point, shift_zero, zero_add]
  refine CongruentTransport.mk (R₀ := A.mat t) ?_ ?_
  · simpa only [rep_star, shift_star] using A.star k g t ht
  · intro i hi
    refine A.helper i hi k (rep g i) t (shift t i) ?_ ?_ (.inl rfl)
    · exact (let wLP0 : ℤ := (shift t i); let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := |wLP1|; let wLP3 : ℝ := (-360); let wLP4 : ℝ := P.X; let wLP5 : ℝ := (wLP3 * wLP4); let wLP6 : ℝ := (rexp wLP5); let wLP7 : ℝ := P.H; let wLP8 : ℝ := (wLP6 * wLP7); let wLP9 : ℝ := (rexp wLP8); (@Classical.byContradiction (wLP2 ≤ wLP9) (fun (hLP10 : (¬wLP2 ≤ wLP9)) => let vLP11 := @Rules.L false wLP8; let wLP12 : ℝ := (-385); let wLP13 : ℝ := (wLP12 * wLP4); let wLP14 : ℝ := (rexp wLP13); let wLP15 : ℝ := (wLP14 * wLP7); let vLP16 := @Rules.L false wLP15; let wLP17 : ℝ := P.σ.S; let wLP18 : ℝ := (wLP17 ^ 300); let vLP19 := @Rules.L false wLP14; let vLP20 := @Rules.L false wLP6; let vLP21 := @Rules.L false wLP7; let wLP22 : ℝ := (10000 * wLP4); let wLP23 : ℝ := (rexp wLP22); let vLP24 := @chainSW (0 : ℝ) wLP23 wLP7 ((Transcendence.Arith.Scl.Rules.exp_false wLP22).1) ((scale_bounds P).2.2.2); let vLP25 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP6 wLP7).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP5).1) vLP24; let wLP26 : ℝ := (rexp wLP15); let vLP27 := @Rules.L false wLP26; let vLP28 := @Rules.L false wLP9; let vLP29 := @Rules.L false wLP2; let vLP30 := @Asym.realNLe wLP2 wLP9 hLP10; have lLP31 := linearBound6342516159261376994 wLP8 wLP15 vLP27 vLP28 vLP29 ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP8).2) (@liftLt false wLP9 wLP2 vLP30 ((Transcendence.Arith.Scl.Rules.exp_false wLP8).1)) (@liftLe false wLP2 wLP26 (small_shift t hi) (@chainWS (0 : ℝ) wLP9 wLP2 (@RealTerm.weaken (0 : ℝ) wLP9 ((Transcendence.Arith.Scl.Rules.exp_false wLP8).1)) vLP30)); let vLP32 := @Rules.L false wLP18; let vLP33 := @Rules.L false (1); let vLP34 := @Rules.L false (2); let wLP35 : ℕ := P.s; let wLP36 : ℝ := wLP35.cast; let wLP37 : ℕ := (10 ^ 6); let wLP38 : ℝ := wLP37.cast; let vLP39 := @Rules.Scale.nat wLP37; have lLP40 := linearBound1641831491450980595 wLP38 Rules.one_rule (@Rules.Scale.linear wLP38 (1) false 1000000 0 vLP39); let vLP41 := @Asym.natLe wLP37 wLP35 ((scale_bounds P).1); let vLP42 := @chainSW (0 : ℝ) wLP38 wLP36 lLP40 vLP41; have lLP43 := linearBound17793059364664089148 vLP34 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP44 := @Rules.L false wLP17; let vLP45 := @Rules.L false wLP36; let vLP46 := @Rules.L false wLP38; let vLP47 := @Rules.Scale.K false 1000000 1; let vLP48 := @Rules.Scale.K false 2 1; let vLP49 := @Rules.Scale.K false 15625 1; have lLP50 := linearBound14098799684080148085 vLP48 vLP34 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP51 := @Rules.Scale.K false 5 1; have lLP52 := linearBound6497414349204489324 vLP51 vLP34 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP53 := linearBound17579110205602800253 vLP49 vLP51 lLP52 (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)); have lLP54 := linearBound5453296106465186747 vLP47 vLP48 vLP49 lLP50 lLP53 (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)); have lLP55 := linearBound8334996119584232403 vLP46 vLP47 lLP54 (@Rules.Scale.liftUnit false wLP38 false 1000000 1 vLP39); have lLP56 := linearBound16692554440304503606 vLP45 vLP46 lLP55 (@liftLe false wLP38 wLP36 vLP41 lLP40); have lLP57 := linearBound16692554440304503606 vLP44 vLP45 lLP56 (@liftLe false wLP36 wLP17 ((scale_bounds P).2.1) vLP42); have lLP58 := linearBound2195068009318849335 vLP32 vLP44 lLP57 ((Transcendence.Arith.Scl.Rules.npowLit false wLP17 (300) (Eq.refl true)).2.2.1); have lLP59 := linearBound15131096269418115979 vLP33 vLP34 vLP32 (@RealTerm.eqLe vLP33 (0 : ℝ) (@Rules.log_one_rule false)) lLP43 lLP58 Rules.one_rule; have lLP60 := linearBound16560118600830821185 vLP11 vLP16 wLP18 wLP4 vLP19 wLP13 vLP20 wLP5 vLP21 (@Rules.compareLe false false false 0 0 wLP8 wLP15 vLP25 (@RealTerm.weaken wLP8 wLP15 lLP31)) Rules.one_rule ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP13).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP5).2) (@Rules.Scale.linear wLP13 wLP4 true 385 0 (@Rules.Scale.left wLP12 wLP4 true 385 1 (@Rules.Scale.negate (385) false 385 1 (@Rules.Scale.nat 385)))) (@Rules.Scale.linear wLP5 wLP4 true 360 0 (@Rules.Scale.left wLP3 wLP4 true 360 1 (@Rules.Scale.negate (360) false 360 1 (@Rules.Scale.nat 360)))) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP14 wLP7).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP14 wLP7).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP13).1) vLP24)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP6 wLP7).2.2.2.2.2.2.2.2.2.2.1) vLP25) (@RealTerm.notLe wLP18 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP18 (18446744073709551616 * (1))) vLP32 (vLP33 + (64 * vLP34)) (@Rules.compareLe false false false 0 64 wLP18 (1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP17 (300) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP36 wLP17 vLP42 ((scale_bounds P).2.1)))) lLP59)); lLP60)))
    · rw [shift, ite_eq_right hi]
      exact dvd_trans (b := ((P.prime i ^ P.s : ℕ) : ℤ))
        (by exact_mod_cast dvd_pow_self (P.prime i) (NeZero.ne P.s))
        (by exact Int.dvd_self_sub_emod ..)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma padded (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i (jb : A.J × b.I) => b.enc i (point A g k 0 jb.1 P.star) jb.2)
      (fun i jb => b.enc i (point A g k t jb.1 P.star) jb.2)
      (delta P + f ^ 4 + delta P) := by
  let dst (t : ℤ) (i : Label P) (jb : A.J × b.I) :=
    b.mask jb.2 * point A g k t jb.1 i
  have along : CongruentTransport C (dst 0) (dst t) (f ^ 4) :=
    .batch_right fun v => (raw A g k t ht).leftTranslate (fun _ => b.mask v)
  refine (CongruentTransport.trans ?_ along).trans ?_
  · exact .batch fun j => b.of_enc (x := point A g k 0 j) (fits_point A g k 0 j)
  · exact .batch fun j => b.to_enc (x := point A g k t j) (fits_point A g k t j)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem move (k : Fin P.s) (g : Mask P) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    FoldableTransport C b.enc
      (fun j => g * simple k (A.node j))
      (fun j => g * simple k t * simple k (A.node j))
      (delta P + f ^ 4 + delta P) := by
  constructor
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, simple_add]
      using padded b A (u * g) k t ht
  · intro u
    unfold encode
    simpa only [point, rep_star, shift_star, zero_add, mul_assoc, ← simple_add, add_neg_cancel_left]
      using padded b A (u * g * simple k t) k (-t) (by simpa using ht)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

end
end

-- Transport Path

section

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L u v : ℝ}

structure Arc (b : Pad C L) (u v d : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  left : I → Box P.s u
  right : I → Box P.s v
  even_left : EvenFibers left
  even_right : EvenFibers right
  ride : FoldableTransport C b.enc (fun i => (left i).val) (fun i => (right i).val) d

instance projectTransportPathArc_fin : (fun {α : Sort _} (_ : α) => α) @Arc.fin := @Arc.fin
instance projectTransportPathArc_nonempty : (fun {α : Sort _} (_ : α) => α) @Arc.nonempty := @Arc.nonempty

variable (b : Pad C L)

private lemma refl (hu : Range P u) : Nonempty (Arc b u u (costBound P u) 1) :=
  ⟨{ I := Box P.s u
     card := by rw [pow_one]; exact card_box C hu.large hu.upper
     left := id
     right := id
     even_left := EvenFibers.id
     even_right := EvenFibers.id
     ride := FoldableTransport.refl.mono (costBound_pos P u).le }⟩

private lemma compose {w d₁ d₂ d : ℝ} {e₁ e₂ : ℕ}
    (A : Arc b u v d₁ e₁) (B : Arc b v w d₂ e₂) (hd : d₁ + d₂ ≤ d) :
    Nonempty (Arc b u w d (e₁ + e₂)) := by
  refine ⟨{
    I := A.I × B.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card B.card
    left := A.left ∘ Prod.fst
    right := B.right ∘ Prod.snd
    even_left := A.even_left.comp EvenFibers.fst
    even_right := B.even_right.comp EvenFibers.snd
    ride := ?_ }⟩
  have mid : FoldableTransport C b.enc (Box.val ∘ A.right ∘ Prod.fst) (Box.val ∘ B.left ∘ Prod.snd) 0 :=
    .align (A.even_right.comp EvenFibers.fst) (B.even_left.comp EvenFibers.snd)
  exact (((A.ride.replicate EvenFibers.fst).trans mid).trans
    (B.ride.replicate EvenFibers.snd)).mono (by rwa [add_zero])

section Word

variable (hu : Range P u) (A : SamplingPattern C (costBound P u))
include hu

private lemma letter
    (i : Fin P.s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * u))
    (x y : Box P.s u → Mask P)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (A.node j)) (strip P.s u))
    (hy : ∀ j, Match y (fun g => y g * simple i (A.node j)) (strip P.s u)) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => x gj.1) (fun gj => y gj.1)
      ((strip P.s u) + (delta P + costBound P u ^ 4 + delta P) + (strip P.s u)) := by
  let shift (z : Box P.s u → Mask P) (gj : Box P.s u × A.J) :=
    z gj.1 * simple i (A.node gj.2)

  have into : FoldableTransport C b.enc (fun gj => x gj.1) (shift x) (strip P.s u) :=
    .batch_right (fun j => .of_match (hx j))
  have along : FoldableTransport C b.enc (shift x) (shift y) (delta P + costBound P u ^ 4 + delta P) := by
    apply FoldableTransport.batch
    intro g
    simp only [shift, hxy]
    exact b.move A i (x g) t (ht.trans hu.shift)
  have out : FoldableTransport C b.enc (shift y) (fun gj => y gj.1) (strip P.s u) :=
    .batch_right (fun j => .of_match (hy j).symm)
  exact (into.trans along).trans out

variable (hv : v = (1 + 1 / (8 * P.s)) * u)
include hv

private lemma word (w : Box P.s v) :
    FoldableTransport C b.enc (fun gj : Box P.s u × A.J => gj.1.val)
      (fun gj => gj.1.val * w.val) (wordLength P.s * ((strip P.s u) + (delta P + costBound P u ^ 4 + delta P) + (strip P.s u))) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxTheorems.exists_word (s_min P) hu.large hv w
  rw [← hend]
  generalize wordLength P.s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul]
    exact .refl
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ih.trans ?_
    exact letter b hu A i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ ((A.small j).trans hu.offsets))
      (fun j => stable (k+1) i _ ((A.small j).trans hu.offsets))

private lemma step (hv' : Range P v) : Nonempty (Arc b u v (costBound P u ^ 2) 4) := by
  obtain ⟨A⟩ := exists_samplingPattern C hu.admissible
  refine ⟨{
    I := Box P.s v × Box P.s u × A.J
    card := by
      rw [Fintype.card_prod, Fintype.card_prod, pow_succ', pow_succ' _ 2]
      exact Nat.mul_le_mul (card_box C hv'.large hv'.upper)
        (Nat.mul_le_mul (card_box C hu.large hu.upper) A.card)
    left := Prod.fst ∘ Prod.snd
    right := Prod.fst
    even_left := EvenFibers.fst.comp EvenFibers.snd
    even_right := EvenFibers.fst
    ride := ?_ }⟩
  let mid (wgj : Box P.s v × Box P.s u × A.J) := wgj.2.1.val * wgj.1.val
  have follow : FoldableTransport C b.enc (fun wgj => wgj.2.1.val) mid (wordLength P.s * ((strip P.s u) + (delta P + costBound P u ^ 4 + delta P) + (strip P.s u))) :=
    .batch (word b hu A hv)
  have matchEnd : FoldableTransport C b.enc mid (fun wgj => wgj.1.val) (strip P.s u) :=
    .batch_right (fun gj => .of_match (boxTheorems.match_mul (s_min P) hu.large hv gj.1))
  exact (follow.trans matchEnd).mono hu.budget

end Word

theorem path (j : ℕ)
    (hr : Range P (level P.s (span P 387) j)) :
    Nonempty (Arc b (span P 387) (level P.s (span P 387) j)
      (costBound P (level P.s (span P 387) j)) (1 + 4*j)) := by
  induction j with
  | zero =>
    simp only [level, pow_zero, one_mul] at hr ⊢
    exact refl b hr
  | succ j ih =>
    have mono : Monotone (level P.s (span P 387)) := by
      intro i k le
      unfold level
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) le) (span_pos P _).le
    have hu : Range P (level P.s (span P 387) j) :=
      ⟨by simpa [level] using mono (Nat.zero_le j), (mono j.le_succ).trans hr.2⟩
    obtain ⟨A⟩ := ih hu
    obtain ⟨B⟩ := step b hu (level_succ ..) hr
    rw [Nat.mul_succ, ← add_assoc]
    exact compose b A B (by rw [level_succ]; exact hu.growth)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

end
end

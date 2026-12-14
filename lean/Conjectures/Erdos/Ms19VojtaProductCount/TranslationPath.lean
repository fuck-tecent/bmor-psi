import Conjectures.Erdos.Ms19VojtaProductCount.PaddedPath
import Conjectures.Erdos.Ms19VojtaProductCount.TransportPath
import Conjectures.Erdos.Ms19VojtaProductCount.CongruenceCorrection
import Conjectures.Erdos.Ms19VojtaProductCount.SmallMasks
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part078BoxMain
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities4

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Translation Path

open OAI.Linear.TranslationPath

open OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
local instance projectTranslationPaths_ne_zero : (fun {α : Sort _} (_ : α) => α) @s_ne_zero := @s_ne_zero

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def translationBound (P : ProbeParameters) := exp (-(P.σ.S ^ 220))

variable {P : ProbeParameters}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
structure CentralTransport (C : Setup P) (L : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  mask : I → Box P.s L
  even : EvenFibers mask
  trip (y) (hy : Admissible P y) :
    CongruentTransport C (fun _ i => (mask i).val)
      (fun a i => central P.s (y a) * (mask i).val) (translationBound P)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
instance projectTranslationPathCentralTransport_fin : (fun {α : Sort _} (_ : α) => α) @CentralTransport.fin := @CentralTransport.fin
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
instance projectTranslationPathCentralTransport_nonempty : (fun {α : Sort _} (_ : α) => α) @CentralTransport.nonempty := @CentralTransport.nonempty

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma reach (P : ProbeParameters) :
    ∃ j : ℕ, Range P (level P.s (span P 387) j) ∧
      10 * P.H / P.K ≤ level P.s (span P 387) j := by
  have low : span P 387 ≤ 10 * P.H / P.K := by
    exact (let wLP0 : ℝ := (-387); let wLP1 : ℝ := P.X; let wLP2 : ℝ := (wLP0 * wLP1); let wLP3 : ℝ := (rexp wLP2); let wLP4 : ℝ := P.H; let wLP5 : ℝ := (wLP3 * wLP4); let wLP6 : ℝ := (10 * wLP4); let wLP7 : ℝ := P.K; let wLP8 : ℝ := (wLP6 / wLP7); (@Classical.byContradiction (wLP5 ≤ wLP8) (fun (hLP9 : (¬wLP5 ≤ wLP8)) => let wLP10 : ℝ := wLP7⁻¹; let wLP11 : ℝ := (wLP6 * wLP10); let vLP12 := @Rules.L false wLP11; let vLP13 := @Rules.L false wLP5; let vLP14 := @Rules.L false (2); let wLP15 : ℝ := P.σ.S; let wLP16 : ℝ := (wLP15 ^ 280); let wLP17 : ℝ := (rexp wLP16); let vLP18 := @Rules.L false wLP17; let vLP19 := @Rules.L false wLP16; let vLP20 := @Rules.L false wLP15; let vLP21 := @Rules.L false wLP10; let vLP22 := @Rules.L false wLP7; let vLP23 := @Rules.L false wLP3; let vLP24 := @Rules.Scale.K false 10 1; let vLP25 := @Rules.Scale.K false 2 1; let vLP26 := @Rules.Scale.K false 5 1; let wLP27 : ℕ := (10 ^ 6); let wLP28 : ℝ := wLP27.cast; let vLP29 := @Rules.L false wLP28; let vLP30 := @Rules.Scale.K false 1000000 1; let vLP31 := @Rules.Scale.K false 15625 1; let wLP32 : ℕ := P.s; let wLP33 : ℝ := wLP32.cast; let vLP34 := @Rules.L false wLP33; let vLP35 := @Rules.L false wLP6; let vLP36 := @Rules.L false wLP4; let wLP37 : ℝ := (10000 * wLP1); let wLP38 : ℝ := (rexp wLP37); let vLP39 := @chainSW (0 : ℝ) wLP38 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP37).1) ((scale_bounds P).2.2.2); have lLP40 := linearBound13035573672986536943 wLP6 wLP4 vLP39 (@Rules.Scale.linear wLP6 wLP4 false 10 0 (@Rules.Scale.left (10) wLP4 false 10 1 (@Rules.Scale.nat 10))); let vLP41 := @chainSW (0 : ℝ) wLP17 wLP7 ((Transcendence.Arith.Scl.Rules.exp_false wLP16).1) (digit_lower_bound P); let vLP42 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP6 wLP10).1) lLP40 (((Transcendence.Arith.Scl.Rules.inv_rules false wLP7).2.1) vLP41); let vLP43 := @Rules.Scale.nat wLP27; let vLP44 := @Asym.natLe wLP27 wLP32 ((scale_bounds P).1); have lLP45 := linearBound1641831491450980595 wLP28 Rules.one_rule (@Rules.Scale.linear wLP28 (1) false 1000000 0 vLP43); have lLP46 := linearBound16514466139345605747 vLP12 vLP13 vLP14 wLP17 wLP7 wLP1 vLP18 wLP16 vLP19 vLP20 vLP21 vLP22 vLP23 wLP2 vLP24 vLP25 vLP26 vLP29 vLP30 vLP31 vLP34 vLP35 vLP36 (@liftLt false wLP11 wLP5 (@Asym.realNLe wLP5 wLP8 hLP9) vLP42) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 (digit_lower_bound P) (K_le P) ((Transcendence.Arith.Scl.Rules.exp_false wLP16).2) ((Transcendence.Arith.Scl.Rules.npowLit false wLP15 (280) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP7).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) (@Rules.Scale.Kproduct false 10 1 2 5 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.linear wLP2 wLP1 true 387 0 (@Rules.Scale.left wLP0 wLP1 true 387 1 (@Rules.Scale.negate (387) false 387 1 (@Rules.Scale.nat 387)))) (@Rules.Scale.K2 false) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@Rules.Scale.liftUnit false wLP28 false 1000000 1 vLP43) (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)) (@liftLe false wLP28 wLP33 vLP44 lLP45) (((Transcendence.Arith.Scl.Rules.log_rules false wLP17).2.1) (@RealTerm.weaken (0 : ℝ) wLP17 ((Transcendence.Arith.Scl.Rules.exp_false wLP16).1))) ((Transcendence.Arith.Scl.Rules.log_rules false wLP16).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP15 (280) (Transcendence.Arith.Scl.Rules.powEven 140)).1) (@liftLe false wLP33 wLP15 ((scale_bounds P).2.1) (@chainSW (0 : ℝ) wLP28 wLP33 lLP45 vLP44)) (((Transcendence.Arith.Scl.Rules.Scale.lift false wLP6 wLP4 false 10 1 (Transcendence.Arith.Scl.Rules.Scale.left (10) wLP4 false 10 1 (Transcendence.Arith.Scl.Rules.Scale.nat 10)) (Eq.refl true)).1) vLP39) (((Transcendence.Arith.Scl.Rules.log_rules false wLP7).2.1) (@RealTerm.weaken (0 : ℝ) wLP7 vLP41)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP6 wLP10).2.2.2.2.2.2.2.2.2.2.1) vLP42) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).1) vLP39)); lLP46)))
  obtain ⟨_, ⟨j, rfl⟩, hj, hj'⟩ := cross P (span_pos P 387) low
  exact ⟨j, ⟨low.trans hj, hj'.trans (le_of_eq (by ring))⟩, hj⟩

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma budget (hv : Range P v) :
    connFee P + (costBound P v + strip P.s v + costBound P v) + connFee P ≤ translationBound P := by
  have hstrip : 0 < strip P.s v := exp_pos _
  exact (let wLP0 : ℝ := P.X; let wLP1 : ℝ := (-wLP0); let wLP2 : ℝ := (wLP1 / 2); let wLP3 : ℝ := (rexp wLP2); let wLP4 : ℝ := (wLP3 + wLP3); let wLP5 : ℝ := (costBound P v); let wLP6 : ℕ := P.s; let wLP7 : ℝ := wLP6.cast; let wLP8 : ℝ := (strip wLP7 v); let wLP9 : ℝ := (wLP5 + wLP8); let wLP10 : ℝ := (wLP9 + wLP5); let wLP11 : ℝ := (wLP4 + wLP10); let wLP12 : ℝ := (wLP11 + wLP4); let wLP13 : ℝ := P.σ.S; let wLP14 : ℝ := (wLP13 ^ 220); let wLP15 : ℝ := (-wLP14); let wLP16 : ℝ := (rexp wLP15); (@Classical.byContradiction (wLP12 ≤ wLP16) (fun (hLP17 : (¬wLP12 ≤ wLP16)) => let vLP18 := @Rules.L false wLP5; let wLP19 : ℝ := (wLP13 ^ 230); let wLP20 : ℝ := (-wLP19); let wLP21 : ℝ := (rexp wLP20); let vLP22 := @Rules.L false wLP21; let vLP23 := @Rules.L false (2); let vLP24 := @Rules.L false wLP16; let wLP25 : ℝ := (wLP1 / 5); let wLP26 : ℝ := (rexp wLP25); let vLP27 := @Rules.L false wLP15; let vLP28 := @Rules.L false (1); let vLP29 := @Rules.L false wLP14; let vLP30 := @Rules.L false wLP13; let vLP31 := @Rules.L false wLP7; let wLP32 : ℕ := (10 ^ 6); let wLP33 : ℝ := wLP32.cast; let vLP34 := @Rules.L false wLP33; let vLP35 := @Rules.Scale.K false 1000000 1; let vLP36 := @Rules.Scale.K false 2 1; let vLP37 := @Rules.Scale.K false 15625 1; let vLP38 := @Rules.Scale.K2 false; have lLP39 := linearBound14098799684080148085 vLP36 vLP23 Transcendence.Arith.Scl.Rules.log_two_false.1 vLP38; let vLP40 := @Rules.Scale.K false 5 1; have lLP41 := linearBound6497414349204489324 vLP40 vLP23 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); let vLP42 := @Rules.Scale.Kpower false 15625 6 5 (Eq.refl true); have lLP43 := linearBound17579110205602800253 vLP37 vLP40 lLP41 vLP42; let vLP44 := @Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true); have lLP45 := linearBound5453296106465186747 vLP35 vLP36 vLP37 lLP39 lLP43 vLP44; let vLP46 := @Rules.Scale.nat wLP32; let vLP47 := @Rules.Scale.liftUnit false wLP33 false 1000000 1 vLP46; have lLP48 := linearBound8334996119584232403 vLP34 vLP35 lLP45 vLP47; let vLP49 := @Asym.natLe wLP32 wLP6 ((scale_bounds P).1); have lLP50 := linearBound1641831491450980595 wLP33 Rules.one_rule (@Rules.Scale.linear wLP33 (1) false 1000000 0 vLP46); let vLP51 := @liftLe false wLP33 wLP7 vLP49 lLP50; have lLP52 := linearBound16692554440304503606 vLP31 vLP34 lLP48 vLP51; let vLP53 := @chainSW (0 : ℝ) wLP33 wLP7 lLP50 vLP49; let vLP54 := @liftLe false wLP7 wLP13 ((scale_bounds P).2.1) vLP53; have lLP55 := linearBound16692554440304503606 vLP30 vLP31 lLP52 vLP54; have lLP56 := linearBound4296915979490085751 vLP29 vLP30 lLP55 ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (220) (Eq.refl true)).2.2.1); have lLP57 := linearBound15195490982645172282 wLP14 vLP29 lLP56 ((Transcendence.Arith.Scl.Rules.log_rules false wLP14).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP13 (220) (Transcendence.Arith.Scl.Rules.powEven 110)).1); have lLP58 := linearBound17798501808968478528 wLP15 wLP14 lLP57 (@Rules.neg_rule wLP14); have lLP59 := linearBound15514623104489703325 wLP15 lLP58 Rules.one_rule; have lLP60 := linearBound17793059364664089148 vLP23 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP61 := @Rules.L_neg false wLP14; have lLP62 := linearBound4332038611554293035 vLP27 vLP29 lLP56 vLP61; have lLP63 := linearBound15971532099821077264 vLP28 vLP23 vLP27 (@RealTerm.eqLe vLP28 (0 : ℝ) (@Rules.log_one_rule false)) lLP60 lLP62 Rules.one_rule; let vLP64 := @RealTerm.notLe (-wLP15) (18446744073709551616 * (1)) (@revLe (@RealTerm.le (-wLP15) (18446744073709551616 * (1))) vLP27 (vLP28 + (64 * vLP23)) (@Rules.compareLe false true false 0 64 wLP15 (1) lLP59) lLP63); let vLP65 := @Rules.L false wLP20; let vLP66 := @Rules.L false wLP19; have lLP67 := linearBound17712222719364760508 vLP66 vLP30 lLP55 ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (230) (Eq.refl true)).2.2.1); have lLP68 := linearBound10319108632517236280 wLP19 vLP66 lLP67 ((Transcendence.Arith.Scl.Rules.log_rules false wLP19).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP13 (230) (Transcendence.Arith.Scl.Rules.powEven 115)).1); have lLP69 := linearBound3319758513019775455 wLP20 wLP19 lLP68 (@Rules.neg_rule wLP19); have lLP70 := linearBound13062855562271067491 wLP20 lLP69 Rules.one_rule; have lLP71 := linearBound10240681342770080067 vLP27 vLP23 vLP65 vLP40 vLP66 vLP29 vLP30 vLP34 vLP35 vLP36 vLP37 vLP31 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.L_neg false wLP19) vLP61 ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (230) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (220) (Eq.refl true)).2.2.1) vLP47 vLP44 vLP38 vLP42 vLP51 vLP54; let vLP72 := @Rules.L false wLP3; let wLP73 : ℝ := ((2)⁻¹); let wLP74 : ℝ := (wLP1 * wLP73); let vLP75 := @Rules.L false wLP74; let vLP76 := @Rules.L false wLP1; let vLP77 := @Rules.Scale.K false 1 2; let vLP78 := @Rules.L false wLP0; let wLP79 : ℝ := (wLP13 ^ 300); let vLP80 := @Rules.L false wLP79; have lLP81 := linearBound2195068009318849335 vLP80 vLP30 lLP55 ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (300) (Eq.refl true)).2.2.1); let vLP82 := ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (300) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP7 wLP13 vLP53 ((scale_bounds P).2.1)); let vLP83 := @liftLe false wLP79 wLP0 ((scale_bounds P).2.2.1) vLP82; have lLP84 := linearBound7986335297471232852 vLP78 vLP80 lLP81 vLP83; let vLP85 := @Rules.L_neg false wLP0; have lLP86 := linearBound8719839268941140849 vLP76 vLP78 lLP84 vLP85; have lLP87 := linearBound14678289325516672373 vLP36 vLP23 lLP60 vLP38; let vLP88 := @Rules.Scale.Kinv false 2; have lLP89 := linearBound16516095736635512186 vLP77 vLP36 lLP87 vLP88; have lLP90 := linearBound5893579633131836170 wLP1 wLP0 (@chainSW (0 : ℝ) wLP79 wLP0 vLP82 ((scale_bounds P).2.2.1)) (@Rules.neg_rule wLP0); let vLP91 := ((Transcendence.Arith.Scl.Rules.Scale.lift false wLP74 wLP1 false 1 2 (Transcendence.Arith.Scl.Rules.Scale.right wLP1 wLP73 false 1 2 (Transcendence.Arith.Scl.Rules.Scale.inv (2) false 2 1 (Transcendence.Arith.Scl.Rules.Scale.nat 2))) (Eq.refl true)).2) lLP90; have lLP92 := linearBound11623894394701168360 vLP75 vLP76 vLP77 lLP86 lLP89 vLP91; have lLP93 := linearBound16685182244674746185 wLP1 wLP0 (@chainWW (0 : ℝ) wLP79 wLP0 ((Transcendence.Arith.Scl.Rules.powEvenRules wLP13 (300) (Transcendence.Arith.Scl.Rules.powEven 150)).1) ((scale_bounds P).2.2.1)) (@Rules.neg_rule wLP0); have lLP94 := linearBound1196809415320053656 wLP74 wLP1 lLP93 (@Rules.Scale.linear wLP74 wLP1 false 1 1 (@Rules.Scale.right wLP1 wLP73 false 1 2 (@Rules.Scale.inv (2) false 2 1 (@Rules.Scale.nat 2)))); have lLP95 := linearBound15175051749767463326 wLP74 vLP75 lLP92 (((Transcendence.Arith.Scl.Rules.log_rules false wLP74).2.2) lLP94); have lLP96 := linearBound9627106353494914608 wLP74 lLP95 Rules.one_rule; have lLP97 := linearBound1459555302362965335 vLP27 vLP23 vLP75 vLP40 vLP80 vLP30 vLP29 vLP76 vLP78 vLP34 vLP35 vLP36 vLP37 vLP77 vLP31 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (300) (Eq.refl true)).2.2.1) vLP61 vLP85 ((Transcendence.Arith.Scl.Rules.npowLit false wLP13 (220) (Eq.refl true)).2.2.1) vLP47 vLP44 vLP88 vLP38 vLP42 vLP51 vLP54 vLP83 vLP91; have lLP98 := linearBound1517201969798169721 vLP72 vLP23 vLP24 wLP74 wLP15 Transcendence.Arith.Scl.Rules.log_two_false.2 Rules.one_rule ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) vLP64 (@RealTerm.notLe (-wLP74) (256 * (-wLP15)) (@revLe (@RealTerm.le (-wLP74) (256 * (-wLP15))) vLP75 (vLP27 + (8 * vLP23)) (@Rules.compareLe false true true 0 8 wLP74 wLP15 lLP96) lLP97)); have lLP99 := linearBound8006934303997670355 wLP16 wLP5 wLP8 wLP3 wLP12 wLP11 wLP4 wLP10 wLP9 (Range.strip_le hv) hstrip (@Asym.realNLe wLP12 wLP16 hLP17) (@Rules.add_rule wLP11 wLP4) (@Rules.add_rule wLP4 wLP10) (@Rules.add_rule wLP3 wLP3) (@Rules.add_rule wLP9 wLP5) (@Rules.add_rule wLP5 wLP8) (@RealTerm.notLe wLP16 (16 * wLP3) (@revLe (@RealTerm.le wLP16 (16 * wLP3)) vLP24 (vLP72 + (4 * vLP23)) (@Rules.compareLe false false false 0 4 wLP16 wLP3 ((Transcendence.Arith.Scl.Rules.exp_false wLP15).1)) lLP98)); have lLP100 := linearBound10673174897232659004 vLP18 vLP22 vLP23 wLP20 vLP24 wLP15 (@liftLe false wLP5 wLP21 ((Range.admissible hv).right) (costBound_pos P v)) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((Transcendence.Arith.Scl.Rules.exp_false wLP20).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) vLP64 (@RealTerm.notLe (-wLP20) (256 * (-wLP15)) (@revLe (@RealTerm.le (-wLP20) (256 * (-wLP15))) vLP65 (vLP27 + (8 * vLP23)) (@Rules.compareLe false true true 0 8 wLP20 wLP15 lLP70) lLP71)) (@Rules.compareLe false false false 0 3 wLP16 wLP5 ((Transcendence.Arith.Scl.Rules.exp_false wLP15).1) lLP99); lLP100)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma via_path (hv : Range P v) (big : 10 * P.H / P.K ≤ v)
    (A : Arc b (span P 387) v (costBound P v) e) :
    Nonempty (CentralTransport C L (e + 3)) := by
  refine ⟨{
    I := A.I × b.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card b.card
    mask := b.box ∘ Prod.snd
    even := b.even.comp EvenFibers.snd
    trip := ?_ }⟩
  intro y hy
  have small := hy.star.trans (exp_le_exp.mpr (show _ ≤ v / 2 by
    exact (let wLP0 : ℝ := P.H; let wLP1 : ℝ := (3 * wLP0); let wLP2 : ℝ := P.K; let wLP3 : ℝ := (wLP1 / wLP2); let wLP4 : ℝ := (v / 2); (@Classical.byContradiction (wLP3 ≤ wLP4) (fun (hLP5 : (¬wLP3 ≤ wLP4)) => let wLP6 : ℝ := wLP2⁻¹; let wLP7 : ℝ := (wLP6 * wLP0); let wLP8 : ℝ := (10 * wLP0); let wLP9 : ℝ := (wLP8 * wLP6); let wLP10 : ℝ := ((2)⁻¹); let wLP11 : ℝ := (v * wLP10); let wLP12 : ℝ := (wLP1 * wLP6); let wLP13 : ℝ := P.σ.S; let wLP14 : ℝ := (wLP13 ^ 280); let wLP15 : ℝ := (rexp wLP14); let wLP16 : ℝ := P.X; let wLP17 : ℝ := (10000 * wLP16); let wLP18 : ℝ := (rexp wLP17); let wLP19 : ℝ := (wLP6 * wLP8); let wLP20 : ℝ := (wLP6 * 1); let wLP21 : ℝ := (wLP8 * wLP20); let wLP22 : ℝ := (wLP8 * 1); let vLP23 := @Monomial.Proof.single wLP6; let vLP24 := @Monomial.Proof.single wLP8; let vLP25 := @Monomial.Proof.rfl' wLP7; let wLP26 : ℝ := (wLP6 * wLP1); let wLP27 : ℝ := (wLP1 * 1); let wLP28 : ℝ := (wLP6 * wLP27); let vLP29 := @Monomial.Proof.single wLP1; have lLP30 := linearBound2201975628694406258 wLP7 wLP9 v wLP11 wLP12 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP6 wLP0).1) (((Transcendence.Arith.Scl.Rules.inv_rules false wLP2).2.1) (@chainSW (0 : ℝ) wLP15 wLP2 ((Transcendence.Arith.Scl.Rules.exp_false wLP14).1) (digit_lower_bound P))) (@chainSW (0 : ℝ) wLP18 wLP0 ((Transcendence.Arith.Scl.Rules.exp_false wLP17).1) ((scale_bounds P).2.2.2))) big (@Asym.realNLe wLP3 wLP4 hLP5) (@Rules.Scale.linear wLP11 v false 1 1 (@Rules.Scale.right v wLP10 false 1 2 (@Rules.Scale.inv (2) false 2 1 (@Rules.Scale.nat 2)))) (@Monomial.Proof.dist wLP6 wLP8 (10 * wLP0) wLP9 (10 * wLP7) (@Monomial.Proof.join wLP19 wLP9 wLP21 (@Monomial.Proof.merge wLP6 wLP8 wLP20 wLP22 wLP21 vLP23 vLP24 (@Monomial.Proof.takeR wLP8 wLP20 (1) wLP20 (@Monomial.Proof.right wLP20))) (@Monomial.Proof.merge wLP8 wLP6 wLP22 wLP20 wLP21 vLP24 vLP23 (@Monomial.Proof.takeL wLP8 (1) wLP20 wLP20 (@Monomial.Proof.left wLP20)))) (@Monomial.Proof.scale wLP6 10 wLP0 wLP7 vLP25) (@Rules.Scale.linear wLP8 wLP0 false 10 0 (@Rules.Scale.left (10) wLP0 false 10 1 (@Rules.Scale.nat 10)))) (@Monomial.Proof.dist wLP6 wLP1 (3 * wLP0) wLP12 (3 * wLP7) (@Monomial.Proof.join wLP26 wLP12 wLP28 (@Monomial.Proof.merge wLP6 wLP1 wLP20 wLP27 wLP28 vLP23 vLP29 (@Monomial.Proof.takeL wLP6 (1) wLP27 wLP27 (@Monomial.Proof.left wLP27))) (@Monomial.Proof.merge wLP1 wLP6 wLP27 wLP20 wLP28 vLP29 vLP23 (@Monomial.Proof.takeR wLP6 wLP27 (1) wLP27 (@Monomial.Proof.right wLP27)))) (@Monomial.Proof.scale wLP6 3 wLP0 wLP7 vLP25) (@Rules.Scale.linear wLP1 wLP0 false 3 0 (@Rules.Scale.left (3) wLP0 false 3 1 (@Rules.Scale.nat 3)))); lLP30)))))
  let u := central P.s (y P.star)
  have top : FoldableTransport C b.enc Box.val (fun w : Box P.s v => u * w.val) (strip P.s v) :=
    .of_match (boxTheorems.match_central (s_min P) hv.large _ small)
  have around :=
    (A.ride.trans (top.replicate A.even_right)).trans (A.ride.symm.leftTranslate u)
  exact (b.wrap y hy (x := fun i => (A.left i).val) (fun i => tiny_box P _) around).mono
    (budget hv)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem middle (P : ProbeParameters) {L : ℝ}
    (hL : span P 300 ≤ L) (hL' : L ≤ P.H) :
    ∃ e : ℕ, ∀ C : Setup P, Nonempty (CentralTransport C L e) := by
  obtain ⟨j, hv, big⟩ := reach P
  refine ⟨1 + 4*j + 3, fun C => ?_⟩
  obtain ⟨b⟩ := exists_pad C hL hL'
  obtain ⟨A⟩ := path b j hv
  exact via_path hv big A

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

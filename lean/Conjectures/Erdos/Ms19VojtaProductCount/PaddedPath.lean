import Conjectures.Erdos.Ms19VojtaProductCount.TransportPadding
import Conjectures.Erdos.Ms19VojtaProductCount.FoldableTransport
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Erdos.Ms19VojtaProductCount.SmallMasks
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities3
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part043Slot
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities5

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Padding

section

open OAI.Linear.Padding

open OAI.NumberTheory.Transcendence.Arith.Scl

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom reduce reduceHom_reduce)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def FitsLabel (x : Label P → Mask P) : Prop :=
  ∀ i, i ≠ P.star → Tiny (span P 380) (x i) ∧
    reduceHom P.s (P.prime i) (x i) = reduceHom P.s (P.prime i) (x P.star)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def rep (x : Mask P) (i : Label P) : Mask P :=
  if i = P.star then x else reduce (P.prime i) x

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma rep_star (x : Mask P) : rep x P.star = x := ite_eq_left rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma fits_rep (x : Mask P) : FitsLabel (rep x) := by
  intro i hi
  rw [rep_star, rep, ite_eq_right hi]
  exact ⟨(tiny_reduce P hi x).mono (by exact (let wLP0 : ℝ := (-385); let wLP1 : ℝ := P.X; let wLP2 : ℝ := (wLP0 * wLP1); let wLP3 : ℝ := (Real.exp wLP2); let wLP4 : ℝ := P.H; let wLP5 : ℝ := (wLP3 * wLP4); let wLP6 : ℝ := (-380); let wLP7 : ℝ := (wLP6 * wLP1); let wLP8 : ℝ := (Real.exp wLP7); let wLP9 : ℝ := (wLP8 * wLP4); (@Classical.byContradiction (wLP5 ≤ wLP9) (fun (hLP10 : (¬wLP5 ≤ wLP9)) => let vLP11 := @Rules.L false wLP5; let vLP12 := @Rules.L false wLP3; let vLP13 := @Rules.L false wLP4; let vLP14 := @Rules.L false (2); let wLP15 : ℝ := P.σ.S; let wLP16 : ℝ := (wLP15 ^ 300); let vLP17 := @Rules.L false wLP16; let vLP18 := @Rules.L false wLP15; let vLP19 := @Rules.L false wLP8; let wLP20 : ℕ := (10 ^ 6); let wLP21 : ℝ := wLP20.cast; let vLP22 := @Rules.L false wLP21; let vLP23 := @Rules.Scale.K false 1000000 1; let vLP24 := @Rules.Scale.K false 2 1; let vLP25 := @Rules.Scale.K false 15625 1; let vLP26 := @Rules.Scale.K false 5 1; let wLP27 : ℕ := P.s; let wLP28 : ℝ := wLP27.cast; let vLP29 := @Rules.L false wLP28; let vLP30 := @Rules.L false wLP9; let wLP31 : ℝ := (10000 * wLP1); let wLP32 : ℝ := (Real.exp wLP31); let vLP33 := @chainSW (0 : ℝ) wLP32 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP31).1) ((scale_bounds P).2.2.2); let vLP34 := @Rules.Scale.nat wLP20; let vLP35 := @Asym.natLe wLP20 wLP27 ((scale_bounds P).1); have lLP36 := linearBound1641831491450980595 wLP21 Rules.one_rule (@Rules.Scale.linear wLP21 (1) false 1000000 0 vLP34); let vLP37 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP7).1) vLP33; have lLP38 := linearBound6230741945039208627 vLP11 vLP12 vLP13 vLP14 wLP16 wLP1 vLP17 vLP18 vLP19 wLP7 wLP2 vLP22 vLP23 vLP24 vLP25 vLP26 vLP29 vLP30 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).1) vLP33)) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP15 (300) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP7).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) (@Rules.Scale.linear wLP7 wLP1 true 380 0 (@Rules.Scale.left wLP6 wLP1 true 380 1 (@Rules.Scale.negate (380) false 380 1 (@Rules.Scale.nat 380)))) (@Rules.Scale.linear wLP2 wLP1 true 385 0 (@Rules.Scale.left wLP0 wLP1 true 385 1 (@Rules.Scale.negate (385) false 385 1 (@Rules.Scale.nat 385)))) (@Rules.Scale.liftUnit false wLP21 false 1000000 1 vLP34) (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 false) (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe false wLP21 wLP28 vLP35 lLP36) ((Transcendence.Arith.Scl.Rules.log_rules false wLP16).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP15 (300) (Transcendence.Arith.Scl.Rules.powEven 150)).1) (@liftLe false wLP28 wLP15 ((scale_bounds P).2.1) (@chainSW (0 : ℝ) wLP21 wLP28 lLP36 vLP35)) (@liftLt false wLP9 wLP5 (@Asym.realNLe wLP5 wLP9 hLP10) vLP37) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 wLP4).2.2.2.2.2.2.2.2.2.2.1) vLP37); lLP38)))),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad C L)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def enc (i : Label P) (x : Mask P) (j : b.I) : Mask P :=
  b.mask j * rep x i

variable {x y : Label P → Mask P}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x P.star = y P.star) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (delta P) := by
  classical
  refine CongruentTransport.mk (transport_one ?_) ?_
  · simp [h]
    unfold delta
    positivity
  · intro i hi
    obtain ⟨R, good, eq⟩ := b.repair i hi (hx i hi).1 (hy i hi).1
      (by rw [(hx i hi).2, (hy i hi).2, h])
    exact ⟨R, good, eq.trans (red_one _).symm⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem to_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.mask j * x i) (fun i j => b.enc i (x P.star) j)
      (delta P) :=
  b.amendment hx (fits_rep (x P.star)) (rep_star _).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem of_enc (hx : FitsLabel x) :
    CongruentTransport C (fun i j => b.enc i (x P.star) j) (fun i j => b.mask j * x i)
      (delta P) :=
  b.amendment (fits_rep (x P.star)) hx (rep_star _)

end Pad
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

end
end
end

-- Padded Path

section

open OAI.Linear.PaddedPath

open OAI.NumberTheory.Transcendence.Arith.Scl

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
local instance projectPaddedPaths_ne_zero : (fun {α : Sort _} (_ : α) => α) @s_ne_zero := @s_ne_zero

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
structure Admissible (P : ProbeParameters) (y : Label P → ℤ) : Prop where
  star : |(y P.star : ℝ)| ≤ exp (3 * P.H / P.K)
  small : ∀ i, i ≠ P.star → |(y i : ℝ)| ≤ exp (span P 388)
  cong : ∀ i, i ≠ P.star → (P.prime i : ℤ)^P.s ∣ y P.star - y i

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def connFee (P : ProbeParameters) : ℝ :=
  delta P + delta P

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem Pad.start {x : Mask P} (hx : Tiny (span P 380) x) :
    CongruentTransport C (fun _ => b.mask) (fun i => b.enc i x)
      (connFee P) := by
  have hx' : FitsLabel (P := P) (fun _ => x) := fun _ _ => ⟨hx, rfl⟩
  exact (CongruentTransport.of_match C (b.match_small hx) (fun _ => id)).trans
    (b.to_enc (x := fun _ => x) hx')

variable (y : Label P → ℤ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem Pad.stop {x : Mask P} (hx : Tiny (span P 380) x)
    (h : FitsLabel (fun i => central P.s (y i) * x)) :
    CongruentTransport C (fun i => b.enc i (central P.s (y P.star) * x))
      (fun i j => central P.s (y i) * b.mask j) (connFee P) := by
  refine (b.of_enc (x := fun i => central P.s (y i) * x) h).trans (l' := delta P) ?_

  have comm (i) (u : Mask P) :
      u * (central P.s (y i) * x) = central P.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact CongruentTransport.of_match C (b.match_small hx).symm (fun i u => central P.s (y i) * u)

variable (hy : Admissible P y)
include hy

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma fits_central {x : Mask P} (hx : Tiny (span P 385) x) :
    FitsLabel (fun i => central P.s (y i) * x) := by
  intro i hi
  refine ⟨((Tiny.central (span_pos P _).le (hy.small i hi)).mul hx).mono
    (by exact (let wLP0 : ℕ := P.s; let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := (-388); let wLP3 : ℝ := P.X; let wLP4 : ℝ := (wLP2 * wLP3); let wLP5 : ℝ := (rexp wLP4); let wLP6 : ℝ := P.H; let wLP7 : ℝ := (wLP5 * wLP6); let wLP8 : ℝ := (wLP1 + wLP7); let wLP9 : ℝ := (-385); let wLP10 : ℝ := (wLP9 * wLP3); let wLP11 : ℝ := (rexp wLP10); let wLP12 : ℝ := (wLP11 * wLP6); let wLP13 : ℝ := (wLP8 + wLP12); let wLP14 : ℝ := (-380); let wLP15 : ℝ := (wLP14 * wLP3); let wLP16 : ℝ := (rexp wLP15); let wLP17 : ℝ := (wLP16 * wLP6); (@Classical.byContradiction (wLP13 ≤ wLP17) (fun (hLP18 : (¬wLP13 ≤ wLP17)) => let vLP19 := @Rules.L false (2); let wLP20 : ℝ := P.σ.S; let wLP21 : ℝ := (wLP20 ^ 300); let vLP22 := @Rules.L false wLP21; let vLP23 := @Rules.L false wLP20; let wLP24 : ℝ := (10000 * wLP3); let wLP25 : ℝ := (rexp wLP24); let vLP26 := @Rules.L false wLP25; let vLP27 := @Rules.L false wLP5; let vLP28 := @Rules.L false wLP6; let vLP29 := @Rules.L false wLP1; let vLP30 := @Rules.L false wLP7; let vLP31 := @Rules.Scale.linear wLP4 wLP3 true 388 0 (@Rules.Scale.left wLP2 wLP3 true 388 1 (@Rules.Scale.negate (388) false 388 1 (@Rules.Scale.nat 388))); let wLP32 : ℕ := (10 ^ 6); let wLP33 : ℝ := wLP32.cast; let vLP34 := @Rules.Scale.nat wLP32; have lLP35 := linearBound1641831491450980595 wLP33 Rules.one_rule (@Rules.Scale.linear wLP33 (1) false 1000000 0 vLP34); let vLP36 := @Asym.natLe wLP32 wLP0 ((scale_bounds P).1); let vLP37 := @chainSW (0 : ℝ) wLP33 wLP1 lLP35 vLP36; let vLP38 := @liftLe false wLP1 wLP20 ((scale_bounds P).2.1) vLP37; let vLP39 := @chainSW (0 : ℝ) wLP25 wLP6 ((Transcendence.Arith.Scl.Rules.exp_false wLP24).1) ((scale_bounds P).2.2.2); let vLP40 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP5 wLP6).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).1) vLP39; let vLP41 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP5 wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP40; let vLP42 := @Rules.L false (1); have lLP43 := linearBound17793059364664089148 vLP19 Transcendence.Arith.Scl.Rules.log_two_false.2; let vLP44 := @Rules.L false wLP33; let vLP45 := @Rules.Scale.K false 1000000 1; let vLP46 := @Rules.Scale.K false 2 1; let vLP47 := @Rules.Scale.K false 15625 1; have lLP48 := linearBound14098799684080148085 vLP46 vLP19 Transcendence.Arith.Scl.Rules.log_two_false.1 (@Rules.Scale.K2 false); let vLP49 := @Rules.Scale.K false 5 1; have lLP50 := linearBound6497414349204489324 vLP49 vLP19 Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP51 := linearBound17579110205602800253 vLP47 vLP49 lLP50 (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)); have lLP52 := linearBound5453296106465186747 vLP45 vLP46 vLP47 lLP48 lLP51 (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)); have lLP53 := linearBound8334996119584232403 vLP44 vLP45 lLP52 (@Rules.Scale.liftUnit false wLP33 false 1000000 1 vLP34); have lLP54 := linearBound16692554440304503606 vLP29 vLP44 lLP53 (@liftLe false wLP33 wLP1 vLP36 lLP35); have lLP55 := linearBound16692554440304503606 vLP23 vLP29 lLP54 vLP38; have lLP56 := linearBound2195068009318849335 vLP22 vLP23 lLP55 ((Transcendence.Arith.Scl.Rules.npowLit false wLP20 (300) (Eq.refl true)).2.2.1); have lLP57 := linearBound15131096269418115979 vLP42 vLP19 vLP22 (@RealTerm.eqLe vLP42 (0 : ℝ) (@Rules.log_one_rule false)) lLP43 lLP56 Rules.one_rule; let vLP58 := @RealTerm.notLe wLP21 (18446744073709551616 * (1)) (@revLe (@RealTerm.le wLP21 (18446744073709551616 * (1))) vLP22 (vLP42 + (64 * vLP19)) (@Rules.compareLe false false false 0 64 wLP21 (1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP20 (300) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP1 wLP20 vLP37 ((scale_bounds P).2.1)))) lLP57); let vLP59 := @Rules.L false wLP17; let vLP60 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP16 wLP6).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).1) vLP39; let vLP61 := @Rules.L false wLP16; let vLP62 := @Rules.Scale.linear wLP15 wLP3 true 380 0 (@Rules.Scale.left wLP14 wLP3 true 380 1 (@Rules.Scale.negate (380) false 380 1 (@Rules.Scale.nat 380))); let vLP63 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP16 wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP60; have lLP64 := linearBound18368545458356942336 vLP30 vLP19 vLP59 wLP21 wLP3 vLP61 wLP15 vLP27 wLP4 vLP28 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) vLP62 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) vLP31 vLP63 vLP41 vLP58; let vLP65 := @Rules.L false wLP12; let vLP66 := @Rules.L false wLP11; have lLP67 := linearBound37847830698654605 vLP65 vLP19 vLP59 wLP21 wLP3 vLP61 wLP15 vLP66 wLP10 vLP28 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP15).2) vLP62 ((Transcendence.Arith.Scl.Rules.exp_false wLP10).2) (@Rules.Scale.linear wLP10 wLP3 true 385 0 (@Rules.Scale.left wLP9 wLP3 true 385 1 (@Rules.Scale.negate (385) false 385 1 (@Rules.Scale.nat 385)))) vLP63 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP11 wLP6).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP11 wLP6).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP10).1) vLP39)) vLP58; have lLP68 := linearBound16993249908602289066 wLP7 wLP1 wLP17 wLP13 wLP8 wLP12 (@Asym.realNLe wLP13 wLP17 hLP18) (@Rules.add_rule wLP8 wLP12) (@Rules.add_rule wLP1 wLP7) (@RealTerm.notLe wLP17 (4 * wLP7) (@revLe (@RealTerm.le wLP17 (4 * wLP7)) vLP59 (vLP30 + (2 * vLP19)) (@Rules.compareLe false false false 0 2 wLP17 wLP7 vLP60) lLP64)) (@RealTerm.notLe wLP17 (4 * wLP12) (@revLe (@RealTerm.le wLP17 (4 * wLP12)) vLP59 (vLP65 + (2 * vLP19)) (@Rules.compareLe false false false 0 2 wLP17 wLP12 vLP60) lLP67)); have lLP69 := linearBound17467614194003160791 vLP19 wLP21 wLP3 vLP22 vLP23 vLP26 wLP24 vLP27 wLP4 vLP28 vLP29 vLP30 Transcendence.Arith.Scl.Rules.log_two_false.1 Rules.one_rule ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP20 (300) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP24).2) (@Rules.Scale.linear wLP24 wLP3 false 10000 0 (@Rules.Scale.left (10000) wLP3 false 10000 1 (@Rules.Scale.nat 10000))) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) vLP31 (@liftLe false wLP25 wLP6 ((scale_bounds P).2.2.2) ((Transcendence.Arith.Scl.Rules.exp_false wLP24).1)) ((Transcendence.Arith.Scl.Rules.log_rules false wLP21).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP20 (300) (Transcendence.Arith.Scl.Rules.powEven 150)).1) vLP38 vLP41 vLP58 (@Rules.compareLe false false false 1 0 wLP7 wLP1 vLP40 lLP68); lLP69)))), ?_⟩
  have he : (y P.star : ZMod (P.prime i ^ P.s)) = y i := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact hy.cong i hi
  simp only [map_mul, reduceHom_central, he]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem Pad.wrap {J : Type} [Fintype J] {x : J → Mask P} (hx : ∀ j, Tiny (span P 385) (x j))
    {l : ℝ}
    (t : FoldableTransport C b.enc x (fun j => central P.s (y P.star) * x j) l) :
    CongruentTransport C (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central P.s (y i) * b.mask j.2)
      (connFee P + l + connFee P) := by
  have hx' j : Tiny (span P 380) (x j) := (hx j).mono (by exact (let wLP0 : ℝ := (-385); let wLP1 : ℝ := P.X; let wLP2 : ℝ := (wLP0 * wLP1); let wLP3 : ℝ := (rexp wLP2); let wLP4 : ℝ := P.H; let wLP5 : ℝ := (wLP3 * wLP4); let wLP6 : ℝ := (-380); let wLP7 : ℝ := (wLP6 * wLP1); let wLP8 : ℝ := (rexp wLP7); let wLP9 : ℝ := (wLP8 * wLP4); (@Classical.byContradiction (wLP5 ≤ wLP9) (fun (hLP10 : (¬wLP5 ≤ wLP9)) => let vLP11 := @Rules.L false wLP5; let vLP12 := @Rules.L false wLP3; let vLP13 := @Rules.L false wLP4; let vLP14 := @Rules.L false (2); let wLP15 : ℝ := P.σ.S; let wLP16 : ℝ := (wLP15 ^ 300); let vLP17 := @Rules.L false wLP16; let vLP18 := @Rules.L false wLP15; let vLP19 := @Rules.L false wLP8; let wLP20 : ℕ := (10 ^ 6); let wLP21 : ℝ := wLP20.cast; let vLP22 := @Rules.L false wLP21; let vLP23 := @Rules.Scale.K false 1000000 1; let vLP24 := @Rules.Scale.K false 2 1; let vLP25 := @Rules.Scale.K false 15625 1; let vLP26 := @Rules.Scale.K false 5 1; let wLP27 : ℕ := P.s; let wLP28 : ℝ := wLP27.cast; let vLP29 := @Rules.L false wLP28; let vLP30 := @Rules.L false wLP9; let wLP31 : ℝ := (10000 * wLP1); let wLP32 : ℝ := (rexp wLP31); let vLP33 := @chainSW (0 : ℝ) wLP32 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP31).1) ((scale_bounds P).2.2.2); let vLP34 := @Rules.Scale.nat wLP20; let vLP35 := @Asym.natLe wLP20 wLP27 ((scale_bounds P).1); have lLP36 := linearBound1641831491450980595 wLP21 Rules.one_rule (@Rules.Scale.linear wLP21 (1) false 1000000 0 vLP34); let vLP37 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP7).1) vLP33; have lLP38 := linearBound6230741945039208627 vLP11 vLP12 vLP13 vLP14 wLP16 wLP1 vLP17 vLP18 vLP19 wLP7 wLP2 vLP22 vLP23 vLP24 vLP25 vLP26 vLP29 vLP30 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).1) vLP33)) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 ((scale_bounds P).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP15 (300) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false wLP7).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) (@Rules.Scale.linear wLP7 wLP1 true 380 0 (@Rules.Scale.left wLP6 wLP1 true 380 1 (@Rules.Scale.negate (380) false 380 1 (@Rules.Scale.nat 380)))) (@Rules.Scale.linear wLP2 wLP1 true 385 0 (@Rules.Scale.left wLP0 wLP1 true 385 1 (@Rules.Scale.negate (385) false 385 1 (@Rules.Scale.nat 385)))) (@Rules.Scale.liftUnit false wLP21 false 1000000 1 vLP34) (@Rules.Scale.Kproduct false 1000000 6 2 15625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 false) (@Rules.Scale.Kpower false 15625 6 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe false wLP21 wLP28 vLP35 lLP36) ((Transcendence.Arith.Scl.Rules.log_rules false wLP16).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP15 (300) (Transcendence.Arith.Scl.Rules.powEven 150)).1) (@liftLe false wLP28 wLP15 ((scale_bounds P).2.1) (@chainSW (0 : ℝ) wLP21 wLP28 lLP36 vLP35)) (@liftLt false wLP9 wLP5 (@Asym.realNLe wLP5 wLP9 hLP10) vLP37) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP8 wLP4).2.2.2.2.2.2.2.2.2.2.1) vLP37); lLP38))))
  have path := FoldableTransport.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (CongruentTransport.trans ?_ path).trans ?_
  · exact CongruentTransport.batch fun j => b.start (x := x j) (hx' j)
  · exact CongruentTransport.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y hy (x := x j) (hx j))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

end
end
end

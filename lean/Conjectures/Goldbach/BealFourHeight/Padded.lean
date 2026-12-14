import Conjectures.Goldbach.BealFourHeight.CompareFacts
import Conjectures.Goldbach.BealFourHeight.Short
import Conjectures.Goldbach.BealFourHeight.Parameters
import Conjectures.Goldbach.BealFourHeight.Positions
import Conjectures.Goldbach.BealFourHeight.BoxExpand
import Conjectures.Goldbach.BealFourHeight.Plan

open OAI.NumberTheory.Transcendence.Arith.Scl
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Fold/PaddedPath.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
    (b : Pad p P L)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
def connectorCost (p : Params) : p.Label → ℝ :=
  labelCost 0 (p.q * p.X ^ 200)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
def connectorLeak (p : Params) : ℝ :=
  1 / p.X ^ 50 + 1 / p.X ^ 50

set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
theorem Pad.start {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x) :
    FamilyTrip P Subtype.val (fun _ => b.mask) (fun i => b.enc i x)
      (connectorCost p) (connectorLeak p) := by
  rw [← zero_add (connectorCost p)]
  have hx' : FitsLabel (p := p) (fun _ => x) := fun _ => ⟨hx, rfl⟩
  exact (FamilyTrip.of_match P (b.match_small hx) (fun _ => id)).trans (b.to_enc hx')

variable (y : p.Label → ℤ)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
theorem Pad.stop {x : G p.s ℤ} (hx : Tiny (p.X ^ 10) x)
    (h : FitsLabel (fun i => central p.s (y i) * x)) :
    FamilyTrip P Subtype.val (fun i => b.enc i (central p.s (y none) * x))
      (fun i j => central p.s (y i) * b.mask j) (connectorCost p) (connectorLeak p) := by
  rw [← add_zero (connectorCost p)]
  refine (b.of_enc h).trans (l' := 1 / p.X ^ 50) ?_

  have comm (i) (u : G p.s ℤ) :
      u * (central p.s (y i) * x) = central p.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact FamilyTrip.of_match P (b.match_small hx).symm (fun i u => central p.s (y i) * u)

variable (small : ∀ ℓ, |(y (some ℓ) : ℝ)| ≤ exp (p.X ^ 6))
    (cong : ∀ ℓ : p.primes, (ℓ.val : ℤ) ^ p.s ∣ y none - y (some ℓ))
include small cong

set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
lemma fits_central {x : G p.s ℤ} (hx : Tiny p.X x) :
    FitsLabel (fun i => central p.s (y i) * x) := by
  intro ℓ
  refine ⟨((Tiny.central (pow_nonneg p.X_pos.le _) (small ℓ)).mul hx).mono
    (by with_reducible_and_instances exact (let qv5 := @Rules.L false (p.X); let qv7 := @Rules.L false ((p.k : ℝ)); let qv9 := @Rules.L false ((p.k : ℝ) ^ 10000); let qv11 := @Rules.L false (rexp ((p.k : ℝ) ^ 10000)); let qv14 := @Rules.L false (rexp ((p.s : ℝ) ^ 300)); let qv16 := @Rules.L false (p.X ^ 10); let qv18 := @Rules.L false 2; let qv31 := qps qv5 (qps qv7 (qps ((p.k : ℝ) ^ 10000) (qps qv9 (qps qv11 (qps ((p.s : ℝ) ^ 300) (qps qv14 (qps qv16 (qps qv18 (qps 1 (qpn 21760664753063325148250229971000)))))))))); let qv32 := qpA qv31; let qv33 := qpB qv32; let qv34 := qpB qv33; let qv35 := qpB qv34; let qv36 := qpB qv35; let qv37 := qpB qv36; let qv38 := qpB qv37; let qv39 := qpB qv38; let qv41 := qpL qv32; let qv43 := qpB qv39; let qv51 := fun (_ : Unit) => (@Rules.npowLit false (p.X) 10 (by with_unfolding_all exact Eq.refl true)).2; let qv54 := @Rules.exp_false ((p.k : ℝ) ^ 10000); let qv55 := fun (_ : Unit) => qv54.1; let qv57 := fun (_ : Unit) => (Params.bounds p).2; let qv59 := fun (_ : Unit) => ((qv57 ()).2).1; let qv61 := fun (_ : Unit) => ((qv51 ()).1) (@chainSW (@RealTerm.zero) (rexp ((p.k : ℝ) ^ 10000)) (p.X) (qv55 ()) (qv59 ())); let qv64 := @Rules.L false (p.X ^ 6); let qv83 := qps qv5 (qps ((p.k : ℝ) ^ 10000) (qps qv11 (qps ((p.s : ℝ) ^ 300) (qps qv14 (qps ((p.s : ℝ) + p.X ^ 6 + p.X) (qps (p.X ^ 10) (qps qv64 (qps (p.X ^ 6) (qps qv7 (qps qv9 (qps (p.X) (qps ((p.s : ℝ) + p.X ^ 6) (qps ((p.s : ℝ)) (qps 1 (qpn 76059036013693764102172110471823472))))))))))))))); let qv84 := qpA qv83; let qv85 := qpB qv84; let qv86 := qpB qv85; let qv87 := qpB qv86; let qv88 := qpB qv87; let qv89 := qpB qv88; let qv90 := qpB qv89; let qv91 := qpL qv90; let qv93 := qpB qv90; let qv94 := qpB qv93; let qv95 := qpB qv94; let qv96 := qpB qv95; let qv97 := qpB qv96; let qv102 := qpB qv97; let qv103 := qpB qv102; let qv104 := qpB qv103; let qv105 := qpL qv104; let qv119 := @Rules.exp_false ((p.s : ℝ) ^ 300); let qv120 := fun (_ : Unit) => qv119.2; let qv128 := fun (_ : Unit) => qv54.2; let qv148 := fun (_ : Unit) => (((@Rules.npowLit false ((p.k : ℝ)) 10000 (by with_unfolding_all exact Eq.refl true)).2).2).1; let qv153 := qpL qv94; let qv170 := fun (_ : Unit) => (((@Rules.npowLit false (p.X) 6 (by with_unfolding_all exact Eq.refl true)).2).2).1; let qv177 := fun (_ : Unit) => @liftLe false (rexp ((p.s : ℝ) ^ 300)) ((p.k : ℝ)) ((qv57 ()).1) (qv119.1); let qv183 := fun (_ : Unit) => @liftLe false (rexp ((p.k : ℝ) ^ 10000)) (p.X) (qv59 ()) (qv55 ()); let qv191 := qpN 1048576 qv105; let qv200 := fun (_ : Unit) => (((@Rules.log_rules false ((p.k : ℝ) ^ 10000)).2).1) ((@Rules.powEvenRules ((p.k : ℝ)) 10000 (@Rules.powEven 5000)).1); let qv221 := @RealTerm.scale 18446744073709551616 1; let qv223 := @Rules.L false ((p.s : ℝ) ^ 300); let qv224 := @Rules.L false 1; let qv230 := fun (_ : Unit) => (@Rules.npowLit false ((p.s : ℝ)) 300 (by with_unfolding_all exact Eq.refl true)).2; let qv236 := qps (10 ^ 10) (qps 1 (qpn 40000000004)); let qv238 := qpA qv236; let qv242 := qpB qv238; let qv254 := fun (_ : Unit) => @Rules.Scale.pow 10 10 10 1 (@Rules.Scale.nat 10); let qv258 := fun (_ : Unit) => qpW (qpY qv236) (qpG qv238) 0 (qpD (qpE 9999999999 (qpR (qpX qv236) (qpL qv242) (@Rules.one_rule))) (qpT (qpI 10000000000 (qpG qv242)) (qpL qv238) (by with_unfolding_all exact @Rules.Scale.linear (10 ^ 10) 1 false 10000000000 0 (qv254 ())))) (by with_unfolding_all exact Eq.refl true); let qv259 := fun (_ : Unit) => (Params.bounds p).1; let qv268 := qps qv223 (qps qv18 (qps qv224 (qps 1 (qpn 17763960)))); let qv269 := qpA qv268; let qv270 := qpB qv269; let qv271 := qpB qv270; let qv288 := qpB qv271; let qv289 := qpL qv288; let qv295 := qpA (qps qv18 (qps 1 (qpn 680))); let qv298 := qpB qv295; let qv309 := fun (_ : Unit) => (@Rules.log_two_false).2; let qv320 := @Rules.L false ((p.s : ℝ)); let qv326 := qpA (qps qv320 (qps qv223 (qps 1 (qpn 7346224)))); let qv327 := qpB qv326; let qv328 := qpB qv327; let qv340 := @Rules.L false (10 ^ 10); let qv343 := qps 1 (qpn 25508); let qv346 := qpA (qps qv340 (qps qv320 qv343)); let qv347 := qpB qv346; let qv348 := qpB qv347; let qv357 := @Rules.Scale.K false 10000000000 1; let qv360 := qpA (qps qv340 (qps qv357 qv343)); let qv361 := qpB qv360; let qv362 := qpB qv361; let qv372 := @Rules.Scale.K false 9765625 1; let qv373 := @Rules.Scale.K false 2 1; let qv380 := qpA (qps qv372 (qps qv373 (qps qv357 (qps 1 (qpn 17874000))))); let qv381 := qpB qv380; let qv382 := qpB qv381; let qv383 := qpB qv382; let qv391 := qpG qv383; let qv400 := qpA (qps qv373 (qps qv18 (qps 1 (qpn 1076)))); let qv401 := qpB qv400; let qv402 := qpB qv401; let qv411 := fun (_ : Unit) => (@Rules.log_two_false).1; let qv429 := @Rules.Scale.K false 5 1; let qv435 := qpA (qps qv429 (qps qv372 (qps 1 (qpn 1382920)))); let qv436 := qpB qv435; let qv437 := qpB qv436; let qv452 := qpA (qps qv429 (qps qv18 (qps 1 (qpn 503944)))); let qv453 := qpB qv452; let qv454 := qpB qv453; let qv526 := fun (_ : Unit) => ((qv230 ()).2).1; let qv541 := fun (_ : Unit) => @RealTerm.notLe ((p.s : ℝ) ^ 300) qv221 (@revLe (@RealTerm.le ((p.s : ℝ) ^ 300) qv221) qv223 (@RealTerm.add qv224 (@RealTerm.scale 64 qv18)) (@cpLefalse0x64 ((p.s : ℝ) ^ 300) 1 (((qv230 ()).1) (@chainSW (@RealTerm.zero) (10 ^ 10) ((p.s : ℝ)) (qv258 ()) (qv259 ())))) (qpW (qpM (qpL qv271) (qpN 64 (qpL qv270))) (qpG qv269) 639 (qpD (qpD (qpE 639 (qpQ (qpG qv271) (qpY qv268) (@RealTerm.eqLe qv224 (@RealTerm.zero) (@Rules.log_one_rule false)))) (qpE 4095 (qpR (qpI 10 (qpG qv270)) (qpN 7 qv289) (qpW (qpN 10 (qpL qv295)) (qpI 7 (qpG qv298)) 9 (qpR (qpI 100 (qpG qv295)) (qpN 70 (qpL qv298)) (qv309 ())) (by with_unfolding_all exact Eq.refl true))))) (qpD (qpE 9 (qpR (qpI 439875 (qpG qv288)) (qpN 64 (qpL qv269)) (qpW (qpN 439875 (qpL qv328)) (qpI 64 (qpG qv327)) 3 (qpD (qpE 299 (qpR (qpI 5865 (qpG qv328)) (qpN 256 (qpL qv326)) (qpW (qpN 5865 (qpL qv348)) (qpI 256 (qpG qv347)) 0 (qpD (qpR (qpI 5865 (qpG qv348)) (qpN 256 (qpL qv346)) (qpW (qpN 5865 (qpL qv362)) (qpI 256 (qpG qv360)) 0 (qpD (qpR (qpI 5865 (qpG qv362)) (qpN 256 (qpL qv361)) (qpW (qpN 5865 (qpL qv383)) (qpI 256 (qpG qv382)) 499 (qpD (qpE 12799 (qpR (qpI 69 qv391) (qpN 100 (qpL qv381)) (qpW (qpN 69 (qpL qv402)) (qpI 100 (qpG qv400)) 0 (qpD (qpR (qpI 69 (qpG qv402)) (qpN 100 (qpL qv401)) (qv411 ())) (qpE 99 (qpT (qpG qv401) (qpL qv400) (@Rules.Scale.K2 false)))) (by with_unfolding_all exact Eq.refl true)))) (qpD (qpE 99 (qpR (qpI 20493 qv391) (qpN 1280 (qpL qv380)) (qpW (qpN 20493 (qpL qv437)) (qpI 1280 (qpG qv436)) 9 (qpD (qpE 9 (qpR (qpI 20493 (qpG qv437)) (qpN 12800 (qpL qv435)) (qpW (qpN 20493 (qpL qv454)) (qpI 12800 (qpG qv452)) 1 (qpD (qpE 593 (qpR (qpI 69 (qpG qv454)) (qpN 100 (qpL qv453)) (qv411 ()))) (qpE 99 (qpQ (qpI 594 (qpG qv453)) (qpN 256 (qpL qv452)) ((@Rules.Scale.enclose false 5 256 594 595 (by with_unfolding_all exact Eq.refl true) (by with_unfolding_all exact Eq.refl true)).1)))) (by with_unfolding_all exact Eq.refl true)))) (qpE 12799 (qpT (qpI 10 (qpG qv435)) (qpL qv436) (@Rules.Scale.Kpower false 9765625 10 5 (by with_unfolding_all exact Eq.refl true))))) (by with_unfolding_all exact Eq.refl true)))) (qpE 127999 (qpT (qpH (qpI 10 (qpG qv381)) (qpG qv380)) (qpL qv382) (@Rules.Scale.Kproduct false 10000000000 10 2 9765625 (by with_unfolding_all exact Eq.refl true) (by with_unfolding_all exact Eq.refl true)))))) (by with_unfolding_all exact Eq.refl true))) (qpE 255 (qpT (qpG qv361) (qpL qv360) (@Rules.Scale.liftUnit false (10 ^ 10) false 10000000000 1 (qv254 ()))))) (by with_unfolding_all exact Eq.refl true))) (qpE 255 (qpQ (qpG qv346) (qpL qv347) (@liftLe false (10 ^ 10) ((p.s : ℝ)) (qv259 ()) (qv258 ()))))) (by with_unfolding_all exact Eq.refl true)))) (qpE 255 (qpT (qpI 300 (qpG qv326)) (qpL qv327) (qv526 ())))) (by with_unfolding_all exact Eq.refl true)))) (qpE 4370077 (qpR (qpX qv268) qv289 (@Rules.one_rule))))) (by with_unfolding_all exact Eq.refl true))); let qv547 := @RealTerm.scale 4 (p.X ^ 6); let qv549 := @RealTerm.scale 2 qv18; let qv564 := qps qv5 (qps qv7 (qps ((p.k : ℝ) ^ 10000) (qps qv9 (qps qv11 (qps ((p.s : ℝ) ^ 300) (qps qv14 (qps qv16 (qps qv64 (qps qv18 (qps 1 (qpn 9671406556917033399222324433200))))))))))); let qv565 := qpA qv564; let qv566 := qpB qv565; let qv567 := qpB qv566; let qv568 := qpB qv567; let qv569 := qpB qv568; let qv570 := qpB qv569; let qv571 := qpB qv570; let qv572 := qpB qv571; let qv573 := qpB qv572; let qv575 := qpB qv573; let qv582 := qpB qv575; let qv583 := qpL qv582; let qv605 := fun (_ : Unit) => ((qv51 ()).2).1; let qv618 := qpL qv565; let qv654 := @RealTerm.scale 4 ((p.s : ℝ)); let qv671 := qps qv5 (qps qv7 (qps ((p.k : ℝ) ^ 10000) (qps qv9 (qps qv11 (qps qv320 (qps ((p.s : ℝ) ^ 300) (qps qv223 (qps qv14 (qps qv16 (qps qv18 (qps 1 (qpn 9507379501711720438984537514323476480)))))))))))); let qv672 := qpA qv671; let qv673 := qpB qv672; let qv674 := qpB qv673; let qv675 := qpB qv674; let qv676 := qpB qv675; let qv677 := qpB qv676; let qv679 := qpB qv677; let qv680 := qpB qv679; let qv681 := qpB qv680; let qv682 := qpB qv681; let qv683 := qpB qv682; let qv691 := qpB qv683; let qv692 := qpL qv691; let qv745 := qpL qv679; let qv746 := qpN 1048576 qv692; let qv786 := qpB qv43; let qv787 := qpL qv786; (@Classical.byContradiction ((p.s : ℝ) + p.X ^ 6 + p.X ≤ p.X ^ 10) (fun qh0 : (¬(p.s : ℝ) + p.X ^ 6 + p.X ≤ p.X ^ 10) => (qpC (qpD (qpD (qpD (qpE 49 (qpQ (qpG qv39) (qpM qv41 (qpN 2 (qpL qv43))) (@cpLefalse0x2 (p.X ^ 10) (p.X) (qv61 ()) (qpV qv91 (qpI 4 (qpG qv97)) 0 (qpD (qpD (qpD (qpE 19014759003423441022448898809004031 (qpR (qpX qv83) qv105 (@Rules.one_rule))) (qpD (qpE 3 (qpR (qpG qv90) (qpL qv89) (@Asym.realNLe ((p.s : ℝ) + p.X ^ 6 + p.X) (p.X ^ 10) qh0))) (qpE 1030792151039999 (qpT (qpG qv87) (qpL qv88) (qv120 ()))))) (qpD (qpD (qpE 1572863 (qpT (qpG qv85) (qpL qv86) (qv128 ()))) (qpE 3 (qpS (qpG qv89) (qpM (qpL qv102) (qpL qv97)) (@Rules.add_rule ((p.s : ℝ) + p.X ^ 6) (p.X))))) (qpD (qpE 103079215103 (qpT (qpI 10000 (qpG qv95)) (qpL qv96) (qv148 ()))) (qpE 3 (qpS (qpG qv102) (qpM (qpL qv103) qv153) (@Rules.add_rule ((p.s : ℝ)) (p.X ^ 6))))))) (qpD (qpD (qpD (qpE 262143 (qpT (qpI 6 (qpG qv84)) (qpL qv93) (qv170 ()))) (qpE 1030792151039999 (qpQ (qpG qv88) (qpL qv95) (qv177 ())))) (qpD (qpE 1572863 (qpQ (qpG qv86) (qpL qv84) (qv183 ()))) (qpE 1572863 (qpR (qpI 65536 (qpG qv96)) (qpM (qpL qv85) qv191) (qv200 ()))))) (qpD (qpD (qpE 3 (qpR (qpI 65536 (qpG qv93)) (qpM qv153 qv191) ((((@Rules.log_rules false (p.X ^ 6)).2).1) ((@Rules.powEvenRules (p.X) 6 (@Rules.powEven 3)).1)))) (qpE 1030792151039999 (qpR (qpI 18446744073709551616 (qpG qv104)) (qpL qv87) (qv541 ())))) (qpD (qpE 1 (qpR (qpI 4 (qpG qv94)) qv91 (@RealTerm.notLe (p.X ^ 10) qv547 (@revLe (@RealTerm.le (p.X ^ 10) qv547) qv16 (@RealTerm.add qv64 qv549) (@cpLefalse0x2 (p.X ^ 10) (p.X ^ 6) (qv61 ())) (qpW (qpM (qpL qv573) (qpN 2 (qpL qv575))) (qpG qv572) 49 (qpD (qpD (qpD (qpE 2417851639229258349412142284729 (qpR (qpX qv564) qv583 (@Rules.one_rule))) (qpR (qpI 100 (qpG qv575)) (qpN 70 qv583) (qv309 ()))) (qpD (qpE 131071999999 (qpT (qpG qv570) (qpL qv571) (qv120 ()))) (qpD (qpE 199 (qpT (qpG qv567) (qpL qv569) (qv128 ()))) (qpE 49 (qpT (qpI 10 (qpG qv565)) (qpL qv572) (qv605 ())))))) (qpD (qpD (qpE 13107199 (qpT (qpI 10000 (qpG qv566)) (qpL qv568) (qv148 ()))) (qpD (qpE 49 (qpS (qpG qv573) (qpN 6 qv618) (qv170 ()))) (qpE 131071999999 (qpQ (qpG qv571) (qpL qv566) (qv177 ()))))) (qpD (qpE 199 (qpQ (qpG qv569) qv618 (qv183 ()))) (qpD (qpE 199 (qpR (qpI 65536 (qpG qv568)) (qpM (qpL qv567) (qpN 1048576 qv583)) (qv200 ()))) (qpE 131071999999 (qpR (qpI 18446744073709551616 (qpG qv582)) (qpL qv570) (qv541 ()))))))) (by with_unfolding_all exact Eq.refl true)))))) (qpR (qpI 4 (qpG qv103)) qv91 (@RealTerm.notLe (p.X ^ 10) qv654 (@revLe (@RealTerm.le (p.X ^ 10) qv654) qv16 (@RealTerm.add qv320 qv549) (@cpLefalse0x2 (p.X ^ 10) ((p.s : ℝ)) (qv61 ())) (qpW (qpM (qpL qv677) (qpN 2 (qpL qv683))) (qpG qv682) 19660799 (qpD (qpD (qpD (qpE 2376844875427930109359368277911666687 (qpR (qpX qv671) qv692 (@Rules.one_rule))) (qpD (qpE 393215 (qpR (qpI 100 (qpG qv683)) (qpN 70 qv692) (qv309 ()))) (qpE 128849018879999999 (qpT (qpG qv679) (qpL qv681) (qv120 ()))))) (qpD (qpE 196607999 (qpT (qpG qv674) (qpL qv676) (qv128 ()))) (qpD (qpE 19660799 (qpT (qpI 10 (qpG qv672)) (qpL qv682) (qv605 ()))) (qpE 65535 (qpT (qpI 300 (qpG qv677)) (qpL qv680) (qv526 ())))))) (qpD (qpD (qpE 12884901887999 (qpT (qpI 10000 (qpG qv673)) (qpL qv675) (qv148 ()))) (qpD (qpE 128849018879999999 (qpQ (qpG qv681) (qpL qv673) (qv177 ()))) (qpE 196607999 (qpQ (qpG qv676) (qpL qv672) (qv183 ()))))) (qpD (qpR (qpI 65536 (qpG qv680)) (qpM qv745 qv746) ((((@Rules.log_rules false ((p.s : ℝ) ^ 300)).2).1) ((@Rules.powEvenRules ((p.s : ℝ)) 300 (@Rules.powEven 150)).1))) (qpD (qpE 196607999 (qpR (qpI 65536 (qpG qv675)) (qpM (qpL qv674) qv746) (qv200 ()))) (qpE 128849018879999998 (qpR (qpI 18446744073709551616 (qpG qv691)) qv745 (qv541 ()))))))) (by with_unfolding_all exact Eq.refl true))))))))) (by with_unfolding_all exact Eq.refl true))))) (qpE 5440166188265831286177320140729 (qpR (qpX qv31) qv787 (@Rules.one_rule)))) (qpD (qpR (qpI 100 (qpG qv43)) (qpN 70 qv787) (qv309 ())) (qpD (qpE 294911999999 (qpT (qpG qv37) (qpL qv38) (qv120 ()))) (qpE 449 (qpT (qpG qv34) (qpL qv36) (qv128 ())))))) (qpD (qpD (qpE 49 (qpT (qpI 10 (qpG qv32)) (qpL qv39) (qv605 ()))) (qpD (qpE 29491199 (qpT (qpI 10000 (qpG qv33)) (qpL qv35) (qv148 ()))) (qpE 294911999999 (qpQ (qpG qv38) (qpL qv33) (qv177 ()))))) (qpD (qpE 449 (qpQ (qpG qv36) qv41 (qv183 ()))) (qpD (qpE 449 (qpR (qpI 65536 (qpG qv35)) (qpM (qpL qv34) (qpN 1048576 qv787)) (qv200 ()))) (qpE 294911999999 (qpR (qpI 18446744073709551616 (qpG qv786)) (qpL qv37) (qv541 ()))))))) (by with_unfolding_all exact Eq.refl true)))))), ?_⟩
  have he : (y none : ZMod (ℓ.val ^ p.s)) = y (some ℓ) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact cong ℓ
  simp [he]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
theorem Pad.wrap {J : Type} [Fintype J] {x : J → G p.s ℤ} (hx : ∀ j, Tiny p.X (x j))
    {h : p.Label → ℝ} {l : ℝ}
    (t : b.routing.ride x (fun j => central p.s (y none) * x j) h l) :
    FamilyTrip P Subtype.val (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central p.s (y i) * b.mask j.2)
      (connectorCost p + h + connectorCost p) (connectorLeak p + l + connectorLeak p) := by
  have hx' j : Tiny (p.X ^ 10) (x j) := (hx j).mono (le_self_pow₀ p.one_le_X (by decide))
  have path := FoldRide.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (FamilyTrip.trans ?_ path).trans ?_
  · exact FamilyTrip.batch fun j => b.start (x := x j) (hx' j)
  · exact FamilyTrip.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y small cong (x := x j) (hx j))

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

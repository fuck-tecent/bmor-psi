import Conjectures.Erdos.Ms19VojtaProductCount.CertifiedProbes
import Conjectures.Erdos.Ms19VojtaProductCount.ProbeScales
import Conjectures.Erdos.Ms19VojtaProductCount.SimulationPrimes
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities5

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Congruent Labels

open OAI.Linear.CongruentLabels

open OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

section

set_option maxHeartbeats 2000000 in

set_option maxRecDepth 5000 in
structure LabelsOfSize (n : ℕ) where
  star : Fin n
  prime : Fin n → ℕ
  prime_prime : ∀ i, (prime i).Prime
  prime_inj : Function.Injective prime
  prime_lo : ∀ i, exp (-400 * g.size) * g.height ≤ log (prime i)
  prime_hi : ∀ i, log (prime i) ≤ exp (-399 * g.size) * g.height
  z : Fin n → g.σ → ℤ
  label : ∀ i, g.label (z i)
  at_star : z star = g.z₀
  sim : ∀ i t, (prime i : ℤ) ^ g.s ∣ z i t - g.z₀ t
  tiny : ∀ i, i ≠ star → ∀ t, |(z i t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
abbrev Labels := LabelsOfSize g g.scale.N

end

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma helper {ℓ : ℕ} (pr : ℓ.Prime) (good : ¬ (ℓ : ℤ) ∣ g.e)
    (hi : log ℓ ≤ exp (-399 * g.size) * g.height) :
    ∃ z, g.label z ∧
      (∀ t, (ℓ : ℤ) ^ g.s ∣ z t - g.z₀ t) ∧
      (∀ t, |(z t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)) := by
  obtain ⟨z, hz, dvd, le⟩ := g.lift ℓ pr good
  refine ⟨z, hz, dvd, fun t ↦ (le t).trans (Real.exp_le_exp.mpr ?_)⟩
  change g.R * _ ≤ _
  exact (let wLP0 : ℝ := g.R; let wLP1 : ℝ := ℓ.cast; let wLP2 : ℝ := (log wLP1); let wLP3 : ℝ := g.H; let wLP4 : ℝ := g.K; let wLP5 : ℝ := (exp^[30] wLP4); let wLP6 : ℝ := (wLP3 / wLP5); let wLP7 : ℝ := (wLP2 + wLP6); let wLP8 : ℝ := (wLP0 * wLP7); let wLP9 : ℝ := (-390); let wLP10 : ℝ := g.size; let wLP11 : ℝ := (wLP9 * wLP10); let wLP12 : ℝ := (exp wLP11); let wLP13 : ℝ := g.height; let wLP14 : ℝ := (wLP12 * wLP13); (@Classical.byContradiction (wLP8 ≤ wLP14) (fun (hLP15 : (¬wLP8 ≤ wLP14)) => let vLP16 := @Rules.L false wLP0; let vLP17 := @Rules.L false (2); let wLP18 : ℝ := (10 ^ 10); let wLP19 : ℝ := (-399); let wLP20 : ℝ := (wLP19 * wLP10); let wLP21 : ℝ := (exp wLP20); let vLP22 := @Rules.L false wLP21; let vLP23 := @Rules.L false wLP12; let wLP24 : ℝ := (wLP21 * wLP13); let vLP25 := @Rules.L false wLP24; let vLP26 := @Rules.L false wLP13; let vLP27 := @Rules.L false wLP14; let vLP28 := @Rules.L false wLP1; let vLP29 := @HMul.hMul ℝ ℝ ℝ instHMul wLP0 vLP28; let vLP30 := @Rules.L false vLP29; let vLP31 := @Rules.L false vLP28; let vLP32 := @Rules.Scale.nat 10; let vLP33 := @Rules.Scale.linear wLP18 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP32); have lLP34 := linearBound65085994082540919 wLP18 Rules.one_rule vLP33; let vLP35 := @chainSW (0 : ℝ) wLP18 wLP0 lLP34 (R_large g); let vLP36 := @RealTerm.weaken (0 : ℝ) wLP0 vLP35; let vLP37 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP0).2.1) vLP36; let vLP38 := @Rules.Scale.linear wLP11 wLP10 true 390 0 (@Rules.Scale.left wLP9 wLP10 true 390 1 (@Rules.Scale.negate (390) false 390 1 (@Rules.Scale.nat 390))); let vLP39 := @chainSW (0 : ℝ) wLP3 wLP13 (H_pos g) (H_le g); let vLP40 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP12 wLP13).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP11).1) vLP39; let vLP41 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP12 wLP13).2.2.2.2.2.2.2.2.2.2.1) vLP40; have lLP42 := linearBound6205510955102708597 wLP0 (@chainWW (10000000000 * (1)) wLP18 wLP0 (@RealTerm.eqGe wLP18 (10000000000 * (1)) vLP33) (R_large g)) Rules.one_rule; let wLP43 : ℝ := (Transcendence.Arith.Scl.Rules.L false wLP1); let wLP44 : ℝ := wLP5⁻¹; let wLP45 : ℝ := (wLP3 * wLP44); let vLP46 := @Rules.add_rule wLP2 wLP6; let wLP47 : ℝ := (10 ^ 5); let wLP48 : ℝ := (wLP47 * wLP10); let wLP49 : ℝ := (exp wLP48); let wLP50 : ℝ := (exp wLP49); let vLP51 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP44).1) (H_pos g) (((Transcendence.Arith.Scl.Rules.inv_rules false wLP5).2.1) (@chainSW (0 : ℝ) wLP50 wLP5 ((Transcendence.Arith.Scl.Rules.exp_false wLP49).1) (tower_big g))); let vLP52 := @Rules.L false wLP7; let vLP53 := @Rules.L false wLP45; let vLP54 := @Asym.realNLe wLP8 wLP14 hLP15; let vLP55 := @chainWS (0 : ℝ) wLP14 wLP8 (@RealTerm.weaken (0 : ℝ) wLP14 vLP40) vLP54; let vLP56 := @Rules.L false wLP50; let vLP57 := @Rules.L false wLP49; let vLP58 := @Rules.L false wLP44; let vLP59 := @Rules.L false wLP5; let vLP60 := @Rules.L false wLP3; let vLP61 := @Rules.L false wLP8; let vLP62 := @Rules.Scale.linear wLP48 wLP10 false 100000 0 (@Rules.Scale.left wLP47 wLP10 false 100000 1 (@Rules.Scale.pow (10) (5) 10 1 vLP32)); let vLP63 := @liftLe false wLP50 wLP5 (tower_big g) ((Transcendence.Arith.Scl.Rules.exp_false wLP49).1); let vLP64 := @liftLe false wLP3 wLP13 (H_le g) (H_pos g); let vLP65 := ((Transcendence.Arith.Scl.Rules.log_rules false wLP49).2.1) (@RealTerm.weaken (0 : ℝ) wLP49 ((Transcendence.Arith.Scl.Rules.exp_false wLP48).1)); let vLP66 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP44).2.2.2.2.2.2.2.2.2.2.1) vLP51; have lLP67 := linearBound11137277642698725017 vLP53 vLP17 vLP52 vLP16 wLP0 wLP18 wLP10 vLP56 wLP49 vLP57 wLP48 vLP23 wLP11 vLP58 vLP59 vLP60 vLP26 vLP27 vLP61 vLP37 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (R_large g) (R_size g) vLP33 ((Transcendence.Arith.Scl.Rules.exp_false wLP49).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP48).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP11).2) vLP62 vLP38 ((Transcendence.Arith.Scl.Rules.inv_rules false wLP5).1) vLP63 vLP64 vLP65 (@liftLt false wLP14 wLP8 vLP54 vLP40) vLP41 vLP66 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP0 wLP7).2.2.2.2.2.2.2.2.2.2.1) vLP55); have lLP68 := linearBound3276079736333531498 vLP28 wLP7 wLP45 vLP46 vLP51 (@RealTerm.notLe wLP7 (2 * wLP45) (@revLe (@RealTerm.le wLP7 (2 * wLP45)) vLP52 (vLP53 + (1 * vLP17)) (@Rules.compareLe false false false 0 1 wLP7 wLP45 (@RealTerm.notLe wLP7 (0 : ℝ) (@revLe (@RealTerm.le wLP7 (0 : ℝ)) wLP8 (0 : ℝ) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP0 wLP7).2.2.2.2.2.1) vLP36) vLP55))) lLP67)); let wLP69 : ℝ := (wLP0 * wLP45); let vLP70 := @Rules.L false wLP69; have lLP71 := linearBound9531739079042901231 vLP70 vLP17 vLP27 vLP16 wLP0 wLP18 wLP10 vLP56 wLP49 vLP57 wLP48 vLP23 wLP11 vLP58 vLP59 vLP60 vLP26 vLP53 vLP37 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (R_large g) (R_size g) vLP33 ((Transcendence.Arith.Scl.Rules.exp_false wLP49).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP48).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP11).2) vLP62 vLP38 ((Transcendence.Arith.Scl.Rules.inv_rules false wLP5).1) vLP63 vLP64 vLP65 vLP41 vLP66 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP0 wLP45).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP0 wLP45).1) vLP35 vLP51)); have lLP72 := linearBound7605805103380283228 wLP14 vLP29 wLP8 wLP69 vLP54 (@Monomial.Proof.dist wLP0 wLP7 (vLP28 + wLP45) wLP8 (vLP29 + wLP69) (@Monomial.Proof.rfl' wLP8) (@Monomial.Proof.add wLP0 vLP28 wLP45 vLP29 wLP69 (@Monomial.Proof.rfl' vLP29) (@Monomial.Proof.rfl' wLP69)) vLP46) (@RealTerm.notLe wLP14 (2 * wLP69) (@revLe (@RealTerm.le wLP14 (2 * wLP69)) vLP27 (vLP70 + (1 * vLP17)) (@Rules.compareLe false false false 0 1 wLP14 wLP69 vLP40) lLP71)); have lLP73 := linearBound8632035504682433242 vLP16 wLP0 vLP17 wLP18 wLP10 vLP22 wLP20 vLP23 wLP11 vLP25 vLP26 vLP27 vLP30 vLP31 vLP37 Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (R_large g) (R_size g) vLP33 ((Transcendence.Arith.Scl.Rules.exp_false wLP20).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP11).2) (@Rules.Scale.linear wLP20 wLP10 true 399 0 (@Rules.Scale.left wLP19 wLP10 true 399 1 (@Rules.Scale.negate (399) false 399 1 (@Rules.Scale.nat 399)))) vLP38 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP21 wLP13).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP21 wLP13).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP20).1) vLP39)) vLP41 (((Transcendence.Arith.Scl.Rules.weak_mul_rules false wLP0 wLP43).2) lLP42) (@Rules.compareLe false false false 0 0 vLP28 wLP24 lLP68 hi) (@Rules.compareLe false false false 0 1 wLP14 vLP29 vLP40 lLP72); lLP73)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma count_le :
    (g.scale.N : ℝ) + 2 * (g.C * g.H) ≤ exp (exp (-400 * g.size) * g.height) := by
  have hN : g.scale.N = ⌈exp (1000 * g.size)⌉₊ := by
    unfold OAI.NumberTheory.ABC.Scale.N size
    rw [← mul_assoc]
  have hCH : g.C * g.H = g.height / 4 := by unfold height; ring
  rw [hN, hCH]
  exact (let wLP0 : ℝ := g.size; let wLP1 : ℝ := (1000 * wLP0); let wLP2 : ℝ := (exp wLP1); let wLP3 : ℕ := ⌈wLP2⌉₊; let wLP4 : ℝ := wLP3.cast; let wLP5 : ℝ := g.height; let wLP6 : ℝ := (wLP5 / 4); let wLP7 : ℝ := (2 * wLP6); let wLP8 : ℝ := (wLP4 + wLP7); let wLP9 : ℝ := (-400); let wLP10 : ℝ := (wLP9 * wLP0); let wLP11 : ℝ := (exp wLP10); let wLP12 : ℝ := (wLP11 * wLP5); let wLP13 : ℝ := (exp wLP12); (@Classical.byContradiction (wLP8 ≤ wLP13) (fun (hLP14 : (¬wLP8 ≤ wLP13)) => let wLP15 : ℝ := (max wLP2 (0)); let vLP16 := @Rules.L false wLP15; let vLP17 := @Rules.L false wLP2; let vLP18 := @Rules.L false (2); let wLP19 : ℝ := (10 ^ 10); let wLP20 : ℝ := (10 ^ 5); let wLP21 : ℝ := (wLP20 * wLP0); let wLP22 : ℝ := (exp wLP21); let vLP23 := @Rules.L false wLP22; let vLP24 := @Rules.L false wLP5; let vLP25 := @Rules.L false wLP4; let vLP26 := @RealTerm.weaken (0 : ℝ) wLP2 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1); let vLP27 := @Rules.Scale.nat 10; let vLP28 := @Rules.Scale.linear wLP19 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP27); let vLP29 := @Rules.Scale.linear wLP21 wLP0 false 100000 0 (@Rules.Scale.left wLP20 wLP0 false 100000 1 (@Rules.Scale.pow (10) (5) 10 1 vLP27)); let vLP30 := @Rules.Scale.linear wLP1 wLP0 false 1000 0 (@Rules.Scale.left (1000) wLP0 false 1000 1 (@Rules.Scale.nat 1000)); let vLP31 := @liftLe false wLP22 wLP5 (height_big g) ((Transcendence.Arith.Scl.Rules.exp_false wLP21).1); have lLP32 := linearBound6203698957379922138 wLP1 wLP0 (@chainWW (10000000000 * (1)) wLP19 wLP0 (@RealTerm.eqGe wLP19 (10000000000 * (1)) vLP28) (size_large g)) vLP30; have lLP33 := linearBound17547235169868695498 wLP2 vLP17 (@chainWW (10000000000000 * (1)) wLP1 vLP17 lLP32 (@RealTerm.eqGe vLP17 wLP1 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2))) (((Transcendence.Arith.Scl.Rules.log_rules false wLP2).2.1) vLP26); have lLP34 := linearBound10470671246197002408 wLP15 (@chainSW (655359999998951424 * (1)) wLP2 wLP15 lLP33 ((Transcendence.Arith.Scl.Rules.max_rules wLP2 (0)).1)) Rules.one_rule; have lLP35 := linearBound5152687867275987453 wLP4 wLP15 ((Transcendence.Arith.Scl.Rules.nat_ceil wLP2).2.1) lLP34; let vLP36 := @chainSW (0 : ℝ) wLP22 wLP5 ((Transcendence.Arith.Scl.Rules.exp_false wLP21).1) (height_big g); let wLP37 : ℝ := ((4)⁻¹); let wLP38 : ℝ := (wLP5 * wLP37); let vLP39 := @Rules.L false wLP13; let vLP40 := @Rules.L false wLP11; let vLP41 := @Rules.L false wLP12; let vLP42 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP11 wLP5).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP10).1) vLP36; have lLP43 := linearBound12716207127454878639 vLP24 vLP39 wLP19 wLP0 vLP23 wLP21 wLP12 vLP40 wLP10 vLP41 (size_large g) Rules.one_rule vLP28 ((Transcendence.Arith.Scl.Rules.exp_false wLP21).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP12).2) vLP29 ((Transcendence.Arith.Scl.Rules.exp_false wLP10).2) (@Rules.Scale.linear wLP10 wLP0 true 400 0 (@Rules.Scale.left wLP9 wLP0 true 400 1 (@Rules.Scale.negate (400) false 400 1 (@Rules.Scale.nat 400)))) vLP31 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP11 wLP5).2.2.2.2.2.2.2.2.2.2.1) vLP42) (((Transcendence.Arith.Scl.Rules.log_rules false wLP12).2.1) (@RealTerm.weaken (0 : ℝ) wLP12 vLP42)); have lLP44 := linearBound3199652458470169954 wLP5 wLP4 wLP13 wLP8 wLP7 wLP38 (@Asym.realNLe wLP8 wLP13 hLP14) (@Rules.add_rule wLP4 wLP7) (@Rules.Scale.linear wLP7 wLP6 false 2 0 (@Rules.Scale.left (2) wLP6 false 2 1 (@Rules.Scale.nat 2))) (@Rules.Scale.linear wLP38 wLP5 false 1 3 (@Rules.Scale.right wLP5 wLP37 false 1 4 (@Rules.Scale.inv (4) false 4 1 (@Rules.Scale.nat 4)))) (@RealTerm.notLe wLP13 wLP5 (@revLe (@RealTerm.le wLP13 wLP5) vLP39 vLP24 (@Rules.compareLe false false false 0 0 wLP13 wLP5 ((Transcendence.Arith.Scl.Rules.exp_false wLP12).1)) lLP43)); have lLP45 := linearBound7126000071718648335 vLP16 vLP17 vLP18 wLP19 wLP0 vLP23 wLP21 wLP1 vLP24 vLP25 (@Rules.compareEq false wLP15 wLP2 (((Transcendence.Arith.Scl.Rules.max_rules wLP2 (0)).2.2.2) vLP26)) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (size_large g) vLP28 ((Transcendence.Arith.Scl.Rules.exp_false wLP21).2) vLP29 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).2) vLP30 vLP31 (@Rules.compareLt false false false 0 1 wLP4 wLP15 (@chainSW (0 : ℝ) wLP2 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP1).1) ((Transcendence.Arith.Scl.Rules.nat_ceil wLP2).1)) lLP35) (@Rules.compareLe false false false 0 1 wLP5 wLP4 vLP36 lLP44); lLP45)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem labels : Nonempty g.Labels := by
  let star : Fin g.scale.N := ⟨0, by unfold OAI.NumberTheory.ABC.Scale.N; positivity⟩
  have hL : 10 ≤ exp (-400 * g.size) * g.height := by exact (let wLP0 : ℝ := (-400); let wLP1 : ℝ := g.size; let wLP2 : ℝ := (wLP0 * wLP1); let wLP3 : ℝ := (exp wLP2); let wLP4 : ℝ := g.height; let wLP5 : ℝ := (wLP3 * wLP4); (@Classical.byContradiction (10 ≤ wLP5) (fun (hLP6 : (¬10 ≤ wLP5)) => let vLP7 := @Rules.Scale.K false 5 1; let vLP8 := @Rules.L false (2); let wLP9 : ℝ := (10 ^ 10); let wLP10 : ℝ := (10 ^ 5); let wLP11 : ℝ := (wLP10 * wLP1); let wLP12 : ℝ := (exp wLP11); let vLP13 := @Rules.L false wLP12; let vLP14 := @Rules.L false wLP3; let vLP15 := @Rules.L false (10); let vLP16 := @Rules.Scale.K false 10 1; let vLP17 := @Rules.Scale.K false 2 1; let vLP18 := @Rules.L false wLP4; let vLP19 := @Rules.L false wLP5; let vLP20 := @Rules.Scale.nat 10; let vLP21 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).1) (@chainSW (0 : ℝ) wLP12 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP11).1) (height_big g)); have lLP22 := linearBound16326833834436816524 vLP7 vLP8 wLP9 wLP1 vLP13 wLP11 vLP14 wLP2 vLP15 vLP16 vLP17 vLP18 vLP19 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).2) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (size_large g) (@Rules.Scale.linear wLP9 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP20)) ((Transcendence.Arith.Scl.Rules.exp_false wLP11).2) (@Rules.Scale.linear wLP11 wLP1 false 100000 0 (@Rules.Scale.left wLP10 wLP1 false 100000 1 (@Rules.Scale.pow (10) (5) 10 1 vLP20))) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) (@Rules.Scale.linear wLP2 wLP1 true 400 0 (@Rules.Scale.left wLP0 wLP1 true 400 1 (@Rules.Scale.negate (400) false 400 1 (@Rules.Scale.nat 400)))) (@Rules.Scale.liftUnit false (10) false 10 1 vLP20) (@Rules.Scale.Kproduct false 10 1 2 5 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 false) (@liftLe false wLP12 wLP4 (height_big g) ((Transcendence.Arith.Scl.Rules.exp_false wLP11).1)) (@liftLt false wLP5 (10) (@Asym.realNLe (10) wLP5 hLP6) vLP21) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).2.2.2.2.2.2.2.2.2.2.1) vLP21); lLP22)))
  obtain ⟨f, inj, hf⟩ := Probe.helper_primes hL g.e_ne g.e_le g.count_le
  have hi (i) : log (f i) ≤ exp (-399 * g.size) * g.height := by
    refine (hf i).2.2.2.trans ?_
    exact (let wLP0 : ℝ := (-400); let wLP1 : ℝ := g.size; let wLP2 : ℝ := (wLP0 * wLP1); let wLP3 : ℝ := (exp wLP2); let wLP4 : ℝ := g.height; let wLP5 : ℝ := (wLP3 * wLP4); let wLP6 : ℝ := (6 * wLP5); let wLP7 : ℝ := (-399); let wLP8 : ℝ := (wLP7 * wLP1); let wLP9 : ℝ := (exp wLP8); let wLP10 : ℝ := (wLP9 * wLP4); (@Classical.byContradiction (wLP6 ≤ wLP10) (fun (hLP11 : (¬wLP6 ≤ wLP10)) => let vLP12 := @Rules.Scale.K false 3 1; let vLP13 := @Rules.L false (2); let wLP14 : ℝ := (10 ^ 10); let vLP15 := @Rules.L false wLP9; let vLP16 := @Rules.L false wLP3; let vLP17 := @Rules.Scale.K false 6 1; let vLP18 := @Rules.Scale.K false 2 1; let vLP19 := @Rules.L false wLP10; let vLP20 := @Rules.L false wLP6; let vLP21 := @Rules.L false wLP4; let vLP22 := @Rules.L false wLP5; have lLP23 := linearBound3716096069343606290 vLP12 vLP13 wLP14 wLP1 vLP15 wLP8 vLP16 wLP2 vLP17 vLP18 vLP19 vLP20 vLP21 vLP22 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 3 256 405 406 (Eq.refl true) (Eq.refl true)).2) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 (size_large g) (@Rules.Scale.linear wLP14 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10))) ((Transcendence.Arith.Scl.Rules.exp_false wLP8).2) (@Rules.Scale.linear wLP8 wLP1 true 399 0 (@Rules.Scale.left wLP7 wLP1 true 399 1 (@Rules.Scale.negate (399) false 399 1 (@Rules.Scale.nat 399)))) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) (@Rules.Scale.linear wLP2 wLP1 true 400 0 (@Rules.Scale.left wLP0 wLP1 true 400 1 (@Rules.Scale.negate (400) false 400 1 (@Rules.Scale.nat 400)))) (@Rules.Scale.Kproduct false 6 1 2 3 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 false) (@liftLt false wLP10 wLP6 (@Asym.realNLe wLP6 wLP10 hLP11) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP9 wLP4).1 (Transcendence.Arith.Scl.Rules.exp_false wLP8).1 (height_pos g))) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP9 wLP4).2.2.2.2.2.2.2.2.2.2.1 ((Transcendence.Arith.Scl.Rules.mul_rules false wLP9 wLP4).1 (Transcendence.Arith.Scl.Rules.exp_false wLP8).1 (height_pos g))) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).2.2.2.2.2.2.2.2.2.2.1 ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).1 (Transcendence.Arith.Scl.Rules.exp_false wLP2).1 (height_pos g))) ((Transcendence.Arith.Scl.Rules.Scale.lift false wLP6 wLP5 false 6 1 (Transcendence.Arith.Scl.Rules.Scale.left (6) wLP5 false 6 1 (Transcendence.Arith.Scl.Rules.Scale.nat 6)) (Eq.refl true)).1 ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).1 (Transcendence.Arith.Scl.Rules.exp_false wLP2).1 (height_pos g))); lLP23)))
  choose z hz dvd tiny using fun i ↦ g.helper (hf i).1 (hf i).2.1 (hi i)
  refine ⟨{
    star := star
    prime := f
    prime_prime := fun i ↦ (hf i).1
    prime_inj := inj
    prime_lo := fun i ↦ (hf i).2.2.1
    prime_hi := hi
    z := fun i ↦ if i = star then g.z₀ else z i
    label := ?_
    at_star := ite_eq_left rfl
    sim := ?_
    tiny := ?_
  }⟩
  · intro i
    split
    · exact g.good
    · exact hz i
  · intro i t
    split
    · rw [sub_self]; exact dvd_zero _
    · exact dvd i t
  · intro i hne
    rw [ite_eq_right hne]
    exact tiny i

namespace Labels

variable {g} (v : g.Labels)

section

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def params : ProbeParameters where
  σ := g.scale
  s := g.s
  s_lo := g.hs
  s_hi := g.hs'.trans (by rw [g.scale_S]; exact (let wLP0 : ℝ := g.C; let wLP1 : ℝ := (wLP0 ^ 4); (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let vLP3 := @Rules.L true wLP1; let vLP4 := @Rules.L true wLP0; let vLP5 := @Rules.L true (2); let wLP6 : ℝ := (10 ^ 10); let vLP7 := @Rules.L true wLP6; let vLP8 := @Rules.Scale.K true 10000000000 1; let vLP9 := @Rules.Scale.K true 2 1; let vLP10 := @Rules.Scale.K true 9765625 1; let vLP11 := @Rules.Scale.K true 5 1; let vLP12 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP13 := linearBound65085994082540919 wLP6 Rules.one_rule (@Rules.Scale.linear wLP6 (1) false 10000000000 0 vLP12); have lLP14 := linearBound15568067854514458229 vLP3 vLP4 vLP5 vLP7 vLP8 vLP9 vLP10 vLP11 (@liftLt true wLP1 wLP0 (@Asym.realNLe wLP0 wLP1 hLP2) (((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (4) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP6 wLP0 lLP13 g.hC))) Rules.one_rule (@Rules.Scale.linear vLP5 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP0 (4) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP6 false 10000000000 1 vLP12) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP6 wLP0 g.hC lLP13); lLP14))))
  K := g.K
  K_lo := g.K_lo
  n_lo := g.n_lo
  H := g.height
  H_lo := g.H_lo
  star := v.star
  prime := v.prime
  prime_prime := fun i _ ↦ v.prime_prime i
  prime_distinct := fun _ _ _ _ ↦ v.prime_inj.ne
  prime_lo := fun i _ ↦ v.prime_lo i
  prime_hi := fun i _ ↦ v.prime_hi i

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
def inputs [DecidableEq g.σ] : Inputs v.params where
  Axis := g.σ
  Q := g.Q
  two_le_Q := by exact (let wLP0 : ℕ := g.Q; (@Classical.byContradiction (2 ≤ wLP0) (fun (hLP1 : (¬2 ≤ wLP0)) => let wLP2 : ℝ := g.R; let vLP3 := @Rules.L true wLP2; let wLP4 : ℝ := (10 ^ 10); let vLP5 := @Rules.L true wLP4; let wLP6 : ℝ := (wLP2 ^ 100); let vLP7 := @Rules.L true wLP6; let wLP8 : ℝ := wLP0.cast; have lLP9 := linearBound4797072707401097371 wLP8 (@RealTerm.eqLe (2) (2 * (1)) (@Rules.Scale.linear (2) (1) false 2 0 (@Rules.Scale.nat 2))) ((Transcendence.Arith.Scl.Asym.natNLe (2) wLP0 hLP1).2); have lLP10 := linearBound10336808629477513705 vLP7 wLP6 (@chainWW wLP6 wLP8 (1) (Q_big g) lLP9) ((Transcendence.Arith.Scl.Rules.log_rules true wLP6).2.1 (Transcendence.Arith.Scl.Rules.powEvenRules wLP2 (100) (Transcendence.Arith.Scl.Rules.powEven 50)).1); have lLP11 := linearBound8505627793830577321 vLP3 vLP7 lLP10 ((Transcendence.Arith.Scl.Rules.npowLit true wLP2 (100) (Eq.refl true)).2.2.1); let vLP12 := @Rules.Scale.K true 10000000000 1; let vLP13 := @Rules.Scale.K true 2 1; let vLP14 := @Rules.Scale.K true 9765625 1; let vLP15 := @Rules.L true (2); let vLP16 := @RealTerm.eqGe vLP15 (1) (@Rules.Scale.linear vLP15 (1) false 1 0 Rules.Scale.logTwo); let vLP17 := @Rules.Scale.K true 5 1; have lLP18 := linearBound15981870790374341977 vLP17 vLP15 vLP16 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP19 := linearBound7323668552080256655 vLP14 vLP17 lLP18 (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)); have lLP20 := linearBound12257532415795490489 vLP12 vLP13 vLP14 (@chainWW (1) vLP15 vLP13 vLP16 (@RealTerm.eqGe vLP13 vLP15 (@Rules.Scale.K2 true))) lLP19 (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)); let vLP21 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP22 := linearBound12936076637513486913 vLP5 vLP12 lLP20 (@Rules.Scale.liftUnit true wLP4 false 10000000000 1 vLP21); have lLP23 := linearBound65085994082540919 wLP4 Rules.one_rule (@Rules.Scale.linear wLP4 (1) false 10000000000 0 vLP21); have lLP24 := linearBound11503027563108625725 vLP3 vLP5 lLP11 lLP22 Rules.one_rule (@liftLe true wLP4 wLP2 (R_large g) lLP23); lLP24)))
  power_two := ⟨_, rfl⟩
  card_le_Q := by exact (let wLP0 : ℕ := (Fintype.card g.σ); let wLP1 : ℕ := g.Q; (@Classical.byContradiction (wLP0 ≤ wLP1) (fun (hLP2 : (¬wLP0 ≤ wLP1)) => let wLP3 : ℝ := wLP0.cast; let vLP4 := @Rules.L true wLP3; let wLP5 : ℝ := g.R; let vLP6 := @Rules.L true wLP5; let vLP7 := @Rules.L true (2); let wLP8 : ℝ := (wLP5 ^ 100); let vLP9 := @Rules.L true wLP8; let wLP10 : ℝ := (10 ^ 10); let vLP11 := @Rules.L true wLP10; let vLP12 := @Rules.Scale.K true 10000000000 1; let vLP13 := @Rules.Scale.K true 2 1; let vLP14 := @Rules.Scale.K true 9765625 1; let vLP15 := @Rules.Scale.K true 5 1; let wLP16 : ℝ := wLP1.cast; let vLP17 := @Rules.L true wLP16; let vLP18 := @Rules.Scale.pow (10) (10) 10 1 (@Rules.Scale.nat 10); have lLP19 := linearBound65085994082540919 wLP10 Rules.one_rule (@Rules.Scale.linear wLP10 (1) false 10000000000 0 vLP18); let vLP20 := ((Transcendence.Arith.Scl.Rules.npowLit true wLP5 (100) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) wLP10 wLP5 lLP19 (R_large g)); have lLP21 := linearBound12740529667332280148 vLP4 vLP6 vLP7 vLP9 vLP11 vLP12 vLP13 vLP14 vLP15 vLP17 (@liftLe true wLP3 wLP5 (card_le g) (@chainWS (0 : ℝ) wLP16 wLP3 ((Transcendence.Arith.Scl.Rules.nat_rules wLP1).1) ((Transcendence.Arith.Scl.Asym.natNLe wLP0 wLP1 hLP2).1))) Rules.one_rule (@Rules.Scale.linear vLP7 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP5 (100) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true wLP10 false 10000000000 1 vLP18) (@Rules.Scale.Kproduct true 10000000000 10 2 9765625 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) (@Rules.Scale.Kpower true 9765625 10 5 (Eq.refl true)) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true wLP10 wLP5 (R_large g) lLP19) (@liftLe true wLP8 wLP16 (Q_big g) vLP20) (@liftLt true wLP16 wLP3 ((Transcendence.Arith.Scl.Asym.natNLe wLP0 wLP1 hLP2).1) (@chainSW (0 : ℝ) wLP8 wLP16 vLP20 (Q_big g))); lLP21)))
  n_mult := dvd_refl _
  z := v.z
  small := by
    intro t
    change |(v.z v.star t : ℝ)| ≤ exp (2 * g.height / g.K)
    rw [v.at_star]
    refine (g.small t).trans ?_
    exact (let wLP0 : ℝ := g.H; let wLP1 : ℝ := g.K; let wLP2 : ℝ := (wLP0 / wLP1); let wLP3 : ℝ := (exp wLP2); let wLP4 : ℝ := (2 * wLP3); let wLP5 : ℝ := g.height; let wLP6 : ℝ := (2 * wLP5); let wLP7 : ℝ := (wLP6 / wLP1); let wLP8 : ℝ := (exp wLP7); (@Classical.byContradiction (wLP4 ≤ wLP8) (fun (hLP9 : (¬wLP4 ≤ wLP8)) => let wLP10 : ℝ := wLP1⁻¹; let wLP11 : ℝ := (wLP0 * wLP10); let wLP12 : ℝ := (wLP6 * wLP10); let vLP13 := @Rules.L false wLP8; let vLP14 := @Rules.L false wLP3; let wLP15 : ℝ := (wLP10 * wLP5); let vLP16 := @Rules.L false wLP4; let vLP17 := @Rules.Scale.K false 2 1; let wLP18 : ℝ := (wLP10 * wLP0); let wLP19 : ℝ := (wLP10 * 1); let wLP20 : ℝ := (wLP0 * wLP19); let wLP21 : ℝ := (wLP0 * 1); let vLP22 := @Monomial.Proof.single wLP10; let vLP23 := @Monomial.Proof.single wLP0; let vLP24 := @Monomial.Proof.right wLP19; let vLP25 := @Monomial.Proof.left wLP19; let wLP26 : ℝ := (wLP10 * wLP6); let wLP27 : ℝ := (wLP6 * wLP19); let wLP28 : ℝ := (wLP6 * 1); let vLP29 := @Monomial.Proof.single wLP6; let vLP30 := @Monomial.Proof.join wLP26 wLP12 wLP27 (@Monomial.Proof.merge wLP10 wLP6 wLP19 wLP28 wLP27 vLP22 vLP29 (@Monomial.Proof.takeR wLP6 wLP19 (1) wLP19 vLP24)) (@Monomial.Proof.merge wLP6 wLP10 wLP28 wLP19 wLP27 vLP29 vLP22 (@Monomial.Proof.takeL wLP6 (1) wLP19 wLP19 vLP25)); let vLP31 := @Rules.Scale.linear wLP6 wLP5 false 2 0 (@Rules.Scale.left (2) wLP5 false 2 1 (@Rules.Scale.nat 2)); have lLP32 := linearBound11020491002357231460 wLP0 wLP6 wLP5 (H_le g) vLP31; let vLP33 := @Rules.L false wLP15; let vLP34 := @Rules.L false vLP17; let vLP35 := @chainSW (0 : ℝ) wLP1 wLP0 (K_pos g) (K_H g); let vLP36 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP10 wLP5).1) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP1).2.1 (K_pos g)) (@chainSW (0 : ℝ) wLP0 wLP5 vLP35 (H_le g)); let vLP37 := @Rules.L false wLP0; let vLP38 := @Rules.L false wLP5; let vLP39 := @Rules.L false (1); let vLP40 := @Rules.L false wLP10; let vLP41 := @Rules.L false wLP1; let vLP42 := @Rules.L false (2); have lLP43 := linearBound5811928107307658890 vLP42 (@RealTerm.weaken (0 : ℝ) (1) Rules.one_rule) Transcendence.Arith.Scl.Rules.log_two_false.1; let vLP44 := @Rules.Scale.K2 false; have lLP45 := linearBound17793059364664089148 vLP42 Transcendence.Arith.Scl.Rules.log_two_false.2; have lLP46 := linearBound14678289325516672373 vLP17 vLP42 lLP45 vLP44; have lLP47 := linearBound7957673351921528096 vLP17 lLP46 Rules.one_rule; have lLP48 := linearBound5407657805019790345 vLP34 vLP33 vLP37 vLP38 vLP39 vLP40 vLP41 (@liftLe false wLP0 wLP5 (H_le g) vLP35) (@Rules.log_one_rule false) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP1).1) (@liftLe false wLP1 wLP0 (K_H g) (K_pos g)) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP10 wLP5).2.2.2.2.2.2.2.2.2.2.1) vLP36) (@Rules.compareLt false false false 0 0 vLP17 (1) (@chainSW (0 : ℝ) vLP42 vLP17 lLP43 (@RealTerm.eqGe vLP17 vLP42 vLP44)) lLP47); have lLP49 := linearBound17766641829327699214 wLP11 wLP12 vLP13 vLP14 wLP15 vLP16 vLP17 (@Project.posLe wLP10 (2 * wLP0) wLP6 (2 * wLP11) wLP12 (@Monomial.Proof.scale wLP10 2 wLP0 wLP11 (@Monomial.Proof.join wLP18 wLP11 wLP20 (@Monomial.Proof.merge wLP10 wLP0 wLP19 wLP21 wLP20 vLP22 vLP23 (@Monomial.Proof.takeR wLP0 wLP19 (1) wLP19 vLP24)) (@Monomial.Proof.merge wLP0 wLP10 wLP21 wLP19 wLP20 vLP23 vLP22 (@Monomial.Proof.takeL wLP0 (1) wLP19 wLP19 vLP25)))) vLP30 ((Transcendence.Arith.Scl.Rules.inv_rules false wLP1).2.1 (K_pos g)) lLP32) ((Transcendence.Arith.Scl.Rules.exp_false wLP7).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) (@Monomial.Proof.dist wLP10 wLP6 (2 * wLP5) wLP12 (2 * wLP15) vLP30 (@Monomial.Proof.scale wLP10 2 wLP5 wLP15 (@Monomial.Proof.rfl' wLP15)) vLP31) (@liftLt false wLP8 wLP4 (@Asym.realNLe wLP4 wLP8 hLP9) ((Transcendence.Arith.Scl.Rules.exp_false wLP7).1)) ((Transcendence.Arith.Scl.Rules.Scale.lift false wLP4 wLP3 false 2 1 (Transcendence.Arith.Scl.Rules.Scale.left (2) wLP3 false 2 1 (Transcendence.Arith.Scl.Rules.Scale.nat 2)) (Eq.refl true)).1 (Transcendence.Arith.Scl.Rules.exp_false wLP2).1) (@RealTerm.notLe wLP15 vLP17 (@revLe (@RealTerm.le wLP15 vLP17) vLP33 vLP34 (@Rules.compareLe false false false 0 0 wLP15 vLP17 vLP36) lLP48)); lLP49)))
  tiny := v.tiny
  sim := by
    intro i _ t
    change _ ∣ _ - v.z v.star t
    rw [v.at_star]
    exact v.sim i t

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Erdos.Ms19VojtaProductCount.Collision
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities8

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Simulation Primes

open OAI.Linear.SimulationPrimes

open OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma bad_le {e : ℤ} (he : e ≠ 0) {A : ℝ} (he' : |(e : ℝ)| ≤ exp A) :
    (e.natAbs.primeFactors.card : ℝ) ≤ 2 * A := by
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr he) (Nat.prod_primeFactors_dvd e.natAbs)
  have h' := e.natAbs.primeFactors.pow_card_le_prod (fun p ↦ p) 2
    (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
  exact (let wLP0 : ℕ := e.natAbs; let wLP1 : ℕ := #wLP0.primeFactors; let wLP2 : ℝ := wLP1.cast; let wLP3 : ℝ := (2 * A); (@Classical.byContradiction (wLP2 ≤ wLP3) (fun (hLP4 : (¬wLP2 ≤ wLP3)) => let wLP5 : ℝ := (Nat.cast (2)); let vLP6 := @HMul.hMul ℝ ℝ ℝ instHMul wLP2 (@Rules.L false wLP5); let vLP7 := @Rules.L false (2); let wLP8 : ℝ := (rexp A); let vLP9 := @Rules.L false wLP8; let wLP10 : ℕ := (2 ^ wLP1); let wLP11 : ℝ := wLP10.cast; let vLP12 := @Rules.L false wLP11; let wLP13 : ℝ := (wLP5 ^ wLP1); let vLP14 := @Rules.L false wLP13; let wLP15 : ℝ := wLP0.cast; let vLP16 := @Rules.L false wLP15; let wLP17 : ℝ := e.cast; let wLP18 : ℝ := |wLP17|; let vLP19 := @Rules.L false wLP18; let wLP20 : ℝ := (wLP2 * 1); let vLP21 := @Monomial.Proof.single wLP2; let vLP22 := @Monomial.Proof.rfl' (1); let vLP23 := @Monomial.Proof.right wLP20; let vLP24 := @HMul.hMul ℝ ℝ ℝ instHMul vLP7 wLP20; let vLP25 := @HMul.hMul ℝ ℝ ℝ instHMul vLP7 (1); let vLP26 := @Monomial.Proof.single vLP7; let vLP27 := @Monomial.Proof.merge wLP2 vLP7 wLP20 vLP25 vLP24 vLP21 vLP26 (@Monomial.Proof.takeR vLP7 wLP20 (1) wLP20 vLP23); have lLP28 := linearBound5811928107307658890 vLP7 (@RealTerm.weaken (0 : ℝ) (1) Rules.one_rule) Transcendence.Arith.Scl.Rules.log_two_false.1; let wLP29 : ℝ := (Transcendence.Arith.Scl.Rules.L false wLP5); let vLP30 := @Rules.nat_pow (2) wLP1; let vLP31 := @Rules.compareEq false wLP11 wLP13 vLP30; let vLP33 := @Asym.natLe wLP10 wLP0 (@LE.le.trans ℕ Nat.instPreorder wLP10 (@Finset.prod ℕ ℕ Nat.instCommMonoid wLP0.primeFactors (fun (hLP32 : ℕ) => hLP32)) wLP0 h' h); let vLP34 := @Rules.Scale.nat 2; have lLP35 := linearBound11446091068935140635 Rules.one_rule (@Rules.Scale.linear (2) (1) false 2 0 vLP34); let vLP36 := @chainSW (0 : ℝ) wLP13 wLP11 (((Transcendence.Arith.Scl.Rules.pow_rules false wLP5 wLP1).2.1) lLP35) (@RealTerm.eqGe wLP11 wLP13 vLP30); let vLP37 := @liftLe false wLP11 wLP15 vLP33 vLP36; let vLP38 := @Rules.int_natAbs e; let vLP39 := @Rules.compareEq false wLP15 wLP18 vLP38; let vLP40 := @liftLe false wLP18 wLP8 he' (@chainSW (0 : ℝ) wLP15 wLP18 (@chainSW (0 : ℝ) wLP11 wLP15 vLP36 vLP33) (@RealTerm.eqLe wLP15 wLP18 vLP38)); let vLP41 := @Rules.Scale.linear wLP3 A false 2 0 (@Rules.Scale.left (2) A false 2 1 vLP34); have lLP42 := linearBound17185146877918715035 wLP3 A (@chainWW (0 : ℝ) vLP9 A (@chainWW (0 : ℝ) vLP19 vLP9 (@chainWW (0 : ℝ) vLP16 vLP19 (@chainWW (0 : ℝ) vLP12 vLP16 (@chainWW (0 : ℝ) vLP14 vLP12 (@chainWW (0 : ℝ) vLP6 vLP14 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP2 wLP29).2.2.2.2.1) ((Transcendence.Arith.Scl.Rules.nat_rules wLP1).1) (@RealTerm.weaken (0 : ℝ) vLP7 lLP28)) (@RealTerm.eqGe vLP14 vLP6 ((Transcendence.Arith.Scl.Rules.pow_rules false wLP5 wLP1).2.2.1))) (@RealTerm.eqGe vLP12 vLP14 vLP31)) vLP37) (@RealTerm.eqLe vLP16 vLP19 vLP39)) vLP40) (@RealTerm.eqLe vLP9 A ((Transcendence.Arith.Scl.Rules.exp_false A).2))) vLP41; let vLP43 := @Asym.realNLe wLP2 wLP3 hLP4; let vLP44 := @chainWS (0 : ℝ) wLP3 wLP2 lLP42 vLP43; have lLP45 := linearBound10711036696967678508 wLP2 vLP6 vLP7 wLP3 vLP9 A vLP12 vLP14 vLP16 vLP19 (@Project.posLt wLP2 (69 * (1)) (100 * vLP7) (69 * wLP2) (100 * vLP6) (@Monomial.Proof.scale wLP2 69 (1) wLP2 (@Monomial.Proof.join wLP20 wLP2 wLP20 (@Monomial.Proof.merge wLP2 (1) wLP20 (1) wLP20 vLP21 vLP22 vLP23) vLP21)) (@Monomial.Proof.scale wLP2 100 vLP7 vLP6 (@Monomial.Proof.join (@HMul.hMul ℝ ℝ ℝ instHMul wLP2 vLP7) vLP6 vLP24 vLP27 vLP27)) vLP44 Transcendence.Arith.Scl.Rules.log_two_false.1) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 vLP43 ((Transcendence.Arith.Scl.Rules.exp_false A).2) vLP31 vLP39 vLP41 ((Transcendence.Arith.Scl.Rules.pow_rules false wLP5 wLP1).2.2.1) vLP37 vLP40 (@Project.posLe vLP7 (1) wLP2 vLP7 vLP6 (@Monomial.Proof.join vLP25 vLP7 vLP25 (@Monomial.Proof.merge vLP7 (1) vLP25 (1) vLP25 vLP26 vLP22 (@Monomial.Proof.right vLP25)) vLP26) (@Monomial.Proof.join (@HMul.hMul ℝ ℝ ℝ instHMul vLP7 wLP2) vLP6 vLP24 (@Monomial.Proof.merge vLP7 wLP2 vLP25 wLP20 vLP24 vLP26 vLP21 (@Monomial.Proof.takeL vLP7 (1) wLP20 wLP20 (@Monomial.Proof.left wLP20))) vLP27) lLP28 (((Transcendence.Arith.Scl.Rules.nat_rules wLP1).2) vLP44)); lLP45)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem helper_primes {n : ℕ} {e : ℤ} {A L : ℝ} (hL : 10 ≤ L) (he : e ≠ 0)
    (he' : |(e : ℝ)| ≤ exp A)
    (h : n + 2 * A ≤ exp L) :
    ∃ f : Fin n → ℕ, Injective f ∧
      ∀ i, (f i).Prime ∧ (¬ (f i : ℤ) ∣ e) ∧ L ≤ log (f i) ∧ log (f i) ≤ 6 * L := by
  let u := ⌈exp L⌉₊
  have hu : 100 ≤ u := by exact (let wLP0 : ℝ := (rexp L); let wLP1 : ℕ := ⌈wLP0⌉₊; (@Classical.byContradiction (100 ≤ wLP1) (fun (hLP2 : (¬100 ≤ wLP1)) => let wLP3 : ℝ := (Nat.cast (100)); let vLP4 := @Rules.L false wLP3; let wLP5 : ℝ := wLP1.cast; let vLP6 := @Rules.L false wLP5; let vLP7 := @Rules.Scale.K false 100 1; let vLP8 := @Rules.Scale.K false 2 1; let vLP9 := @Rules.Scale.K false 25 1; let vLP10 := @Rules.L false (2); have lLP11 := linearBound17793059364664089148 vLP10 Transcendence.Arith.Scl.Rules.log_two_false.2; have lLP12 := linearBound14678289325516672373 vLP8 vLP10 lLP11 (@Rules.Scale.K2 false); let vLP13 := @Rules.Scale.K false 5 1; have lLP14 := linearBound15886237344224761545 vLP13 vLP10 lLP11 ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).2); have lLP15 := linearBound6470329188806278439 vLP9 vLP13 lLP14 (@Rules.Scale.Kpower false 25 2 5 (Eq.refl true)); have lLP16 := linearBound13415629301846053222 vLP7 vLP8 vLP9 lLP12 lLP15 (@Rules.Scale.Kproduct false 100 2 2 25 (Eq.refl true) (Eq.refl true)); have lLP17 := linearBound937980148737371730 vLP4 vLP7 lLP16 (@Rules.Scale.liftUnit false wLP3 false 100 1 (@Rules.Scale.nat (100))); let vLP18 := @Rules.L false wLP0; have lLP19 := linearBound13165784419472399146 vLP4 vLP6 lLP17 (@chainWW (10 * (1)) vLP18 vLP6 (@chainWW (10 * (1)) L vLP18 (@chainWW (10 * (1)) (10) L (@RealTerm.eqGe (10) (10 * (1)) (@Rules.Scale.linear (10) (1) false 10 0 (@Rules.Scale.nat 10))) hL) (@RealTerm.eqGe vLP18 L ((Transcendence.Arith.Scl.Rules.exp_false L).2))) (@liftLe false wLP0 wLP5 ((Transcendence.Arith.Scl.Rules.nat_ceil wLP0).1) ((Transcendence.Arith.Scl.Rules.exp_false L).1))) Rules.one_rule (@liftLt false wLP5 wLP3 ((Transcendence.Arith.Scl.Asym.natNLe (100) wLP1 hLP2).1) (@chainSW (0 : ℝ) wLP0 wLP5 ((Transcendence.Arith.Scl.Rules.exp_false L).1) ((Transcendence.Arith.Scl.Rules.nat_ceil wLP0).1))); lLP19)))
  obtain ⟨q, hq, hq', hlo, hhi⟩ := OAI.NumberTheory.Transcendence.MumfordTate.D.exists_primes u hu
  let P := univ.map (Embedding.mk q hq)
  let bad := e.natAbs.primeFactors
  let good := P \ bad
  have hc : n + bad.card ≤ P.card := by
    simp only [P, card_map, card_univ, Fintype.card_fin]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
    exact ((add_le_add le_rfl (bad_le he he')).trans h).trans (Nat.le_ceil _)
  obtain ⟨f⟩ : Nonempty (Fin n ↪ good) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Nat.le_of_add_le_add_right (hc.trans (card_le_card_sdiff_add_card))
  refine ⟨Subtype.val ∘ f, Subtype.val_injective.comp f.injective, ?_⟩
  intro i
  dsimp only [comp_apply]
  obtain ⟨hm, hn⟩ := mem_sdiff.mp (f i).property
  obtain ⟨j, _, heq⟩ := mem_map.mp hm
  change q j = _ at heq
  rw [← heq] at hn ⊢
  have hp : (0 : ℝ) < q j := by exact_mod_cast (hq' j).pos
  refine ⟨hq' j, fun hd ↦ hn ((hq' j).mem_primeFactors ?_ (Int.natAbs_ne_zero.mpr he)),
    (le_log_iff_exp_le hp).mpr ?_, (log_le_iff_le_exp hp).mpr ?_⟩
  · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hlo j))
  · refine (Nat.cast_le.mpr (hhi j)).trans ?_
    exact (let wLP0 : ℝ := (rexp L); let wLP1 : ℕ := ⌈wLP0⌉₊; let wLP2 : ℕ := (wLP1 ^ 3); let wLP3 : ℝ := wLP2.cast; let wLP4 : ℝ := (6 * L); let wLP5 : ℝ := (rexp wLP4); (@Classical.byContradiction (wLP3 ≤ wLP5) (fun (hLP6 : (¬wLP3 ≤ wLP5)) => let vLP7 := @Rules.L false (2); let vLP8 := @Rules.L false wLP5; let vLP9 := @Rules.L false wLP3; let wLP10 : ℝ := wLP1.cast; let wLP11 : ℝ := (wLP10 ^ 3); let vLP12 := @Rules.L false wLP11; let vLP13 := @Rules.L false wLP10; let vLP14 := @Rules.L false wLP0; let wLP15 : ℝ := (max wLP0 (0)); let vLP16 := @Rules.L false wLP15; let vLP17 := @Rules.Scale.linear (10) (1) false 10 0 (@Rules.Scale.nat 10); let vLP18 := @Rules.compareEq false wLP3 wLP11 (@Rules.nat_pow wLP1 (3)); let vLP19 := @Rules.Scale.linear wLP4 L false 6 0 (@Rules.Scale.left (6) L false 6 1 (@Rules.Scale.nat 6)); let vLP20 := @liftLt false wLP5 wLP3 (@Asym.realNLe wLP3 wLP5 hLP6) ((Transcendence.Arith.Scl.Rules.exp_false wLP4).1); have lLP21 := linearBound13152918815401425433 wLP4 L (@chainWW (10 * (1)) (10) L (@RealTerm.eqGe (10) (10 * (1)) vLP17) hL) vLP19; have lLP22 := linearBound3054760115552910137 vLP13 vLP12 (@chainSW (60 * (1)) vLP9 vLP12 (@chainWS (60 * (1)) vLP8 vLP9 (@chainWW (60 * (1)) wLP4 vLP8 lLP21 (@RealTerm.eqGe vLP8 wLP4 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2))) vLP20) (@RealTerm.eqLe vLP9 vLP12 vLP18)) ((Transcendence.Arith.Scl.Rules.npowLit false wLP10 (3) (Eq.refl true)).2.2.1); have lLP23 := linearBound8280370309911946625 wLP10 vLP13 lLP22 ((Transcendence.Arith.Scl.Rules.log_rules false wLP10).2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP1).1); have lLP24 := linearBound1842895810395844346 wLP15 wLP10 lLP23 ((Transcendence.Arith.Scl.Rules.nat_ceil wLP0).2.1); have lLP25 := linearBound6852362919496507473 wLP15 lLP24 Rules.one_rule; have lLP26 := linearBound5152687867275987453 wLP10 wLP15 ((Transcendence.Arith.Scl.Rules.nat_ceil wLP0).2.1) lLP25; have lLP27 := linearBound10439465120294047975 L vLP7 vLP8 wLP4 vLP9 vLP12 vLP13 vLP14 vLP16 hL Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.2 vLP17 ((Transcendence.Arith.Scl.Rules.exp_false wLP4).2) vLP18 vLP19 ((Transcendence.Arith.Scl.Rules.npowLit false wLP10 (3) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.exp_false L).2) vLP20 (@Rules.compareEq false wLP15 wLP0 (((Transcendence.Arith.Scl.Rules.max_rules wLP0 (0)).2.2.2) (@RealTerm.weaken (0 : ℝ) wLP0 ((Transcendence.Arith.Scl.Rules.exp_false L).1)))) (@Rules.compareLt false false false 0 1 wLP10 wLP15 (@chainSW (0 : ℝ) wLP0 wLP10 ((Transcendence.Arith.Scl.Rules.exp_false L).1) ((Transcendence.Arith.Scl.Rules.nat_ceil wLP0).1)) lLP26); lLP27)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

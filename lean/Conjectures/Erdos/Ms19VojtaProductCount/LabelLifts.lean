import Conjectures.Erdos.Ms19VojtaProductCount.LabelBounds
import Mathlib.Data.ZMod.Units
import Conjectures.Erdos.Ms19VojtaProductCount.AmbientBound
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities3

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Label Lifts

open OAI.Linear.LabelLifts

open OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

section
variable {R : Type} [CommRing R]

omit [Fintype I] [DecidableEq I] in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma eval_congr {x x' : I → ℤ} (hx : ∀ i, (x i : R) = ↑(x' i))
    (p : MvPolynomial I ℤ) :
    (eval x p : R) = ↑(eval x' p) := by
  simp_rw [← OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.zEval, hx]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma lab_congr {u v : LabelData I A} (hu : C.Valid u) (hv : C.Valid v)
    (unit : IsUnit (C.z u.x : R))
    (hx : ∀ i, (u.x i : R) = ↑(v.x i)) (hw : (u.w : R) = ↑v.w)
    (ht : ∀ a, (u.t a : R) = ↑(v.t a)) (i : Index I A) :
    (C.label u i : R) = ↑(C.label v i) := by
  cases i with
  | y a i =>
      rw [label, label]
      apply unit.mul_left_cancel
      have hz : (C.z u.x : R) = ↑(C.z v.x) := eval_congr hx _
      rw [← Int.cast_mul, ← hu.2, hz, ← Int.cast_mul, ← hv.2,
        Int.cast_mul, Int.cast_mul, hw, eval_congr hx]
  | _ =>
      simp only [label, twist, retractionFactor, linear, z, clearingFactor, j, jac,
        Int.cast_mul, Int.cast_pow, Int.cast_sum, eval_congr hx, hx, hw, ht]
end

variable {n r : ℝ} {u : LabelData I A}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem lift (h : C.Bounds n r) (hu : C.Valid u)
    (ℓ : ℕ) (hp : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ C.z u.x) :
    ∃ a, C.Labeled a ∧ (∀ i, (ℓ : ℤ) ^ ((C.m + 1 : ℕ)) ∣ a i - C.label u i) ∧
      ∀ i, |(a i : ℝ)| ≤ exp (((C.m : ℝ)) ^ 20 * (log ℓ + r)) := by
  let q := ℓ ^ ((C.m + 1 : ℕ))
  have : Fact (1 < q) := ⟨one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)⟩
  let R := log ℓ + r
  have hl : 0 ≤ log ℓ := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
  have h' : C.Bounds n R := h.mono (le_add_of_nonneg_left hl)
  have small (a : ZMod q) : ∃ z : ℤ, (z : ZMod q) = a ∧ Short (((C.m : ℝ)) ^ 2 * R) z := by
    refine ⟨a.val, by simp, Short.iff_abs.mpr ?_⟩
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (Nat.cast_le.mpr a.val_lt.le).trans ?_
    unfold q R
    rw [Nat.cast_pow]
    calc
      _ = exp (((C.m + 1 : ℕ)) * log ℓ) := by rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        exact (let wLP0 : ℕ := C.m; let wLP1 : ℕ := (wLP0 + 1); let wLP2 : ℝ := wLP1.cast; let wLP3 : ℝ := ℓ.cast; let wLP4 : ℝ := (log wLP3); let wLP5 : ℝ := (wLP2 * wLP4); let wLP6 : ℝ := wLP0.cast; let wLP7 : ℝ := (wLP6 ^ 2); let wLP8 : ℝ := (wLP4 + r); let wLP9 : ℝ := (wLP7 * wLP8); (@Classical.byContradiction (wLP5 ≤ wLP9) (fun (hLP10 : (¬wLP5 ≤ wLP9)) => let vLP11 := @Rules.L false wLP3; let vLP12 := @Rules.L false vLP11; let vLP13 := @Rules.L false wLP8; let vLP14 := @Rules.L false (2); let vLP15 := @Rules.L false wLP7; let vLP16 := @Rules.L false wLP6; let vLP17 := @Rules.L false (10); let vLP18 := @Rules.Scale.K false 10 1; let vLP19 := @Rules.Scale.K false 2 1; let vLP20 := @Rules.Scale.K false 5 1; let vLP21 := @Rules.L false n; let vLP22 := @Rules.L false wLP5; let vLP23 := @Rules.L false wLP2; let vLP24 := @Rules.L false wLP9; have lLP25 := linearBound9820617760702590814 wLP8 vLP11 r hl (@chainSW (0 : ℝ) (1) r Rules.one_rule h.one) (@Rules.add_rule wLP4 r); let vLP26 := @Asym.realNLe wLP5 wLP9 hLP10; let vLP27 := @chainWS (0 : ℝ) wLP9 wLP5 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP7 wLP8).2.2.2.2.1) ((Transcendence.Arith.Scl.Rules.powEvenRules wLP6 (2) (Transcendence.Arith.Scl.Rules.powEven 1)).1) (@RealTerm.weaken (0 : ℝ) wLP8 lLP25)) vLP26; have lLP28 := linearBound9749535743766883636 r h.one Rules.one_rule; have lLP29 := linearBound11399769780088538736 vLP11 wLP8 r (@Rules.add_rule wLP4 r) lLP28; let vLP30 := @Rules.Scale.nat 10; let vLP31 := @Rules.Scale.linear (10) (1) false 10 0 vLP30; have lLP32 := linearBound10526659750913806611 Rules.one_rule vLP31; let vLP33 := @chainSW (0 : ℝ) (10) n lLP32 h.n0; let vLP34 := @chainSW (0 : ℝ) n wLP6 vLP33 (Bounds.n_le h); let vLP35 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP7 wLP8).1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP6 (2) (Eq.refl true)).2.1) vLP34) lLP25; let wLP36 : ℝ := (Nat.cast (1)); let vLP37 := @Rules.Scale.linear wLP36 (1) false 1 0 (@Rules.Scale.nat (1)); let vLP38 := @Rules.nat_add wLP0 (1); have lLP39 := linearBound7765831755110475137 wLP2 wLP6 wLP36 vLP34 (@RealTerm.weaken (0 : ℝ) wLP36 (@chainSW (0 : ℝ) (1) wLP36 Rules.one_rule (@RealTerm.eqGe wLP36 (1) vLP37))) vLP38; have lLP40 := linearBound11192171374785999509 wLP36 wLP6 (@RealTerm.eqLe wLP36 (1) vLP37) (@chainWW (10 * (1)) n wLP6 (@chainWW (10 * (1)) (10) n (@RealTerm.eqGe (10) (10 * (1)) vLP31) h.n0) (Bounds.n_le h)) Rules.one_rule; have lLP41 := linearBound1552477703312973685 wLP2 wLP6 wLP36 vLP38 lLP40; have lLP42 := linearBound11698421955866307463 vLP12 vLP13 vLP14 vLP15 vLP16 vLP17 vLP18 vLP19 vLP20 vLP21 vLP22 vLP23 vLP24 (@Rules.compareLe false false false 0 0 vLP11 wLP8 (@RealTerm.notLe vLP11 (0 : ℝ) (@revLe (@RealTerm.le vLP11 (0 : ℝ)) wLP5 (0 : ℝ) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP2 wLP4).2.2.2.2.2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP1).1) vLP27)) lLP29) Rules.one_rule Transcendence.Arith.Scl.Rules.log_two_false.1 ((Transcendence.Arith.Scl.Rules.npowLit false wLP6 (2) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit false (10) false 10 1 vLP30) (@Rules.Scale.Kproduct false 10 1 2 5 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 false) ((Transcendence.Arith.Scl.Rules.Scale.enclose false 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe false (10) n h.n0 lLP32) (@liftLe false n wLP6 (Bounds.n_le h) vLP33) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP2 wLP4).2.2.2.2.2.2.2.2.2.2.1) vLP27) (@liftLt false wLP9 wLP5 vLP26 vLP35) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP7 wLP8).2.2.2.2.2.2.2.2.2.2.1) vLP35) (@Rules.compareLe false false false 0 1 wLP2 wLP6 lLP39 lLP41); lLP42)))
  have unit : IsUnit (C.z u.x : ZMod q) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr he).pow_left
  obtain ⟨d, hd⟩ := unit.dvd (a := (u.w : ZMod q))
  obtain ⟨c, hc, bc⟩ := small d
  choose x hx bx using fun i => small (u.x i)
  choose t ht bt using fun a => small (u.t a)
  let v : LabelData I A := ⟨x, C.z x * c, fun a i => eval x (C.N a i) * c, t⟩
  have hz : (C.z x : ZMod q) = ↑(C.z u.x) := eval_congr hx _
  have hw : (v.w : ZMod q) = ↑u.w := by rw [hd]; simp only [v, Int.cast_mul, hz, hc]
  have valid : C.Valid v := by
    refine ⟨?_, fun _ _ => mul_left_comm ..⟩
    change C.z x ≠ 0
    intro h0
    exact unit.ne_zero (hz.symm.trans (by rw [h0, Int.cast_zero]))
  refine ⟨C.label v, ⟨_, valid, rfl⟩, ?_, ?_⟩
  · intro i
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact lab_congr valid hu (show IsUnit (C.z x : ZMod q) by rwa [hz]) hx hw ht i
  · have hsize : ((C.m : ℝ)) ^ 4 * R + ((C.m : ℝ)) ^ 2 * R ≤ ((C.m : ℝ)) ^ 12 * R := by
      exact (let wLP0 : ℕ := C.m; let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := (wLP1 ^ 4); let wLP3 : ℝ := (wLP2 * R); let wLP4 : ℝ := (wLP1 ^ 2); let wLP5 : ℝ := (wLP4 * R); let wLP6 : ℝ := (wLP3 + wLP5); let wLP7 : ℝ := (wLP1 ^ 12); let wLP8 : ℝ := (wLP7 * R); (@Classical.byContradiction (wLP6 ≤ wLP8) (fun (hLP9 : (¬wLP6 ≤ wLP8)) => let vLP10 := @Rules.L true (2); let vLP11 := @Rules.Scale.K true 5 1; let vLP12 := @Rules.L true wLP2; let vLP13 := @Rules.L true wLP1; let vLP14 := @Rules.L true wLP4; let vLP15 := @Rules.L true (10); let vLP16 := @Rules.Scale.K true 10 1; let vLP17 := @Rules.Scale.K true 2 1; let vLP18 := @Rules.L true n; let vLP19 := @Rules.L true wLP3; let vLP20 := @Rules.L true R; let vLP21 := @Rules.L true wLP5; let vLP22 := @Rules.Scale.linear vLP10 (1) false 1 0 Rules.Scale.logTwo; let vLP23 := @Rules.Scale.nat 10; let vLP24 := @Rules.Scale.liftUnit true (10) false 10 1 vLP23; let vLP25 := @Rules.Scale.Kproduct true 10 1 2 5 (Eq.refl true) (Eq.refl true); let vLP26 := @Rules.Scale.K2 true; have lLP27 := linearBound10526659750913806611 Rules.one_rule (@Rules.Scale.linear (10) (1) false 10 0 vLP23); let vLP28 := @liftLe true (10) n h.n0 lLP27; let vLP29 := @chainSW (0 : ℝ) (10) n lLP27 h.n0; let vLP30 := @liftLe true n wLP1 (Bounds.n_le h) vLP29; let vLP31 := @chainSW (0 : ℝ) n wLP1 vLP29 (Bounds.n_le h); let vLP32 := @chainSW (0 : ℝ) (1) R Rules.one_rule h'.one; let vLP33 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP2 R).1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (4) (Eq.refl true)).2.1) vLP31) vLP32; let vLP34 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP2 R).2.2.2.2.2.2.2.2.2.2.1) vLP33; let vLP35 := @Rules.L true wLP8; let vLP36 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP7 R).1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (12) (Eq.refl true)).2.1) vLP31) vLP32; let vLP37 := @Rules.L true wLP7; have lLP38 := linearBound384775790872693825 vLP19 vLP10 vLP35 vLP11 vLP37 vLP13 vLP12 vLP15 vLP16 vLP17 vLP18 vLP20 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule vLP22 ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (12) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (4) (Eq.refl true)).2.2.1) vLP24 vLP25 vLP26 vLP28 vLP30 (((Transcendence.Arith.Scl.Rules.mul_rules true wLP7 R).2.2.2.2.2.2.2.2.2.2.1) vLP36) vLP34; have lLP39 := linearBound1204094125359177216 wLP3 wLP5 wLP8 wLP6 (@Asym.realNLe wLP6 wLP8 hLP9) (@Rules.add_rule wLP3 wLP5) (@RealTerm.notLe wLP8 (2 * wLP3) (@revLe (@RealTerm.le wLP8 (2 * wLP3)) vLP35 (vLP19 + (1 * vLP10)) (@Rules.compareLe true false false 0 1 wLP8 wLP3 vLP36) lLP38)); have lLP40 := linearBound9235909229353403202 vLP10 vLP11 vLP12 vLP13 vLP14 vLP15 vLP16 vLP17 vLP18 vLP19 vLP20 vLP21 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule vLP22 ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (4) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (2) (Eq.refl true)).2.2.1) vLP24 vLP25 vLP26 vLP28 vLP30 vLP34 (((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 R).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 R).1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (2) (Eq.refl true)).2.1) vLP31) vLP32)) (@Rules.compareLe true false false 0 0 wLP3 wLP5 vLP33 (@RealTerm.weaken wLP3 wLP5 lLP39)); lLP40)))
    have bw : Short (((C.m : ℝ)) ^ 12 * R) v.w := ((h'.short_z bx).mul bc).mono hsize
    have hsm : ((C.m : ℝ)) ^ 2 * R ≤ ((C.m : ℝ)) ^ 12 * R := by exact (let wLP0 : ℕ := C.m; let wLP1 : ℝ := wLP0.cast; let wLP2 : ℝ := (wLP1 ^ 2); let wLP3 : ℝ := (wLP2 * R); let wLP4 : ℝ := (wLP1 ^ 12); let wLP5 : ℝ := (wLP4 * R); (@Classical.byContradiction (wLP3 ≤ wLP5) (fun (hLP6 : (¬wLP3 ≤ wLP5)) => let vLP7 := @Rules.L true wLP5; let vLP8 := @Rules.L true wLP3; let vLP9 := @Rules.L true (2); let vLP10 := @Rules.L true wLP4; let vLP11 := @Rules.L true wLP1; let vLP12 := @Rules.L true wLP2; let vLP13 := @Rules.L true (10); let vLP14 := @Rules.Scale.K true 10 1; let vLP15 := @Rules.Scale.K true 2 1; let vLP16 := @Rules.Scale.K true 5 1; let vLP17 := @Rules.L true n; let vLP18 := @Rules.L true R; let vLP19 := @Asym.realNLe wLP3 wLP5 hLP6; let vLP20 := @Rules.Scale.nat 10; have lLP21 := linearBound10526659750913806611 Rules.one_rule (@Rules.Scale.linear (10) (1) false 10 0 vLP20); let vLP22 := @chainSW (0 : ℝ) (10) n lLP21 h.n0; let vLP23 := @chainSW (0 : ℝ) (1) R Rules.one_rule h'.one; let vLP24 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 R).1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (12) (Eq.refl true)).2.1) (@chainSW (0 : ℝ) n wLP1 vLP22 (Bounds.n_le h))) vLP23; have lLP25 := linearBound1754643730844167916 vLP7 vLP8 vLP9 vLP10 vLP11 vLP12 vLP13 vLP14 vLP15 vLP16 vLP17 vLP18 (@liftLt true wLP5 wLP3 vLP19 vLP24) Rules.one_rule (@Rules.Scale.linear vLP9 (1) false 1 0 Rules.Scale.logTwo) ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (12) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true wLP1 (2) (Eq.refl true)).2.2.1) (@Rules.Scale.liftUnit true (10) false 10 1 vLP20) (@Rules.Scale.Kproduct true 10 1 2 5 (Eq.refl true) (Eq.refl true)) (@Rules.Scale.K2 true) ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) (@liftLe true (10) n h.n0 lLP21) (@liftLe true n wLP1 (Bounds.n_le h) vLP22) (((Transcendence.Arith.Scl.Rules.mul_rules true wLP2 R).2.2.2.2.2.2.2.2.2.2.1) (@chainWS (0 : ℝ) wLP5 wLP3 (((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 R).2.2.2.2.1) ((Transcendence.Arith.Scl.Rules.powEvenRules wLP1 (12) (Transcendence.Arith.Scl.Rules.powEven 6)).1) (@RealTerm.weaken (0 : ℝ) R vLP23)) vLP19)) (((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 R).2.2.2.2.2.2.2.2.2.2.1) vLP24); lLP25)))
    exact fun i => ((h'.short_label (u := v) bx bw
      (fun a i => ((h'.short_num bx a i).mul bc).mono hsize)
      (fun a => (bt a).mono hsm)).2 i).abs_le

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

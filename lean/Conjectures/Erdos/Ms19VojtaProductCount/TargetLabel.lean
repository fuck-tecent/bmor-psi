import Conjectures.Erdos.Ms19VojtaProductCount.LabelBounds
import Mathlib.RingTheory.PrincipalIdealDomain
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities9

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Target Label

open OAI.Linear.TargetLabel

open OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma cancel_short {a b : ℤ} {r : ℝ} (ha : a ≠ 0) (h : Short r (a * b)) :
    Short r b := by
  refine le_trans ?_ h
  rw [norm_mul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs ha

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma bezout {I : Type} [Fintype I] {f : I → ℤ} {r : ℝ}
    {a : I} (ha : f a ≠ 0) (hr : 0 ≤ r) (hf : ∀ i, Short r (f i)) :
    ∃ t : I → ℤ, (∀ i, Short (Fintype.card I + (r + r) + 1 + 1) (t i)) ∧
      ∀ i, (∑ j, t j * f j) ∣ f i := by
  classical
  obtain ⟨g, hg⟩ := gcd_eq_sum_mul univ f
  have bs : Short r (univ.gcd f) := by
    obtain ⟨z, hz⟩ := gcd_dvd (f := f) (mem_univ a)
    apply cancel_short (right_ne_zero_of_mul (hz ▸ ha))
    rw [mul_comm, ← hz]
    exact hf _
  let u i := g i % f a
  have bu i : Short r (u i) := by
    refine le_trans ?_ (hf a)
    rw [Int.norm_eq_abs, Int.norm_eq_abs]
    have h : |u i| ≤ |f a| := by
      rw [abs_of_nonneg (Int.emod_nonneg _ ha), ← Int.natCast_natAbs]
      exact (Int.emod_lt _ ha).le
    exact_mod_cast h
  obtain ⟨c, hc⟩ : f a ∣ (∑ i, u i * f i) - univ.gcd f := by
    rw [hg, ← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [mul_comm (f i), ← sub_mul]
    exact dvd_mul_of_dvd_left Int.dvd_emod_sub_self _
  have hb : r ≤ Fintype.card I + (r + r) := by linarith only [hr]
  have bc : Short (Fintype.card I + (r + r) + 1) c := by
    apply cancel_short ha
    rw [← hc]
    exact (Short.sum (fun i => (bu i).mul (hf i))).sub (bs.mono hb)
  refine ⟨fun i => u i - if i = a then c else 0, fun i => ?_, fun i => ?_⟩
  · refine ((bu i).mono (hb.trans (le_add_of_nonneg_right zero_le_one))).sub ?_
    split
    · exact bc
    · rw [Short, norm_zero]
      positivity
  · simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [mul_comm c, ← hc, sub_sub_cancel]
    exact gcd_dvd (mem_univ _)

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}

variable (C) in

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
structure Target (H : ℝ) (u : LabelData I A) : Prop where
  valid : C.Valid u
  w : u.w = 1
  sx : ∀ i, Short H (u.x i)
  sy : ∀ a i, Short H (u.y a i)
  sz : Short (((C.m : ℝ)) ^ 20 * H) (C.z u.x)
  size : ∀ i, Short (((C.m : ℝ)) ^ 20 * H) (C.label u i)
  jac_ne : ∀ a, C.jac u.x a ≠ 0
  dvd : ∀ a, C.linear u ∣ C.j u.x a

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma exists_target (h : C.Bounds n H)
    (x : I → ℤ) (y : A → I → ℤ)
    (hx : ∀ i, Short H (x i)) (hy : ∀ a i, Short H (y a i))
    (hz : C.z x ≠ 0) (hj : ∀ a, C.jac x a ≠ 0)
    (hval : ∀ a i, eval x (C.N a i) = C.z x * y a i) :
    ∃ u, C.Target H u ∧ u.x = x ∧ u.y = y := by
  have hm : 1 ≤ ((C.m : ℝ)) := by linarith only [h.n0, h.n_le]
  have h0 : 0 ≤ H := zero_le_one.trans h.one
  have grow (k : ℕ) : H ≤ ((C.m : ℝ)) ^ k * H := le_mul_of_one_le_left h0 (one_le_pow₀ hm)
  have sx i := (hx i).mono (grow 2)
  have jne : C.j x C.star ≠ 0 := pow_ne_zero _ (hj _)
  obtain ⟨t, st, hd⟩ := bezout jne (h0.trans (grow 10)) (h.short_j sx)
  have room :
      Fintype.card A + (((C.m : ℝ)) ^ 10 * H + ((C.m : ℝ)) ^ 10 * H) + 1 + 1 ≤ ((C.m : ℝ)) ^ 12 * H := by
    exact (let wLP0 : ℕ := (Fintype.card A); let wLP1 : ℝ := wLP0.cast; let wLP2 : ℕ := C.m; let wLP3 : ℝ := wLP2.cast; let wLP4 : ℝ := (wLP3 ^ 10); let wLP5 : ℝ := (wLP4 * H); let wLP6 : ℝ := (wLP5 + wLP5); let wLP7 : ℝ := (wLP1 + wLP6); let wLP8 : ℝ := (wLP7 + 1); let wLP9 : ℝ := (wLP8 + 1); let wLP10 : ℝ := (wLP3 ^ 12); let wLP11 : ℝ := (wLP10 * H); (@Classical.byContradiction (wLP9 ≤ wLP11) (fun (hLP12 : (¬wLP9 ≤ wLP11)) => let vLP13 := @Rules.L true (2); let vLP14 := @Rules.Scale.K true 5 1; let vLP15 := @Rules.L true wLP10; let vLP16 := @Rules.L true wLP3; let vLP17 := @Rules.L true wLP4; let vLP18 := @Rules.L true (10); let vLP19 := @Rules.Scale.K true 10 1; let vLP20 := @Rules.Scale.K true 2 1; let vLP21 := @Rules.L true n; let vLP22 := @Rules.L true wLP11; let vLP23 := @Rules.L true H; let vLP24 := @Rules.L true wLP5; let vLP25 := @Rules.Scale.linear vLP13 (1) false 1 0 Rules.Scale.logTwo; let vLP26 := @Rules.Scale.nat 10; let vLP27 := @Rules.Scale.liftUnit true (10) false 10 1 vLP26; let vLP28 := @Rules.Scale.Kproduct true 10 1 2 5 (Eq.refl true) (Eq.refl true); let vLP29 := @Rules.Scale.K2 true; have lLP30 := linearBound10526659750913806611 Rules.one_rule (@Rules.Scale.linear (10) (1) false 10 0 vLP26); let vLP31 := @liftLe true (10) n h.n0 lLP30; let vLP32 := @chainSW (0 : ℝ) (10) n lLP30 h.n0; let vLP33 := @liftLe true n wLP3 (Bounds.n_le h) vLP32; let vLP34 := @chainSW (0 : ℝ) n wLP3 vLP32 (Bounds.n_le h); let vLP35 := @chainSW (0 : ℝ) (1) H Rules.one_rule h.one; let vLP36 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP10 H).1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP3 (12) (Eq.refl true)).2.1) vLP34) vLP35; let vLP37 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP10 H).2.2.2.2.2.2.2.2.2.2.1) vLP36; let vLP38 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 H).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 H).1) (((Transcendence.Arith.Scl.Rules.npowLit true wLP3 (10) (Eq.refl true)).2.1) vLP34) vLP35); let vLP39 := @Asym.realNLe wLP9 wLP11 hLP12; let vLP40 := @Rules.add_rule wLP8 (1); let vLP41 := @Rules.add_rule wLP7 (1); let vLP42 := @Rules.add_rule wLP1 wLP6; let vLP43 := @Rules.add_rule wLP5 wLP5; let vLP44 := @Rules.L true (1); let vLP45 := @Rules.log_one_rule true; let vLP46 := @RealTerm.eqGe vLP13 (1) vLP25; let vLP47 := @RealTerm.eqGe vLP20 vLP13 vLP29; have lLP48 := linearBound15981870790374341977 vLP14 vLP13 vLP46 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP49 := linearBound2212053468682306190 vLP19 vLP20 vLP14 (@chainWW (1) vLP13 vLP20 vLP46 vLP47) lLP48 vLP28; have lLP50 := linearBound12475805182400746482 vLP18 vLP19 lLP49 vLP27; have lLP51 := linearBound9586989739649239114 vLP21 vLP18 lLP50 vLP31; have lLP52 := linearBound9586989739649239114 vLP16 vLP21 lLP51 vLP33; have lLP53 := linearBound5761682063435000518 vLP15 vLP16 lLP52 ((Transcendence.Arith.Scl.Rules.npowLit true wLP3 (12) (Eq.refl true)).2.2.1); let vLP54 := @liftLe true (1) H h.one Rules.one_rule; let vLP55 := @chainWW (0 : ℝ) vLP44 vLP23 (@RealTerm.eqGe vLP44 (0 : ℝ) vLP45) vLP54; have lLP56 := linearBound8053415367637744021 vLP22 vLP15 vLP23 lLP53 vLP55 vLP37; have lLP57 := linearBound4789879772875118382 vLP44 vLP13 vLP22 (@RealTerm.eqLe vLP44 (0 : ℝ) vLP45) (@RealTerm.eqLe vLP13 (1) vLP25) lLP56 Rules.one_rule; let vLP58 := @Rules.L true wLP8; let vLP59 := @Rules.L true wLP1; let vLP60 := @RealTerm.weaken (0 : ℝ) H vLP35; let vLP61 := ((Transcendence.Arith.Scl.Rules.mul_rules true wLP4 H).2.2.2.2.1) ((Transcendence.Arith.Scl.Rules.powEvenRules wLP3 (10) (Transcendence.Arith.Scl.Rules.powEven 5)).1) vLP60; have lLP62 := linearBound10632785964531983324 wLP6 wLP5 vLP61 vLP61 vLP43; have lLP63 := linearBound5940952022364924592 wLP7 wLP1 wLP6 ((Transcendence.Arith.Scl.Rules.nat_rules wLP0).1) lLP62 vLP42; have lLP64 := linearBound2888992029279486161 wLP8 wLP7 lLP63 Rules.one_rule vLP41; let vLP65 := @Rules.L true wLP9; have lLP66 := linearBound15934650917845288887 vLP17 vLP16 lLP52 ((Transcendence.Arith.Scl.Rules.npowLit true wLP3 (10) (Eq.refl true)).2.2.1); have lLP67 := linearBound15085509548377887011 vLP24 vLP17 vLP23 lLP66 vLP55 vLP38; have lLP68 := linearBound7990123377106370072 wLP5 vLP24 lLP67 (((Transcendence.Arith.Scl.Rules.log_rules true wLP5).2.1) vLP61); have lLP69 := linearBound14751991621444992099 wLP6 wLP5 lLP68 lLP68 vLP43; have lLP70 := linearBound3331583171716466084 wLP7 wLP1 wLP6 ((Transcendence.Arith.Scl.Rules.nat_rules wLP0).1) lLP69 vLP42; have lLP71 := linearBound10384500757345793389 wLP8 wLP7 lLP70 vLP41; have lLP72 := linearBound14078475535171356808 wLP8 lLP71 Rules.one_rule; have lLP73 := linearBound1067645308095894131 wLP9 wLP8 vLP40 lLP72; let vLP74 := @chainSW (0 : ℝ) (1) vLP13 Rules.one_rule vLP46; have lLP75 := linearBound1654644151487068079 vLP14 vLP13 vLP74 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1); have lLP76 := linearBound8539607686308133905 vLP19 vLP20 vLP14 (@chainSW (0 : ℝ) vLP13 vLP20 vLP74 vLP47) (@RealTerm.weaken (0 : ℝ) vLP14 lLP75) vLP28; have lLP77 := linearBound10096361210649302119 vLP59 vLP13 vLP58 vLP14 vLP44 vLP15 vLP16 vLP18 vLP19 vLP20 vLP21 vLP23 vLP22 vLP65 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule vLP45 vLP25 ((Transcendence.Arith.Scl.Rules.npowLit true wLP3 (12) (Eq.refl true)).2.2.1) vLP27 vLP28 vLP29 vLP31 vLP54 vLP33 (@liftLt true wLP11 wLP9 vLP39 vLP36) vLP37 (@Rules.compareLe true false false 0 1 wLP9 wLP8 (@chainWS (0 : ℝ) wLP11 wLP9 (((Transcendence.Arith.Scl.Rules.mul_rules true wLP10 H).2.2.2.2.1) ((Transcendence.Arith.Scl.Rules.powEvenRules wLP3 (12) (Transcendence.Arith.Scl.Rules.powEven 6)).1) vLP60) vLP39) lLP73) (@Rules.weak_le true wLP1 n h.ca ((Transcendence.Arith.Scl.Rules.nat_rules wLP0).1) (@RealTerm.weaken (0 : ℝ) vLP21 (@chainSW (0 : ℝ) vLP18 vLP21 (@chainSW (0 : ℝ) vLP19 vLP18 lLP76 (@RealTerm.eqGe vLP18 vLP19 vLP27)) vLP31))); have lLP78 := linearBound10058529371977799 wLP11 wLP5 wLP9 wLP8 wLP7 wLP1 wLP6 vLP39 Rules.one_rule vLP40 vLP41 vLP42 vLP43 (@RealTerm.notLe wLP11 (549755813888 * (1)) (@revLe (@RealTerm.le wLP11 (549755813888 * (1))) vLP22 (vLP44 + (39 * vLP13)) (@Rules.compareLe true false false 0 39 wLP11 (1) vLP36) lLP57)) (@RealTerm.notLe wLP8 (4 * wLP1) (@revLe (@RealTerm.le wLP8 (4 * wLP1)) vLP58 (vLP59 + (2 * vLP13)) (@Rules.compareLe true false false 0 2 wLP8 wLP1 lLP64) lLP77)); have lLP79 := linearBound15100691977245833960 vLP13 vLP14 vLP15 vLP16 vLP17 vLP18 vLP19 vLP20 vLP21 vLP22 vLP23 vLP24 ((Transcendence.Arith.Scl.Rules.Scale.enclose true 5 256 594 595 (Eq.refl true) (Eq.refl true)).1) Rules.one_rule vLP25 ((Transcendence.Arith.Scl.Rules.npowLit true wLP3 (12) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit true wLP3 (10) (Eq.refl true)).2.2.1) vLP27 vLP28 vLP29 vLP31 vLP33 vLP37 vLP38 (@Rules.compareLe true false false 0 3 wLP11 wLP5 vLP36 lLP78); lLP79)))
  let u : LabelData I A := ⟨x, 1, y, t⟩
  have valid : C.Valid u := ⟨hz, fun a i => (mul_one _).trans (hval a i)⟩
  have sw : Short (((C.m : ℝ)) ^ 12 * H) u.w := by
    change ‖(1 : ℤ)‖ ≤ _
    rw [norm_one]
    exact Real.one_le_exp (h0.trans (grow 12))
  obtain ⟨sz, size⟩ := h.short_label (u := u) sx sw
    (fun a i => (hy a i).mono (grow 12)) (fun a => (st a).mono room)
  exact ⟨u, ⟨valid, rfl, hx, hy, sz, size, hj, hd⟩, rfl, rfl⟩

namespace Target

variable {u : LabelData I A} (t : C.Target H u)
include t

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma j_ne (a : A) : C.j u.x a ≠ 0 := pow_ne_zero _ (t.jac_ne _)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma linear_ne : C.linear u ≠ 0 :=
  ne_zero_of_dvd_ne_zero (t.j_ne C.star) (t.dvd _)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma twist_ne : C.twist u.x ≠ 0 := pow_ne_zero _ t.valid.1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma d_ne : C.label u .d ≠ 0 := mul_ne_zero (t.j_ne _) t.twist_ne

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
lemma b_ne : C.label u .b ≠ 0 :=
  mul_ne_zero (mul_ne_zero t.linear_ne
    (mul_ne_zero (pow_ne_zero _ t.valid.1)
      (pow_ne_zero _ (t.w.trans_ne one_ne_zero)))) (t.j_ne _)

end Target

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

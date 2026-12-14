import Mathlib.Data.Int.ModEq
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Erdos.Ms19VojtaProductCount.CongruentLabels
import Conjectures.Erdos.Ms19VojtaProductCount.TaylorProbes
import Conjectures.Erdos.Ms19VojtaProductCount.ProbeBounds
import Conjectures.Erdos.Ms19VojtaProductCount.Rules
import Conjectures.Erdos.Ms19VojtaProductCount.LinearInequalities1

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Taylor Translation

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {D J b : ℕ} {ℓ : ℤ}

private lemma drop_coeff {a : σ → ℤ} (ha : ∀ i, ℓ ∣ a i) (k n : σ →₀ ℕ) (c : ℤ)
    (hk : k.degree + b ≤ n.degree) :
    ℓ ^ b ∣ coeff k (translate a (monomial n c)) := by
  have hn : b ≤ (n - k).degree := by
    have := Finsupp.degree_mono (le_tsub_add : n ≤ n - k + k)
    rw [map_add] at this
    omega
  rw [coeff_translate_monomial]
  refine dvd_mul_of_dvd_right ((pow_dvd_pow ℓ hn).trans ?_) _
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (ha i) _

variable [Finite σ]

theorem shift_matrix (h : D + b ≤ J) (hℓ : 0 < ℓ)
    {a : σ → ℤ} (ha : ∀ i, ℓ ∣ a i) :
    ∃ M : Matrix (Mon σ J) (Mon σ D) ℤ, (∀ j k, |M j k| ≤ ℓ ^ b) ∧
      ∀ (p : MvPolynomial σ ℤ) k,
        ∑ j, coeff j.val p * M j k ≡ coeff k.val (translate a p) [ZMOD ℓ ^ b] := by
  let M : Matrix (Mon σ J) (Mon σ D) ℤ :=
    .of fun j k ↦ coeff k.val (translate a (monomial j.val 1)) % (ℓ ^ b)
  refine ⟨M, ?_, ?_⟩
  · intro j k
    have hpos : 0 < ℓ ^ b := Int.pow_pos hℓ
    simp only [M, Matrix.of_apply]
    rw [abs_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    exact (Int.emod_lt_of_pos _ hpos).le
  intro p k
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coeff_add_apply, add_mul, Finset.sum_add_distrib, map_add]
    exact hp.add hq
  | monomial n c =>
    classical
    by_cases hn : n.degree ≤ J
    · let j : Mon σ J := ⟨n, hn⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · have e : coeff k.val (translate a (monomial n c)) =
            c * coeff k.val (translate a (monomial n 1)) := by
          rw [coeff_translate_monomial, coeff_translate_monomial, mul_one, ← mul_assoc,
            mul_comm c]
        rw [coeff_monomial_apply, ite_eq_left rfl, e]
        exact (Int.mod_modEq _ _).mul_left _
      · intro x _ hx
        have hne : n ≠ x.val := Ne.symm (fun he ↦ hx (Mon.ext he))
        rw [coeff_monomial_apply, ite_eq_right hne, zero_mul]
    · rw [Finset.sum_eq_zero]
      · exact (Int.modEq_zero_iff_dvd.mpr (drop_coeff ha _ _ _
          (((Nat.add_le_add_right k.le b).trans h).trans (le_of_not_ge hn)))).symm
      · intro x _
        have hne : n ≠ x.val := fun he ↦ hn (he ▸ x.le)
        rw [coeff_monomial_apply, ite_eq_right hne, zero_mul]

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

end

-- Probe Congruences

section

open OAI.Linear.ProbeCongruences

open OAI.NumberTheory.Transcendence.Arith.Scl

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable {g : JetAgreement} (v : g.Labels) (T : ℕ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma prec_le : (v.params.prec T : ℝ) ≤ exp (-10 * g.size) * T :=
  Nat.floor_le (by positivity)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma room : g.shallow T + v.params.prec T ≤ g.depth T := by
  have := g.rho_pos
  apply Nat.le_floor
  rw [Nat.cast_add]
  refine (add_le_add (Nat.floor_le (by positivity)) (v.prec_le T)).trans ?_
  rw [two_mul, add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold OAI.NumberTheory.ABC.Scale.rho
  rw [g.scale_S]
  exact (let wLP0 : ℝ := (-10); let wLP1 : ℝ := g.size; let wLP2 : ℝ := (wLP0 * wLP1); let wLP3 : ℝ := (exp wLP2); let wLP4 : ℝ := g.C; let wLP5 : ℝ := (wLP4 ^ 4); let wLP6 : ℝ := (wLP5 ^ 3); let wLP7 : ℝ := (1 / wLP6); (@Classical.byContradiction (wLP3 ≤ wLP7) (fun (hLP8 : (¬wLP3 ≤ wLP7)) => let vLP9 := @Rules.L false wLP4; let wLP10 : ℝ := (10 ^ 10); let wLP11 : ℝ := wLP6⁻¹; let wLP12 : ℝ := (1 * wLP11); let vLP13 := @Rules.L false wLP12; let vLP14 := @Rules.L false wLP11; let vLP15 := @Rules.L false wLP3; let vLP16 := @Rules.L false wLP6; let vLP17 := @Rules.L false wLP5; let vLP18 := @Rules.Scale.nat 10; let vLP19 := @Rules.Scale.linear wLP10 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP18); have lLP20 := linearBound65085994082540919 wLP10 Rules.one_rule vLP19; let vLP21 := @chainSW (0 : ℝ) wLP10 wLP4 lLP20 g.hC; let wLP22 : ℝ := g.K; let vLP23 := @Rules.Scale.linear wLP12 wLP11 false 1 0 (@Rules.Scale.left (1) wLP11 false 1 1 Rules.Scale.one); have lLP24 := linearBound8688056978579632457 vLP9 wLP4 wLP10 wLP1 vLP13 vLP14 vLP15 wLP2 vLP16 vLP17 (((Transcendence.Arith.Scl.Rules.log_rules false wLP4).2.1) (@RealTerm.weaken (0 : ℝ) wLP4 vLP21)) Rules.one_rule g.hC (LE.le.trans (CK_order g) (K_size g)) vLP19 (@Rules.compareEq false wLP12 wLP11 vLP23) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) ((Transcendence.Arith.Scl.Rules.inv_rules false wLP6).1) (@Rules.Scale.linear wLP2 wLP1 true 10 0 (@Rules.Scale.left wLP0 wLP1 true 10 1 (@Rules.Scale.negate (10) false 10 1 vLP18))) ((Transcendence.Arith.Scl.Rules.npowLit false wLP5 (3) (Eq.refl true)).2.2.1) ((Transcendence.Arith.Scl.Rules.npowLit false wLP4 (4) (Eq.refl true)).2.2.1) (@liftLt false wLP12 wLP3 (@Asym.realNLe wLP3 wLP7 hLP8) (@chainSW (0 : ℝ) wLP11 wLP12 (((Transcendence.Arith.Scl.Rules.inv_rules false wLP6).2.1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP5 (3) (Eq.refl true)).2.1) (((Transcendence.Arith.Scl.Rules.npowLit false wLP4 (4) (Eq.refl true)).2.1) vLP21))) (@RealTerm.eqGe wLP12 wLP11 vLP23))); lLP24)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma mixed_tiny (hT : 0 < T) {i} (hi : i ≠ v.star)
    (M : Matrix (g.Deep T) (g.Col T) ℤ)
    (hM : ∀ j k, |M j k| ≤ (v.prime i : ℤ) ^ v.params.prec T)
    (a : Bool) (b : g.Row T) (c : g.Col T) :
    |((g.full T (v.z i) a * M) b c : ℝ)| ≤ exp (exp (-160 * g.size) * T * g.height) := by
  have hp : (0 : ℝ) < v.prime i := Nat.cast_pos.mpr (v.prime_prime i).pos
  have hb (j) : ‖M j c‖ ≤ exp (v.params.prec T * log (v.prime i)) := by
    rw [Int.norm_eq_abs, Real.exp_nat_mul, Real.exp_log hp]
    exact_mod_cast hM j c
  rw [← Int.norm_eq_abs, Matrix.mul_apply]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ ↦
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _))).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (g.tiny T hT (v.tiny i hi) a b)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  exact (let wLP0 : ℝ := (-300); let wLP1 : ℝ := g.size; let wLP2 : ℝ := (wLP0 * wLP1); let wLP3 : ℝ := (exp wLP2); let wLP4 : ℝ := T.cast; let wLP5 : ℝ := (wLP3 * wLP4); let wLP6 : ℝ := g.height; let wLP7 : ℝ := (wLP5 * wLP6); let wLP8 : ℕ := (v.params.prec T); let wLP9 : ℝ := wLP8.cast; let wLP10 : ℕ := g.scale.N; let wLP11 : ℕ := (v.prime i); let wLP12 : ℝ := wLP11.cast; let wLP13 : ℝ := (log wLP12); let wLP14 : ℝ := (wLP9 * wLP13); let wLP15 : ℝ := (wLP7 + wLP14); let wLP16 : ℝ := (-160); let wLP17 : ℝ := (wLP16 * wLP1); let wLP18 : ℝ := (exp wLP17); let wLP19 : ℝ := (wLP18 * wLP4); let wLP20 : ℝ := (wLP19 * wLP6); (@Classical.byContradiction (wLP15 ≤ wLP20) (fun (hLP21 : (¬wLP15 ≤ wLP20)) => let wLP22 : ℝ := (10 ^ 10); let wLP23 : ℝ := (-10); let wLP24 : ℝ := (wLP23 * wLP1); let wLP25 : ℝ := (exp wLP24); let vLP26 := @Rules.L false wLP25; let wLP27 : ℝ := (-399); let wLP28 : ℝ := (wLP27 * wLP1); let wLP29 : ℝ := (exp wLP28); let vLP30 := @Rules.L false wLP29; let vLP31 := @Rules.L false wLP3; let wLP32 : ℝ := (wLP25 * wLP4); let vLP33 := @Rules.L false wLP32; let vLP34 := @Rules.L false wLP4; let wLP35 : ℝ := (wLP29 * wLP6); let vLP36 := @Rules.L false wLP35; let vLP37 := @Rules.L false wLP6; let vLP38 := @Rules.L false wLP5; let vLP39 := @Rules.L false wLP7; let vLP40 := @Rules.L false wLP9; let vLP41 := @Rules.L false wLP12; let vLP42 := @Rules.L false vLP41; let vLP43 := @Rules.L false wLP14; let vLP44 := @Rules.Scale.nat 10; let vLP45 := @Rules.Scale.linear wLP22 (1) false 10000000000 0 (@Rules.Scale.pow (10) (10) 10 1 vLP44); let vLP46 := @Rules.Scale.linear wLP2 wLP1 true 300 0 (@Rules.Scale.left wLP0 wLP1 true 300 1 (@Rules.Scale.negate (300) false 300 1 (@Rules.Scale.nat 300))); let wLP47 : ℝ := (Nat.cast (0)); let vLP48 := @chainWS (0 : ℝ) wLP47 wLP4 (@RealTerm.eqGe wLP47 (0 : ℝ) (@Rules.Scale.zeroLinear wLP47 (1) false 1 (@Rules.Scale.nat (0)))) ((Transcendence.Arith.Scl.Asym.natLt (0) T hT).1); let vLP49 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).1) vLP48; let vLP50 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP3 wLP4).2.2.2.2.2.2.2.2.2.2.1) vLP49; let vLP51 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP5 wLP6).1) vLP49 (height_pos g); let vLP52 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP5 wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP51; let vLP53 := @RealTerm.le wLP9 (0 : ℝ); let vLP54 := @Rules.L false wLP20; let vLP55 := @Rules.L false (2); let vLP56 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP18 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP17).1) vLP48; let vLP57 := ((Transcendence.Arith.Scl.Rules.mul_rules false wLP19 wLP6).1) vLP56 (height_pos g); let vLP58 := @Rules.L false wLP18; let vLP59 := @Rules.L false wLP19; have lLP60 := linearBound8349155967445358311 vLP39 vLP55 vLP54 wLP22 wLP1 vLP58 wLP17 vLP31 wLP2 vLP59 vLP34 vLP38 vLP37 Transcendence.Arith.Scl.Rules.log_two_false.2 Rules.one_rule (size_large g) vLP45 ((Transcendence.Arith.Scl.Rules.exp_false wLP17).2) (@Rules.Scale.linear wLP17 wLP1 true 160 0 (@Rules.Scale.left wLP16 wLP1 true 160 1 (@Rules.Scale.negate (160) false 160 1 (@Rules.Scale.nat 160)))) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) vLP46 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP18 wLP4).2.2.2.2.2.2.2.2.2.2.1) vLP56) vLP50 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP19 wLP6).2.2.2.2.2.2.2.2.2.2.1) vLP57) vLP52; have lLP61 := linearBound15827604728556150645 wLP14 wLP20 wLP15 wLP7 (@Asym.realNLe wLP15 wLP20 hLP21) (@Rules.add_rule wLP7 wLP14) vLP51 (@RealTerm.notLe wLP20 (2 * wLP7) (@revLe (@RealTerm.le wLP20 (2 * wLP7)) vLP54 (vLP39 + (1 * vLP55)) (@Rules.compareLe false false false 0 1 wLP20 wLP7 vLP57) lLP60)); let vLP62 := @RealTerm.notLe vLP41 (0 : ℝ) (@revLe (@RealTerm.le vLP41 (0 : ℝ)) wLP14 (0 : ℝ) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP9 wLP13).2.2.2.2.2.1 (Transcendence.Arith.Scl.Rules.nat_rules wLP8).1) lLP61); have lLP63 := linearBound10739014881725710331 wLP7 wLP14 wLP20 wLP15 (@Asym.realNLe wLP15 wLP20 hLP21) (@Rules.add_rule wLP7 wLP14) (@RealTerm.notLe wLP20 (2 * wLP7) (@revLe (@RealTerm.le wLP20 (2 * wLP7)) vLP54 (vLP39 + (1 * vLP55)) (@Rules.compareLe false false false 0 1 wLP20 wLP7 vLP57) lLP60)); have lLP64 := linearBound3711739578792812528 wLP22 wLP1 vLP26 wLP24 vLP30 wLP28 vLP31 wLP2 vLP33 vLP34 vLP36 vLP37 vLP38 vLP39 vLP40 vLP42 vLP43 (size_large g) Rules.one_rule vLP45 ((Transcendence.Arith.Scl.Rules.exp_false wLP24).2) ((Transcendence.Arith.Scl.Rules.exp_false wLP28).2) (@Rules.Scale.linear wLP24 wLP1 true 10 0 (@Rules.Scale.left wLP23 wLP1 true 10 1 (@Rules.Scale.negate (10) false 10 1 vLP44))) (@Rules.Scale.linear wLP28 wLP1 true 399 0 (@Rules.Scale.left wLP27 wLP1 true 399 1 (@Rules.Scale.negate (399) false 399 1 (@Rules.Scale.nat 399)))) ((Transcendence.Arith.Scl.Rules.exp_false wLP2).2) vLP46 (((Transcendence.Arith.Scl.Rules.mul_rules false wLP25 wLP4).2.2.2.2.2.2.2.2.2.2.1) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP25 wLP4).1) ((Transcendence.Arith.Scl.Rules.exp_false wLP24).1) vLP48)) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP29 wLP6).2.2.2.2.2.2.2.2.2.2.1 ((Transcendence.Arith.Scl.Rules.mul_rules false wLP29 wLP6).1 (Transcendence.Arith.Scl.Rules.exp_false wLP28).1 (height_pos g))) vLP50 vLP52 (@liftLe false wLP9 wLP32 (prec_le v T) (@RealTerm.notLe wLP9 (0 : ℝ) (@revLe vLP53 wLP14 (0 : ℝ) (@skipGuard vLP53 (@RealTerm.le (0 : ℝ) vLP41) (@RealTerm.le wLP14 (0 : ℝ)) ((Transcendence.Arith.Scl.Rules.mul_rules false wLP9 wLP13).2.2.2.2.2.2.1) (@RealTerm.weaken (0 : ℝ) vLP41 vLP62)) lLP61))) (@liftLe false vLP41 wLP35 (v.prime_hi i) vLP62) (((Transcendence.Arith.Scl.Rules.mul_rules false wLP9 wLP13).2.2.2.2.2.2.2.2.2.2.1) lLP61) (@Rules.compareLe false false false 0 0 wLP7 wLP14 vLP51 lLP63); lLP64)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem simulate (hT : 0 < T) {i} (hi : i ≠ v.star) :
    ∃ M : Matrix (g.Deep T) (g.Col T) ℤ,
      (∀ a b c, |((g.full T (v.z i) a * M) b c : ℝ)| ≤
        exp (exp (-160 * g.size) * T * g.height)) ∧
      ∀ a b c, (g.full T (v.z i) a * M) b c ≡
        g.full T g.z₀ a b (g.inc T c) [ZMOD (v.prime i : ℤ) ^ v.params.prec T] := by
  have ha (t) : (v.prime i : ℤ) ∣ (g.z₀ - v.z i) t := by
    rw [Pi.sub_apply, dvd_sub_comm]
    exact (dvd_pow_self _ (NeZero.ne g.s)).trans (v.sim i t)
  obtain ⟨M, hM, hp⟩ := Probe.shift_matrix (v.room T)
    (Nat.cast_pos.mpr (v.prime_prime i).pos) ha
  refine ⟨M, v.mixed_tiny T hT hi M hM, fun a b c ↦ ?_⟩
  by_cases h : b.1 = a
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_left h]
    refine (hp _ _).trans ?_
    rw [translate_translate, sub_add_cancel]
    rfl
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_right h, zero_mul,
      Finset.sum_const_zero]
    rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

end

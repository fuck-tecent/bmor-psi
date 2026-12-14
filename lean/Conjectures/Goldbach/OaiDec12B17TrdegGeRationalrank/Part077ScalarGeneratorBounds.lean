import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part019Evaluation
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part026PowerBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part052HeightBudget
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part065ScalarGenerators

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScaleMargins
section

/-!
# Margins for scalar height estimates

Compare interpolation decay and polynomial coefficient growth with the available height
margin at the chosen scale.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScaleMargins
open Calibration Filter Real

structure Margins (n : ℕ) (k a S T W : ℝ) (arc : Bool) (γ : ℝ) : Prop where
  Slo : 1 ≤ S
  Shi : S ≤ k
  Tlo : 1 ≤ T
  Thi : T ≤ k
  pay : cap k a * γ ≤ 1/2
  arcDeep : arc = true → 10 ≤ γ * T
  charge : ∀ m : ThetaLimit n →₀ ℕ, Fits arc k a m → 0 < m .u → ∀ q,
    (∑ r, k ^ premium a r * m r) + W + m q ≤ γ * S * m .u

variable {I : Type} (C : GrowthScale I)

lemma premium_le (i : I) {n : ℕ} (q : ThetaLimit n) :
    C.k i ^ premium C.a q ≤ C.k i := by
  apply (C.kpow_mono i (e := 1) _).trans (rpow_one _).le
  cases q <;> simp only [premium] <;> linarith [C.a_pos, C.a_lt]

private def freq (arc : Bool) (a : ℝ) : ℝ :=
  if arc then 1 - a/3 else 28*a

private lemma mix (i : I) (arc : Bool) {n : ℕ} (q : ThetaLimit n) :
    C.k i ^ premium C.a q * band arc (C.k i) C.a q ≤ C.k i ^ freq arc C.a := by
  rw [band]
  split_ifs with hc he hj
  · subst q
    subst arc
    rw [premium, ← rpow_add (C.k_pos i)]
    exact C.kpow_mono i (by simp only [freq, ↓reduceIte]; linarith [C.a_pos])
  · rw [mul_zero]
    exact (C.kpow_pos ..).le
  · have bp : premium C.a q ≤ 8 * C.a := by
      cases q with
      | c => contradiction
      | _ => simp only [premium]; linarith [C.a_pos]
    rw [← rpow_add (C.k_pos i)]
    apply C.kpow_mono
    unfold freq
    split <;> linarith [C.a_lt]
  · have : premium C.a q = 0 := by
      have : q ≠ .j := fun h => hj (Or.inl h)
      cases q <;> first | rfl | contradiction
    have ha : arc = true := Bool.eq_true_of_not_eq_false (fun h => hj (Or.inr h))
    simp [this, ha, freq]

private lemma ratio (i : I) {n : ℕ} {arc : Bool}
    (m : ThetaLimit n →₀ ℕ) (fits : Fits arc (C.k i) C.a m)
    (q : ThetaLimit n) :
    (∑ r, C.k i ^ premium C.a r * m r) + (m q : ℝ) ≤
      (Fintype.card (ThetaLimit n) + 1) * C.k i ^ freq arc C.a * m .u := by
  have price r : C.k i ^ premium C.a r * m r ≤ C.k i ^ freq arc C.a * m .u := by
    apply (mul_le_mul_of_nonneg_left (fits r) (C.kpow_pos ..).le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mix ..) (Nat.cast_nonneg _)
  have p : 1 ≤ C.k i ^ premium C.a q := one_le_rpow (C.one_lt_k _).le (by
    cases q <;> simp only [premium] <;> linarith [C.a_pos, C.a_lt])
  rw [mul_assoc, add_mul, one_mul]
  exact add_le_add (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => price r))
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) p).trans (price q))

lemma gap {s : ℝ} (hs : s ∈ C.interval) (n : ℕ) (W : ℝ) (hw : 0 ≤ W)
    (T : ℝ) (ht : 0 < T) (arc : Bool) :
    ∀ᶠ i in C.U,
      Margins n (C.k i) C.a (C.k i ^ s) (T * C.k i ^ C.a) W arc
        (C.k i ^ (if arc then -C.a/1000 else -1 + 60*C.a)) := by
  let e := if arc then -C.a/1000 else -1 + 60*C.a
  let f := freq arc C.a
  let c : ℝ := Fintype.card (ThetaLimit n) + 1
  have hs' : 1 - C.a/4 ≤ s := hs.1
  have hs'' : s ≤ 1 - C.a/8 := hs.2
  have ap := C.a_pos
  have al := C.a_lt
  have fp : 0 ≤ f := by unfold f freq; split <;> linarith
  have fe : f < e + s := by unfold f e freq; split <;> linarith
  have te : C.HasPowerOrder (fun i => T * C.k i ^ C.a) C.a := by
    simpa using ((C.hasPowerOrder_const ht).mul (C.rpow_hasPowerOrder C.a))
  filter_upwards [
    (C.rate_const 1 le_rfl).vs te.hi ap,
    te.rate.vs C.height_hasPowerOrder.hi (by linarith),
    ((C.kpow_rate (C.a/10000)).mul (C.kpow_rate e)).vs
      (C.hasPowerOrder_const (by norm_num : (0:ℝ) < 1/2)).hi (by unfold e; split <;> linarith),
    (C.rate_const 10 le_rfl).vs ((C.rpow_powerLowerBound (-C.a/1000)).mul te.hi) (by linarith),
    (((C.kpow_rate f).const_mul c).add_const W fp).vs ((C.rpow_powerLowerBound e).mul (C.rpow_powerLowerBound s)) fe]
    with i hT ht' hp ha hb
  exact ⟨one_le_rpow (C.one_lt_k _).le (by linarith),
    (C.kpow_mono i (by linarith)).trans (rpow_one _).le,
    hT.le, ht'.le, hp.le, fun h => by rw [ite_eq_left h]; exact ha.le,
    fun m fits pos q => by
      apply le_trans _ (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _))
      rw [add_right_comm, add_mul]
      exact add_le_add (ratio C i m fits q)
        (le_mul_of_one_le_right hw (by exact_mod_cast pos))⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScaleMargins

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.ScalarGeneratorBounds
section

/-!
# Local bounds for the scalar generators

Estimate signed powers of coordinate roots, using the binomial series on the arc and
ultrametric estimates at the finite place.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
open Calibration MetricComparison PolyAction OAI.NumberTheory.Transcendence.Schanuel.Places Filter Real

namespace ScaleMargins

private lemma letter {m : HeightBudget} {f : Shot → ℂ} {wt P Q : ℝ}
    (hw : 0 ≤ wt) (k : Key) (j : ℤ)
    (hz : ∀ S, m.good S → ∀ z : Key → ℂˣ, (z .u : ℂ) = S.u → (z .t : ℂ) = S.y → z k = f S)
    (hy : ∀ v r b, m.env v r b → 0 ≤ m.globalBound r b P Q wt)
    (hr : ∀ S, m.good S → S.v.abv (f S ^ j) ≤ exp (m.localBound S P Q wt)) :
    ScalarBound m (fun S => f S ^ j) wt P Q := by
  refine ScalarBound.atom hw (AddMonoidAlgebra.single (Pi.single k j) 1)
    (fun S g z u t => ?_) (fun v r b e z hv => ?_) hr
  · rw [Laurent.eval_single, map_one, one_mul, Laurent.powz_single,
      Units.val_zpow_eq_zpow_val, hz _ g z u t]
  · rw [Laurent.eval_single, map_one, one_mul, Laurent.abv_powz_one _ hv]
    exact one_le_exp (hy _ _ _ e)

private lemma log_zpow (v : Place) (x : ℂ) (j : ℤ) :
    v.log (x ^ j) = (j:ℝ) * v.log x := by
  simp only [Place.log, map_zpow₀, Real.log_zpow]

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I} {N : ℕ}

variable [NeZero N]
variable {W s : ℝ} {arc : Bool} (M : Marks A i N)

private lemma binomial (j : ℤ) (h : ℕ) :
    ScalarBound (heightBudget M arc s) (fun _ => (Ring.choose ((j:ℚ)/N) h : ℚ))
      0 (|(j:ℝ)| / N + 2*h) 0 := by
  refine ScalarBound.congr (ScalarBound.const ((Ring.choose ((j:ℚ)/N) h : ℚ)) ?_) (fun _ _ => map_ratCast ..)
  intro v r b e
  change Envelope A i N v r b at e
  rw [affineBudget, mul_zero, add_zero]
  have jp : 0 ≤ |(j:ℝ)| / N := by positivity
  cases v with
  | arch σ =>
    rw [Place.abv_arch, map_ratCast]
    exact (Radicals.norm_choose ..).trans (exp_le_exp.mpr
      ((show |(j:ℝ)| / N + h ≤ |(j:ℝ)| / N + 2*h by linarith).trans
        (le_mul_of_one_le_left (by positivity) e.a)))
  | fin v =>
    have hn : -log ((Place.fin v).abv N) ≤ r := (neg_le_abs _).trans e.logN
    apply (Radicals.finite_choose (v := (Place.fin v).abv) v.nonarch ..).trans
    exact exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) h), mul_nonneg e.nonneg jp])

private structure Rights (arc : Bool) (s : ℝ) (q : ThetaLimit n) (f : Shot → ℂ) : Prop where
  rough (j : ℤ) : ScalarBound (heightBudget M arc s) (fun S => f S ^ j) 0
    ((C.k i) * (|(j:ℝ)| / N + 10)) ((C.k i) * (|(j:ℝ)| / N + 10))
  forward (j : ℕ) : ScalarBound (heightBudget M arc s) (fun S => f S ^ j)
    0 ((C.k i) ^ premium (C.a) q * j / N + 10) 0

omit [NeZero N] in
private lemma one_rights (q : ThetaLimit n) : Rights M arc s q (fun _ => 1) := by
  have kp := C.k_pos i
  constructor
  · intro j
    simp only [one_zpow]
    exact ScalarBound.mono ScalarBound.one le_rfl (by positivity) (by positivity)
  · intro j
    simp only [one_pow]
    exact ScalarBound.mono ScalarBound.one le_rfl (by positivity) le_rfl

private lemma raw (q : ThetaLimit n) :
    Rights M arc s q (fun S => S.σ (M.r q)) := by
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have kp := C.k_pos i
  have pl : 0 ≤ (C.k i) ^ premium (C.a) q := by positivity
  have hx (v : Place) : v.log (M.r q) = v.log (A.raw i q) / N := by
    rw [← M.r_pow, Place.log_pow, mul_div_cancel_left₀ _ np.ne']
  constructor
  · intro j
    refine ScalarBound.congr (ScalarBound.const (M.r q ^ j) ?_) (fun _ _ => map_zpow₀ ..)
    intro v r b e
    change Envelope A i N v r b at e
    refine (v.abv_le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_zpow, hx, affineBudget_diag]
    have br := e.nonneg.trans e.le
    have bv : |v.log (A.raw i q)| ≤ b*(C.k i) :=
      (abs_le'.mpr ⟨(e.upper q).trans (mul_le_mul_of_nonneg_right e.le pl), e.lower q⟩).trans
        (mul_le_mul_of_nonneg_left (premium_le ..) br)
    apply (le_abs_self _).trans
    rw [abs_mul, abs_div, abs_of_pos np]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bv np.le)
      (abs_nonneg _)).trans
    linear_combination 10 * (mul_nonneg br kp.le)
  · intro j
    refine ScalarBound.congr (ScalarBound.const (M.r q ^ j) ?_) (fun _ _ => map_pow ..)
    intro v r b e
    change Envelope A i N v r b at e
    refine (v.abv_le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [Place.log_pow, hx, affineBudget, mul_zero, add_zero]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (e.upper q) np.le)
      (Nat.cast_nonneg _)).trans
    linear_combination 10 * e.nonneg

private structure RampRight (arc : Bool) (s D : ℝ) (q : ThetaLimit n) (f : Shot → ℂ)
    : Prop extends Rights M arc s q f where
  earns (j : ℕ) : ScalarBound (heightBudget M arc s) (fun S => f S ^ j)
    (D*j/N) (-(gamma (C.k i) (C.a) arc)*(D*j/N)) 0

private lemma letter_right (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) (q : ThetaLimit n) (z₀ : Key) (D : ℝ) (lo : 1 ≤ D) (hi : D ≤ (C.k i))
    (f : Shot → ℂ)
    (hz : ∀ S, ∀ z : Key → ℂˣ, (z .u : ℂ) = S.u → (z .t : ℂ) = S.y → z z₀ = f S)
    (rad : ∀ S, M.Good arc S s → S.v.abv (f S) = exp (-D / N / S.h (C.k i) (C.a))) :
    RampRight M arc s D q f := by
  have kp := C.k_pos i
  have dp := zero_lt_one.trans_le lo
  have cp : 1 ≤ cap (C.k i) (C.a) :=
    one_le_rpow (C.one_lt_k i).le (by linarith only [C.a_pos])
  have gp : 0 ≤ (gamma (C.k i) (C.a) arc) := (heightBudget M arc s).rate_nonneg
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have earns (j : ℕ) : ScalarBound (heightBudget M arc s) (fun S => f S ^ j)
      (D*j/N) (-(gamma (C.k i) (C.a) arc) * (D*j/N)) 0 := by
    let x := D*j/N
    have xp : 0 ≤ x := by unfold x; positivity
    simp only [← zpow_natCast]
    apply letter xp z₀ _ (fun S _ => hz S)
    · intro v r b _
      change 0 ≤ affineBudget r b (-(gamma (C.k i) (C.a) arc)*x) 0 + r * (gamma (C.k i) (C.a) arc) * x
      unfold affineBudget
      exact le_of_eq (by ring)
    · intro S g
      change _ ≤ exp (affineBudget (S.v.a * cap (C.k i) (C.a)) (cap (C.k i) (C.a)) (-(gamma (C.k i) (C.a) arc)*x) 0 - x / (2 * S.h (C.k i) (C.a)))
      rw [zpow_natCast, map_pow, rad _ g, ← exp_nat_mul, exp_le_exp, affineBudget, mul_zero, add_zero]
      have e : (j:ℝ) * (-D / (N:ℝ) / S.h (C.k i) (C.a)) = -(x / S.h (C.k i) (C.a)) := by unfold x; ring
      rw [e, mul_comm 2, ← div_div]
      have av : S.v.a = 0 ∨ S.v.a = 1 := by cases S.v <;> first | exact .inl rfl | exact .inr rfl
      rcases av with av | av
      · rw [av, zero_mul, zero_mul]
        linarith only [div_nonneg xp (S.h_pos kp (C.a)).le]
      · rw [av, one_mul, show S.h (C.k i) (C.a) = 1 by simp [Shot.h, av], div_one]
        linear_combination mul_le_mul_of_nonneg_right hg.pay xp
  refine ⟨⟨?_, ?_⟩, earns⟩
  · intro j
    let x := (C.k i) * (|(j:ℝ)| / N + 10)
    have xp : 0 ≤ x := by unfold x; positivity
    apply letter le_rfl z₀ _ (fun S _ => hz S)
    · intro v r b e
      change Envelope A i N v r b at e
      rw [HeightBudget.globalBound, affineBudget_diag, mul_zero, add_zero]
      exact mul_nonneg (e.nonneg.trans e.le) xp
    · intro S g
      have hp : 1 ≤ S.h (C.k i) (C.a) := by
        unfold Shot.h
        split
        · exact one_le_rpow (C.one_lt_k i).le C.a_pos.le
        · exact le_rfl
      refine (S.v.abv_le_exp_log _).trans (exp_le_exp.mpr ?_)
      rw [HeightBudget.localBound, affineBudget_diag, zero_div, sub_zero, log_zpow, Place.log, rad _ g, log_exp]
      apply le_trans _ (le_mul_of_one_le_left xp cp)
      calc
        _ = -(j:ℝ) * ((D / S.h (C.k i) (C.a)) / N) := by ring
        _ ≤ |(j:ℝ)| * ((C.k i)/N) := mul_le_mul (neg_le_abs _)
          (div_le_div_of_nonneg_right ((div_le_self dp.le hp).trans hi) np.le)
          (div_nonneg (div_nonneg dp.le (zero_le_one.trans hp)) np.le)
          (abs_nonneg _)
        _ ≤ x := by unfold x; linear_combination 10 * kp.le
  · intro j
    exact ScalarBound.mono (earns j) (by positivity)
      ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gp) (by positivity)).trans (by positivity))
      le_rfl

private lemma u_right (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) : RampRight M arc s ((C.k i) ^ s) .u (fun S => S.u) :=
  letter_right M hg _ .u _ hg.Slo hg.Shi _ (fun _ _ e _ => e) (fun _ g => g.radius_u)

private lemma y_right (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) : RampRight M arc s (-log ‖t‖ * (C.k i) ^ (C.a)) .t (fun S => S.y) := by
  refine letter_right M hg _ .t _ hg.Tlo hg.Thi _ (fun _ _ _ e => e) ?_
  intro S g
  rw [neg_mul, neg_neg]
  exact g.radius_y

private lemma rise (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) (ha : arc = true) (j : Coord n) :
    ScalarBound (heightBudget M arc s) (fun S => B.rise i N S j) 1 (-8) 0 := by
  have y : ScalarBound (heightBudget M arc s) (fun S => S.y ^ N) 1 (-10) 0 := by
    have e := (y_right M hg).earns N
    rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)), neg_mul (gamma (C.k i) (C.a) arc)] at e
    exact ScalarBound.mono e hg.Tlo (neg_le_neg (hg.arcDeep ha)) le_rfl
  have c (h : ℕ) : ScalarBound (heightBudget M arc s) (fun S => S.σ ((B.X i j).coeff h)) 0 h 0 := by
    apply ScalarBound.const
    intro v r b e
    change Envelope A i N v r b at e
    rw [affineBudget, mul_zero, add_zero, mul_comm]
    exact (v.abv_le_exp_log _).trans (exp_le_exp.mpr (e.coeff ..))
  let f (h : ℕ) (S : Shot) :=
    S.σ ((B.X i j).coeff (h+1)) * (S.y ^ N) ^ (h+1)
  have e (h : ℕ) : ScalarBound (heightBudget M arc s) (f h) 1 (-9-h) 0 :=
    ScalarBound.mono (ScalarBound.mul (c (h+1)) (ScalarBound.pow y (h+1)))
      (by push_cast; linarith) (by push_cast; linarith) (by simp)
  rw [show (-8:ℝ) = -9 + 1 by norm_num]
  apply ScalarBound.congr (ScalarBound.geom (n := (B.X i j).natDegree) (fun h _ => e h))
  intro S _
  rw [Base.rise, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ',
    B.coeff_zero, map_one, pow_zero, mul_one, add_sub_cancel_right]

private lemma arc_right (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) (ha : arc = true) (q : Coord n) :
    Rights M arc s (.x q) (fun S => M.root true S (.x q)) := by
  have e (j : ℤ) : ScalarBound (heightBudget M arc s) (fun S => M.root true S (.x q) ^ j)
      0 (|(j:ℝ)| / N + 2) 0 := by
    refine ScalarBound.geom_inf (f := fun h S =>
      ((Ring.choose ((j:ℚ)/N) h : ℚ) : ℂ) * B.rise i N S q ^ h) (fun h => ?_) ?_
    · exact ScalarBound.mono (ScalarBound.mul (binomial M j h) (ScalarBound.pow (rise M hg ha q) h))
        (by simp) (by linarith) (by simp)
    · intro S g
      change M.Good arc S s at g
      exact (g.branch q).eval j
  have kp := C.k_pos i
  constructor
  · intro j
    exact ScalarBound.mono (e j) le_rfl
      (le_trans (by linarith) (le_mul_of_one_le_left (by positivity) (C.one_lt_k i).le))
      (by positivity)
  · intro j
    have h := e j
    simp only [Int.cast_natCast, zpow_natCast, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)] at h
    simp only [premium, rpow_zero, one_mul]
    exact ScalarBound.mono h le_rfl (by linarith) le_rfl

private lemma rights (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) (q : ThetaLimit n) :
    Rights M arc s q (fun S => M.root arc S q) := by
  cases q with
  | u => exact (u_right M hg).toRights
  | t =>
    cases arc
    · exact raw M _
    exact (y_right M hg).toRights
  | x j =>
    cases arc
    · exact raw M _
    exact arc_right M hg rfl j
  | _ => exact raw M _

private lemma masked (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) (U) (q : ThetaLimit n) :
    Rights M arc s q (fun S => TorusPaths.maskOne U (M.root arc S) q) := by
  unfold TorusPaths.maskOne
  by_cases h : q ∈ U
  · simpa only [ite_eq_left h] using rights M hg q
  simpa only [ite_eq_right h] using (one_rights M q (arc := arc) (s := s))

private lemma supply (hg : (Margins n (C.k i) (C.a) ((C.k i) ^ s) (-log ‖t‖ * (C.k i) ^ (C.a)) W arc (gamma (C.k i) (C.a) arc))) :
    Kit M arc s W (Fintype.card (ThetaLimit n) * 10) := by
  refine ⟨fun U q j => (masked M hg U q).rough j, ?_, binomial M⟩
  intro U hu m fits pos q h
  let x (r : ThetaLimit n) (S : Shot) :=
    TorusPaths.maskOne U (M.root arc S) r ^ (m r * h)
  let ramp := (C.k i) ^ s * m .u * h / N
  let d (r : ThetaLimit n) := if r = .u then ramp else 0
  let price (r : ThetaLimit n) :=
    (C.k i) ^ premium (C.a) r * m r * (h / (N:ℝ)) + 10 - (gamma (C.k i) (C.a) arc) * d r
  have kp := C.k_pos i
  have bound (r) : ScalarBound (heightBudget M arc s) (x r) (d r) (price r) 0 := by
    unfold d price
    by_cases e : r = .u
    · subst r
      simp only [d, ↓reduceIte]
      have t := (u_right M hg).earns (m .u * h)
      rw [Nat.cast_mul, ← mul_assoc] at t
      apply ScalarBound.mono (ScalarBound.congr t (fun S _ => ?_)) le_rfl _ le_rfl
      · change -((gamma (C.k i) (C.a) arc)) * ramp ≤ _
        rw [neg_mul, sub_eq_add_neg]
        apply le_add_of_nonneg_left
        positivity
      · unfold x TorusPaths.maskOne
        rw [ite_eq_left hu]
        rfl
    simp only [d, ite_eq_right e, mul_zero, sub_zero]
    exact ScalarBound.mono ((masked M hg U r).forward _) le_rfl (by push_cast; exact le_of_eq (by ring)) le_rfl
  have dsum : ∑ r, d r = ramp := by simp [d]
  have prod := ScalarBound.prod (s := Finset.univ) (fun r _ => bound r)
  simp only [Finset.sum_const_zero] at prod
  refine ScalarBound.mono (ScalarBound.congr prod ?_) ?_ ?_ le_rfl
  · intro S _
    simp only [x, pow_mul, Finset.prod_pow, monoEval_prod]
  · rw [dsum]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le hg.Slo (by exact_mod_cast pos))) (Nat.cast_nonneg _)
  · simp only [price, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, dsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ramp]
    linear_combination mul_le_mul_of_nonneg_right (hg.charge m fits pos q)
      (by positivity : 0 ≤ h / (N:ℝ))

end ScaleMargins

theorem GeneratorBoundsExist.holds : GeneratorBoundsExist := by
  intro I p n L _ C z t tc P B A arc s hs W hw
  have tpos : 0 < -log ‖t‖ := neg_pos.mpr (log_neg (norm_pos_iff.mpr B.t_ne) B.t_lt)
  filter_upwards [ScaleMargins.gap C hs n W hw _ tpos arc] with i hg
  intro N _ M
  exact ⟨_, by positivity, ScaleMargins.supply M hg⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds

end
end

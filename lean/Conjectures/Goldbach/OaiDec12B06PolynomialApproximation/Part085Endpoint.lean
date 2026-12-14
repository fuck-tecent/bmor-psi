import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part086FormalHeight
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part029SinglePlace
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part072Arc
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part075MaskCost

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.TuneRoot
section

/-!
# Approximation by small algebraic integers
-/

namespace OAI.NumberTheory.Transcendence
open Complex

theorem exists_root_near (z : ℂ) (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : qbar, IsOfFinOrder x ∧ ‖(x : ℂ) - z‖ < ε := by
  let f (x : ℝ) : ℂ := exp ((x : ℂ) * (2 * Real.pi * I))
  have hf : Continuous f := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  let a : ℝ := z.arg / (2 * Real.pi)
  have ha : f a = z := by
    convert norm_mul_exp_arg_mul_I z using 1
    unfold f a
    rw [hz]
    push_cast
    rw [one_mul, ← mul_assoc, div_mul_cancel₀]
    exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := a)) ε hε
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt a hδ
  rw [dist_comm] at hq
  have near := hfδ hq
  rw [ha, dist_eq_norm] at near
  have root : f q ^ q.den = 1 := by
    unfold f
    rw [← exp_nat_mul, ← mul_assoc]
    push_cast
    rw [show (q.den : ℂ) * q = q.num by exact_mod_cast q.den_mul_eq_num]
    apply exp_int_mul_two_pi_mul_I
  have ho := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, q.den_pos, root⟩
  have alg : f q ∈ qbar := mem_algebraicClosure_iff.mpr
    ((isIntegral_root ho).tower_top.isAlgebraic)
  exact ⟨⟨_, alg⟩, isOfFinOrder_iff_pow_eq_one.mpr ⟨_, q.den_pos, Subtype.ext root⟩, near⟩

private theorem chord (z : ℂ) (n : ℕ) (hn : ‖z‖ < 2 * n) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (n : ℂ) * (u + v) = z := by
  have hn' := lt_of_le_of_lt (norm_nonneg z) hn
  let t := Real.arccos (‖z‖ / (2 * n))
  have ht : 2 * n * Real.cos t = ‖z‖ := by
    rw [Real.cos_arccos, mul_div_cancel₀ _ hn'.ne']
    · exact le_trans (neg_nonpos.mpr zero_le_one) (by positivity)
    · exact ((div_lt_one hn').mpr hn).le
  have ht' : 2 * n * cos t = ‖z‖ := by
    simpa using congrArg ofReal ht
  let e := exp (z.arg * I)
  refine ⟨exp (t * I) * e, exp (((-t : ℝ) : ℂ) * I) * e,
    by simp [e], by simp only [e, norm_mul, norm_exp_ofReal_mul_I, mul_one], ?_⟩
  have ha : exp (t * I) + exp (((-t : ℝ) : ℂ) * I) = 2 * cos t := by
    rw [ofReal_neg, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    ring
  rw [← add_mul, ha, ← mul_assoc, ← mul_assoc, mul_comm (n : ℂ), ht']
  exact norm_mul_exp_arg_mul_I z

/-- Approximate a complex number by an algebraic integer whose conjugates
are bounded by its absolute value plus two. No dependence on the precision:
we allow unrestricted extension of the number field. -/
theorem tuneRoot (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : qbar, ‖(a : ℂ) - z‖ ≤ ε ∧ IsIntegral ℤ a ∧
    ∀ σ : qbar →+* ℂ, ‖σ a‖ ≤ ‖z‖ + 2 := by
  let n := ⌊‖z‖ / 2⌋₊ + 1
  have tn : ‖z‖ < 2 * n := by
    unfold n; push_cast; linarith [Nat.lt_floor_add_one (‖z‖ / 2)]
  have sn : n * 2 ≤ ‖z‖ + 2 := by
    unfold n; push_cast
    linarith [Nat.floor_le (show 0 ≤ ‖z‖ / 2 by positivity)]
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  obtain ⟨u, v, hu, hv, huv⟩ := chord z n tn
  have h : 0 < ε / 2 / n := by positivity
  obtain ⟨x, hx, hxu⟩ := exists_root_near u hu h
  obtain ⟨y, hy, hyv⟩ := exists_root_near v hv h
  refine ⟨n * (x + y), ?_, (isIntegral_natCast n).mul
    ((isIntegral_root hx).add (isIntegral_root hy)), ?_⟩
  · push_cast
    conv_lhs => rhs; rw [← huv]
    rw [← mul_sub, norm_mul, Complex.norm_natCast, add_sub_add_comm]
    rw [lt_div_iff₀' hn] at hxu hyv
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn.le).trans
    rw [mul_add]
    linarith
  · intro σ
    have one {a} (ha : IsOfFinOrder a) : ‖σ a‖ = 1 := by
      apply IsOfFinOrder.norm_eq_one
      obtain ⟨k, hk, hk'⟩ := ha.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [← map_pow, hk', map_one]⟩
    rw [map_mul, map_natCast, map_add, norm_mul, Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn.le) sn
    simpa [one hx, one hy, one_add_one_eq_two] using norm_add_le (σ x) (σ y)

end OAI.NumberTheory.Transcendence

end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Parameters
section

/-!
# Schedule for the loop gate

The arc property will supply a rectangular sandwich matrix to be turned
into a square loop gate. Here we set parameters and check all the margins
we'll need in this construction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ}

/-- Arc localization rate (paper's cutoff and accuracy parameters are
batched into this one). -/
def rate (L : ℕ) : ℕ := 2 ^ (1000 * R L)

/-- Resulting cap on move sizes. -/
def cap (L c : ℕ) : ℕ := rate L ^ c

/-- Intermediate logarithmic budget. -/
def fee (p : Pace L) : ℝ := lam L ^ 8 * p.N

/-- Jet terms at this slice retained exactly up to this length.
We'll still have a full jet by tuning all higher coefficients. -/
def retain (p : Pace L) (i : Samples L) : ℕ := ⌈lam L ^ 10 * p.w i⌉₊

/-- Degree (and log-size) parameter for the arc test polynomial. -/
def probe (p : Pace L) : ℕ := ⌈p.light⌉₊

theorem probe_pos (p : Pace L) : 1 ≤ probe p := Nat.ceil_pos.mpr p.light_pos

theorem retain_pos (p : Pace L) (i) : 0 < retain p i :=
  Nat.ceil_pos.mpr (mul_pos (pow_pos (lam_pos L) _) (by exact_mod_cast p.w_pos i))

theorem cap_eq (L c : ℕ) : cap L c = 2 ^ (1000 * c * R L) := by
  rw [cap, rate, ← pow_mul, mul_right_comm]

theorem cap_pos (L c : ℕ) : 1 ≤ cap L c := by rw [cap_eq]; exact pow_pos (by decide : 0 < (2:ℕ)) _

structure SmallClock {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
    (k : Clock I C Y) (d : ℕ) : Prop where
  order : k.order ≤ d
  card : (Fintype.card k.Idx : ℝ) ≤ exp d
  norm :
    Fintype.card k.Idx * (max 1 (Fintype.card Y : ℝ)) ^ k.order ≤ exp d

/-- Parameters for tuning the endpoint jets of the sandwich.
`c` is the fixed arc constant; `q` allows for height losses at
individual embeddings. -/
structure JetPlan (p : Pace L) (Y : Type) [Fintype Y] (c : ℕ) (q : ℝ) : Prop where
  clock : SmallClock (aMask p Y) (probe p)
  slots :
    (Fintype.card (aMask p Y).Idx : ℝ) * (c * M p) ≤ exp (M p)
  c_ok : 2 ≤ c
  q_ok : 0 ≤ q
  loglog :
    probe p + (probe p : ℝ) + c * M p +
      (probe p * (q+2) + (q+2) * (c * M p)) ≤ fee p
  exact_cost :
    (∑ i, (aMask p Y).total i * ((c : ℝ) * retain p i + 1)) ≤ fee p
  order (i) : c * M p / retain p i ≤ allowance p i
  cm_ok : (c : ℝ) * M p ≤ fee p
  m_ok : (M p : ℝ) ≤ fee p
  m_pos : 1 ≤ M p

/-- Parameters sufficient also for the scalar sandwich and low rank tuning. -/
structure Schedule (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    (V c : ℕ) [NeZero V] (q : ℝ) : Prop extends JetPlan p Y c q where
  fast_enough : 2 ≤ rate L
  rank : (2:ℝ) / rate L ≤ exp (-200 * R L)
  probe_ok : (V * rate L)^c * probe p ≤ M p
  arc_cost : (c : ℝ) * M p * Real.log V + 1 ≤ fee p
  volume : Fintype.card (Sheet ι V × (aMask p Y).Idx) * ((c : ℝ) * M p) ≤ exp (M p)
  covers : 100 * fee p ≤ cost p
  error : exp (-((rate L : ℝ) * M p) + 100 * fee p) ≤ noise p

/-! ## Verification -/

private lemma clock_ok (L : ℕ) (Y : Type) [Fintype Y] :
    ∀ᶠ p in fast L, SmallClock (aMask p Y) (probe p) := by
  have h := light_aMask L Y
  filter_upwards [little_light_bound h zero_lt_one, h.card.bound_one,
    (h.card.mul (Sublight.const_pow h (max 1 (Fintype.card Y : ℝ)))).bound_one] with p ho hc hn
  rw [one_mul] at ho
  have hp : p.light ≤ probe p := Nat.le_ceil _
  exact ⟨Nat.cast_le.mp (ho.trans hp), hc.trans (Real.exp_le_exp.mpr hp),
    hn.trans (Real.exp_le_exp.mpr hp)⟩

private lemma light_le_M (L : ℕ) (C : ℝ) :
    ∀ᶠ p in fast L, C * p.light ≤ M p := by
  filter_upwards [M_eq L, ((light_little L).const_mul_left C).bound (pow_pos (lam_pos L) 20)]
    with p hm h
  rw [hm]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h

private lemma probe_le_M (L C : ℕ) :
    ∀ᶠ p in fast L, C * probe p ≤ M p := by
  filter_upwards [light_le_M L (C * 2)] with p h
  rw [mul_assoc] at h
  have h' : (probe p : ℝ) ≤ 2 * p.light :=
    (Nat.ceil_lt_add_one p.light_pos.le).le.trans
      (by linarith only [p.light_ge_one])
  exact_mod_cast (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg C)).trans h

private lemma vol_ok (L : ℕ) (Y : Type) [Fintype Y] (x c : ℝ) :
    ∀ᶠ p in fast L, (x * Fintype.card (aMask p Y).Idx) * (c * M p) ≤ exp (M p) := by
  have h := ((Sublight.const x).mul (light_aMask L Y).card).mul
    ((Sublight.const c).mul (sublight_M L))
  filter_upwards [h.bound_one, light_le_M L 1] with p hp h'
  rw [one_mul] at h'
  exact hp.trans (Real.exp_le_exp.mpr h')

private lemma gap {a b : ℕ} (h : b < a) (c : ℝ) (k : ℕ) :
    ∀ᶠ L in atTop, c * (m L : ℝ)^k * lam L ^ a ≤ lam L ^ b := by
  have ht := (lam_small k).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with L hL
  change c * (lam L * (m L : ℝ)^k) ≤ 1 at hL
  have hpos := (lam_pos L).le
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  calc
    _ = (c * (lam L * (m L : ℝ)^k)) * lam L ^ a := by rw [pow_succ]; ring
    _ ≤ lam L ^ a := mul_le_of_le_one_left (by positivity) hL
    _ ≤ _ := pow_le_pow_of_le_one hpos (lam_le_one _) (by omega)

private lemma pay (c : ℝ) (k : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, c * (m L : ℝ)^k * M p ≤ fee p := by
  filter_upwards [gap (by decide : 8 < 20) c k] with L h
  filter_upwards [M_eq L] with p hm
  rw [hm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private lemma pay' (c : ℝ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, c * M p ≤ fee p := by
  simpa only [pow_zero, mul_one] using pay c 0

private lemma order_ok (c : ℕ) :
    ∀ᶠ L in atTop, ∀ p : Pace L, ∀ i, c * M p / retain p i ≤ allowance p i := by
  filter_upwards [gap (by decide : 17 < 20) c 0] with L h p i
  rw [pow_zero, mul_one] at h
  have hr : lam L ^ 10 * p.w i ≤ retain p i := Nat.le_ceil _
  apply Nat.le_floor
  have := lam_pos L
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < retain p i by exact_mod_cast retain_pos p i)
  calc
    _ ≤ (c : ℝ) * M p := by exact_mod_cast Nat.div_mul_le_self _ _
    _ ≤ c * lam L ^ 20 * p.N := by rw [mul_assoc]; gcongr; exact M_le p
    _ ≤ lam L ^ 17 * p.N := by gcongr
    _ = lam L ^ 7 * p.D i * (lam L ^ 10 * p.w i) := by rw [← p.wD i]; ring
    _ ≤ _ := by gcongr

private lemma slice (L : ℕ) (Y : Type) (c : ℕ) (i : Samples L) :
    ∀ᶠ p in fast L,
      (aMask p Y).total i * ((c : ℝ) * retain p i + 1) ≤
        2*(c*2+1) * (m L : ℝ)^100 * lam L ^ 10 * p.N := by
  have hm : (1:ℝ) ≤ m L := by exact_mod_cast m_pos L
  have := lam_pos L
  filter_upwards [((tendsto_natCast_atTop_atTop.comp (tendsto_w i)).const_mul_atTop
    (pow_pos this 10)).eventually_ge_atTop 1] with p hw
  change 1 ≤ lam L ^ 10 * p.w i at hw
  have hr : (retain p i : ℝ) ≤ 2 * (lam L ^ 10 * p.w i) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [two_mul]; gcongr)
  calc
    _ ≤ (2 * (m L : ℝ)^100 * p.D i) *
        (c * (2 * (lam L ^ 10 * p.w i)) + lam L ^ 10 * p.w i) := by
          gcongr
          simp only [aMask, Seed.slowLen, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, two_mul, add_mul]
          gcongr
          exact le_self_pow₀ hm (by decide)
    _ = _ := by rw [← p.wD i]; ring

private lemma exact_ok (Y : Type) (c : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      (∑ i, (aMask p Y).total i * ((c : ℝ) * retain p i + 1)) ≤ fee p := by
  filter_upwards [gap (by decide : 8 < 10) (2*(c*2+1)) 101] with L h
  filter_upwards [eventually_all.mpr (slice L Y c)] with p hs
  apply le_trans (Finset.sum_le_sum (fun i _ => hs i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p.N))
  exact le_of_eq (by ring)

private lemma jets_ok (Y : Type) [Fintype Y] {c : ℕ} {q : ℝ} (hc : 2 ≤ c) (hq : 0 ≤ q) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, JetPlan p Y c q := by
  filter_upwards [pay' 1, pay' c, pay' (2+c+(q+2)*(1+c)), exact_ok Y c, order_ok c]
    with L hm hcm hlog hex ho
  filter_upwards [clock_ok L Y, vol_ok L Y 1 c, probe_le_M L 1, hm, hcm, hlog, hex]
    with p hclock hslots hd hm hcm hlog hex
  rw [one_mul] at hd hm hslots
  refine ⟨hclock, hslots, hc, hq, ?_, hex, ho p, hcm, hm, (probe_pos p).trans hd⟩
  calc
    _ ≤ M p + (M p : ℝ) + c * M p +
        (M p * (q+2) + (q+2) * (c * M p)) := by gcongr
    _ ≤ _ := le_trans (le_of_eq (by ring)) hlog

private lemma rank_ok {L : ℕ} (h : 0 < L) :
    2 ≤ rate L ∧ (2:ℝ) / rate L ≤ exp (-200 * R L) := by
  have hR := R_pos h
  have ha : 2 ≤ rate L := le_self_pow₀ (by decide) (by omega)
  refine ⟨ha, Real.log_le_iff_le_exp (by positivity) |>.mp ?_⟩
  rw [Real.log_div (by positivity) (by positivity), rate]
  push_cast
  rw [Real.log_pow]
  push_cast
  have hR' : (1:ℝ) ≤ R L := by exact_mod_cast hR
  nlinarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

private lemma error_ok {L : ℕ} (h : 1 ≤ L) :
    ∀ᶠ p in fast L, exp (-((rate L : ℝ) * M p) + 100 * fee p) ≤ noise p := by
  have hR : L^2 ≤ R L := pow_le_pow_right₀ h (by decide)
  have hpos := R_pos h
  have hl := lam_pos L
  have hl1 := lam_le_one L
  have hi : 1 ≤ (lam L)⁻¹^3 := one_le_pow₀ ((one_le_inv₀ hl).mpr hl1)
  have ha : 2^7 * (lam L)⁻¹^23 ≤ rate L := by
    rw [lam, inv_inv, ← pow_mul, ← pow_add, rate]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha' : 2^7 * (lam L)⁻¹^3 ≤ rate L * lam L ^ 20 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (pow_nonneg hl.le 20))
    exact le_of_eq (by field_simp)
  filter_upwards [M_eq L] with p hm
  apply Real.exp_le_exp.mpr
  rw [hm, fee, ← mul_assoc, ← mul_assoc, ← neg_mul, ← add_mul, ← neg_mul _ (p.N:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [ha', hi, show lam L ^ 8 ≤ 1 from pow_le_one₀ hl.le hl1]

private lemma cover_ok :
    ∀ᶠ L in atTop, ∀ p : Pace L, 100 * fee p ≤ cost p := by
  filter_upwards [gap (by decide : 7 < 8) 100 0] with L h p
  rw [pow_zero, mul_one] at h
  rw [fee, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private lemma log_K :
    ∀ᶠ L in atTop, Real.log (K L (depth L)) ≤ (m L : ℝ)^2 := by
  filter_upwards [Kbits_upper, pow_le_m_nat 2 4, eventually_ge_atTop 1] with L hb h hL
  have hb' : Kbits L (depth L) ≤ m L ^ 2 :=
    (Nat.le_mul_of_pos_right _ (r_pos hL)).trans ((hb _ le_rfl).trans
      (by rw [mul_comm 4, mul_assoc, sq (m L)]; gcongr))
  rw [K_eq]
  push_cast
  rw [Real.log_pow]
  have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) this).trans (by exact_mod_cast hb')

theorem scheduled (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    {c : ℕ} {q : ℝ} (hc : 2 ≤ c) (hq : 0 ≤ q) :
    ∀ᶠ L in atTop, 2 ≤ rate L ∧
      ∀ (V : ℕ) [NeZero V], V ≤ K L (depth L) →
        ∀ᶠ p in fast L, Schedule p ι Y V c q := by
  filter_upwards [jets_ok Y hc hq, pay (c+1) 2, log_K, cover_ok, eventually_ge_atTop 1]
    with L hj hp hl hcov hL
  obtain ⟨ha, hr⟩ := rank_ok hL
  refine ⟨ha, fun V _ hV => ?_⟩
  have hv : Real.log V ≤ (m L : ℝ)^2 :=
    (Real.log_le_log (by exact_mod_cast NeZero.pos V) (Nat.cast_le.mpr hV)).trans hl
  filter_upwards [hj, hp, probe_le_M L ((V * rate L)^c),
    vol_ok L Y (Fintype.card (Sheet ι V)) c, error_ok hL] with p hj hp ht hvol he
  refine ⟨hj, ha, hr, ht, ?_, by rwa [Fintype.card_prod, Nat.cast_mul], hcov p, he⟩
  apply le_trans _ hp
  rw [mul_right_comm _ ((m L : ℝ)^2), add_mul, add_mul, one_mul]
  exact add_le_add (by gcongr) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hj.m_pos) (one_le_pow₀ (by exact_mod_cast m_pos L)))

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Representation
section

/-!
# The polynomial representation used for the loop gate

The clock representation for a family of matrices, one per sample. We
need two universal integral polynomial matrices:

1. for one matrix per sample; for endpoint frame bounds;
2. for one primitive matrix repeated and embedded; to test the arc property.

The log-norm and degree bounds work uniformly for the two.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R S : Type} [CommSemiring R] [CommSemiring S]
variable (k : Clock I C Y)

def rep (A : I → Matrix Y Y R) : Matrix k.Idx k.Idx R :=
  k.yLift fun i => (A i)ᵀ

lemma rep_mul (A B : I → Matrix Y Y R) :
    rep k (A * B) = rep k A * rep k B := by
  simp only [rep, Pi.mul_apply, transpose_mul, Clock.yLift_mul]

lemma rep_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    rep (R := R) k 1 = 1 := by
  simp only [rep, Pi.one_apply, transpose_one, Clock.yLift_one]

lemma rep_map (A : I → Matrix Y Y R) (f : R →+* S) :
    (rep k A).map f = rep k (fun i => (A i).map f) :=
  k.yLift_map _ f

variable {d : ℕ} {k}

/-- Our universal inputs use just entries of degree one and norm one
or smaller. -/
lemma rep_poly_small (h : SmallClock k d) {V : Type} {A : I → Matrix Y Y (MvPolynomial V ℤ)}
    (hA : ∀ i x y, (A i x y).totalDegree ≤ 1 ∧ ‖A i x y‖ ≤ 1) (u v) :
    (rep k A u v).totalDegree ≤ d ∧ ‖rep k A u v‖ ≤ exp d := by
  classical
  constructor
  · refine le_trans (k.degree_aff_le (D := 1) ?_ (by simp) u v) (by simpa using h.order)
    intro x y
    rw [Clock.yMat_eq, blockDiagonal_apply]
    split
    · rcases x with ⟨c|x, i⟩ <;> rcases y with ⟨c'|y, j⟩
      · rw [fromBlocks_apply₁₁, Matrix.one_apply]
        split <;> simp
      · simp
      · simp
      · exact (hA i y x).1
    · simp
  · refine (entry_le_opNorm _ u v).trans ((k.norm_yLift_le (le_max_left ..) ?_).trans h.norm)
    intro i
    refine le_max_of_le_right ?_
    simpa using opNorm_le_card (A := (A i)ᵀ) zero_le_one (fun x y => (hA i y x).2)

section Universal
open MvPolynomial

def varMatrices (I Y : Type) (i : I) : Matrix Y Y (MvPolynomial (I × Y × Y) ℤ) :=
  of fun x y => X (i,x,y)

variable {R : Type} [CommRing R]

lemma rep_eval [Algebra ℤ R] (A : I → Matrix Y Y R) (u v : k.Idx) :
    rep k A u v =
      aeval (fun p : I × Y × Y => A p.1 p.2.1 p.2.2) (rep k (varMatrices I Y) u v) := by
  let f : MvPolynomial (I × Y × Y) ℤ →+* R := (aeval (fun p : I × Y × Y => A p.1 p.2.1 p.2.2)).toRingHom
  have hv : (fun i => (varMatrices I Y i).map f) = A := by
    ext i x y
    simp [varMatrices, f]
  exact (congrArg (fun M => M u v) ((rep_map k _ f).trans (congrArg (rep k) hv))).symm

lemma rep_series_bound (h : SmallClock k d) {K : Type} [Field K] (σ : K →+* ℂ)
    (A : I → Matrix Y Y (PowerSeries K)) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i x y n, ‖σ (PowerSeries.coeff n (A i x y))‖ ≤ exp (a + a * n)) (u v) (n : ℕ) :
    ‖σ (PowerSeries.coeff n (rep k A u v))‖ ≤ exp (d + (d:ℝ) + n + (d * a + a * n)) := by
  obtain ⟨hd, hn⟩ := rep_poly_small h (A := varMatrices I Y) (by simp [varMatrices]) u v
  rw [rep_eval A]
  exact norm_map_coeff_aeval_le σ ha (x := fun p : I × Y × Y => A p.1 p.2.1 p.2.2)
    (fun p n _ => hA _ _ _ n) hd hn

end Universal

open Topology MvPolynomial in
lemma rep_tendsto {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    {α : Type*} {l : Filter α} {A : α → I → Matrix Y Y T} {B : I → Matrix Y Y T}
    (h : ∀ i x y, Tendsto (fun a => A a i x y) l (𝓝 (B i x y))) (u v : k.Idx) :
    Tendsto (fun a => rep k (A a) u v) l (𝓝 (rep k B u v)) := by
  conv => enter [1, a]; rw [rep_eval]
  rw [rep_eval B]
  induction rep k (varMatrices I Y) u v using MvPolynomial.induction_on with
  | C => simp [tendsto_const_nhds]
  | add _ _ hx hy => simpa only [map_add] using hx.add hy
  | mul_X _ p hx => simpa only [map_mul, aeval_X] using hx.mul (h p.1 p.2.1 p.2.2)

section ArcTest
open Groups MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
variable (k) {a : ι → ℕ} {b : Y → ℕ} (r : Repeat a b)

/-- Primitive repeated test. -/
def repTest : Arc.Poly ι k.Idx :=
  rep k fun _ => r.lift (of fun x y => X (false,x,y))

lemma run_repTest {T : Type} [CommRing T] (g : GL ι T) :
    run (repTest k r) g = rep k fun _ => r.lift g.val := by
  let f := (aeval (glEntries g) (R := ℤ)).toRingHom
  change (rep k fun _ => r.lift _).map f = _
  rw [rep_map, ← r.lift_map]
  have : (of fun x y => X (false,x,y)).map f = g.val := by ext; simp [f, glEntries]
  rw [this]

variable {k}

lemma test_repTest [DecidableEq I] [DecidableEq C] (h : SmallClock k d) :
    Test a d (repTest k r) := by
  let z : Arc.Poly ι ι := of fun x y => X (false,x,y)
  have hs := rep_poly_small h (A := fun _ => r.lift z) (by
    intro _ i j
    rcases r.entry i j with he|⟨x,y,he⟩
    · rw [he, Matrix.one_apply]
      split <;> simp
    · simp [he, z])
  refine ⟨fun u v => (hs u v).1, fun u v => (hs u v).2, h.card, ?_, ?_⟩
  · rw [run_repTest, Units.val_one, r.lift_one]
    exact rep_one k
  · intro g h _ _
    rw [run_repTest, run_repTest, run_repTest, Units.val_mul, r.lift_mul]
    exact rep_mul ..

end ArcTest

section Frames

def frame (k : Clock I C Y) (m : ℕ) (A : I → Matrix Y Y (PowerSeries R)) :
    Matrix (k.Idx × Fin m) (k.Idx × Fin m) R :=
  jetMat m (rep k A)

variable (k) (m : ℕ)

lemma frame_mul (A B : I → Matrix Y Y (PowerSeries R)) :
    frame k m (A * B) = frame k m A * frame k m B := by
  rw [frame, rep_mul, jetMat_mul]; rfl

lemma frame_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    frame (R := R) k m 1 = 1 := by
  rw [frame, rep_one, jetMat_one]

open PowerSeries in
lemma frame_filtered [DecidableEq Y] {T : Type} [CommRing T]
    (A : I → Matrix Y Y (PowerSeries T)) {l : I → ℕ} (hl : ∀ i, 0 < l i)
    (hA : ∀ i x y, X ^ l i ∣ (A i - 1) x y)
    {q : I → ℕ} (hq : ∀ i, m / l i ≤ q i) (u v) :
    Clock.Filtered q (cut (frame k m A) u v) := by
  have he : cut (frame k m A) u v =
      if (v:ℕ) ≤ u then (rep k A).map (coeff ((u:ℕ)-v)) else 0 := by
    ext
    rw [cut_apply, frame, jetMat_apply]
    split <;> rfl
  rw [he]
  split
  · refine (k.filtered_yLift_coeff (M := fun i => (A i)ᵀ) hl ?_ _).mono (fun i =>
      (Nat.div_le_div_right ((Nat.sub_le ..).trans u.isLt.le)).trans (hq i))
    intro i x y
    simpa [Matrix.one_apply, eq_comm] using hA i y x
  · exact Clock.Filtered.zero

lemma frame_map (A : I → Matrix Y Y (PowerSeries R)) (f : R →+* S) :
    (frame k m A).map f = frame k m (fun i => (A i).map (PowerSeries.map f)) := by
  rw [frame, ←jetMat_map, rep_map, frame]

open Topology
variable {α : Type*} {l : Filter α}

lemma tendsto_matrix_iff {ι κ T : Type*} [TopologicalSpace T]
    {f : α → Matrix ι κ T} {g : Matrix ι κ T} :
    Tendsto f l (𝓝 g) ↔ ∀ i j, Tendsto (fun a => f a i j) l (𝓝 (g i j)) := by
  refine (tendsto_pi_nhds (f := fun a i j => f a i j) (g := fun i j => g i j)).trans ?_
  exact forall_congr' fun _ => tendsto_pi_nhds

open PowerSeries.WithPiTopology in
lemma frame_tendsto {A : α → I → Matrix Y Y (PowerSeries R)}
    {B : I → Matrix Y Y (PowerSeries R)} (f : R →+* ℂ)
    (h : ∀ i x y n, Tendsto (fun a => f (PowerSeries.coeff n (A a i x y))) l
      (𝓝 (f (PowerSeries.coeff n (B i x y))))) :
    Tendsto (fun a => (frame k m (A a)).map f) l (𝓝 ((frame k m B).map f)) := by
  rw [tendsto_matrix_iff]
  intro u v
  simp only [frame_map]
  simp only [frame, jetMat_apply]
  split
  · refine (tendsto_iff_coeff_tendsto ..).mp (rep_tendsto ?_ _ _) _
    intro i x y
    rw [tendsto_iff_coeff_tendsto]
    simpa using h i x y
  · exact tendsto_const_nhds

end Frames

/-! ## Clearing a frame -/

def Paid {ι κ : Type*} (b : ℝ) (A : Matrix ι κ qbar) : Prop :=
  ∃ d, Den b d ∧ ∀ u v, IsIntegral ℤ (d * A u v)

namespace Paid

variable {ι κ κ' ι' : Type*} {A : Matrix ι κ qbar} {a b : ℝ}

lemma mono (h : Paid a A) (hle : a ≤ b) : Paid b A :=
  let ⟨d,hd,hA⟩ := h
  ⟨d, hd.mono hle, hA⟩

lemma integral (h : ∀ u v, IsIntegral ℤ (A u v)) : Paid 0 A :=
  ⟨1, Den.one, fun u v => (one_mul (A u v)).symm ▸ h u v⟩

lemma one [DecidableEq ι] : Paid 0 (1 : Matrix ι ι qbar) := by
  apply integral
  intro u v
  rw [Matrix.one_apply]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

lemma add {B} (hA : Paid a A) (hB : Paid b B) : Paid (a+b) (A+B) := by
  obtain ⟨d,hd,hA⟩ := hA
  obtain ⟨e,he,hB⟩ := hB
  refine ⟨d*e, hd.mul he, fun u v => ?_⟩
  rw [Matrix.add_apply, mul_add, mul_assoc d e (B u v), mul_comm d e, mul_assoc]
  exact (he.integral.mul (hA u v)).add (hd.integral.mul (hB u v))

lemma mul [Fintype κ] {B : Matrix κ κ' qbar} (hA : Paid a A) (hB : Paid b B) :
    Paid (a+b) (A*B) := by
  obtain ⟨d,hd,hA⟩ := hA
  obtain ⟨e,he,hB⟩ := hB
  refine ⟨d*e, hd.mul he, fun u v => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ (fun i _ => ?_)
  rw [mul_mul_mul_comm]
  exact (hA u i).mul (hB i v)

/-- Entries copied or zero. -/
lemma transport (h : Paid a A) (B : Matrix ι' κ' qbar)
    (hB : ∀ u v, B u v = 0 ∨ ∃ x y, B u v = A x y) : Paid a B := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d, hd, fun u v => ?_⟩
  rcases hB u v with h0|⟨x,y,h1⟩
  · rw [h0, mul_zero]; exact isIntegral_zero
  · rw [h1]; exact h x y

end Paid

section FramePay
open PowerSeries

variable (k) (m : ℕ) [DecidableEq I]

private def Grade (d : qbar) (n : ℕ) (z : PowerSeries qbar) : Prop :=
  ∀ j, IsIntegral ℤ (d^n * coeff j z)

private lemma frame_single_paid (i : I) (A : I → Matrix Y Y (PowerSeries qbar))
    {d : qbar} {b : ℝ} (hd : Den b d)
    (h : ∀ j x y, Grade d (if j = i then 1 else 0) (A j x y)) :
    Paid (k.total i * b) (frame k m A) := by
  refine ⟨_, hd.pow _, fun u v => ?_⟩
  rw [frame, jetMat_apply]
  split
  case isFalse => rw [mul_zero]; exact isIntegral_zero
  refine k.yLift_graded (Grade d) ?_ ?_ ?_ ?_ ?_ i (fun j x y => h j y x) u.1 v.1 _
  · intro n j
    rw [map_zero, mul_zero]
    exact isIntegral_zero
  · intro j
    rw [pow_zero, one_mul, coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · intro _ _ _ ha hb j
    rw [map_add, mul_add]
    exact (ha j).add (hb j)
  · intro _ _ _ _ ha hb j
    rw [pow_add, coeff_mul, Finset.mul_sum]
    refine IsIntegral.sum _ (fun _ _ => ?_)
    rw [mul_mul_mul_comm]
    exact (ha _).mul (hb _)
  · intro l n _ ha hle j
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact (hd.integral.pow _).mul (ha j)

omit [DecidableEq I] in
lemma frame_paid (A : I → Matrix Y Y (PowerSeries qbar)) (b : I → ℝ)
    (h : ∀ i, ∃ d, Den (b i) d ∧ ∀ x y n, IsIntegral ℤ (d * coeff n (A i x y))) :
    Paid (∑ i, k.total i * b i) (frame k m A) := by
  classical
  let F (s : Finset I) (i : I) := if i ∈ s then A i else 1
  suffices ∀ s, Paid (∑ i ∈ s, k.total i * b i) (frame k m (F s)) by
    have hu : F Finset.univ = A := by funext i; simp [F]
    exact hu ▸ this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show F ∅ = 1 by funext i; simp [F], frame_one]
    exact Paid.one
  | insert i s hi ih =>
    have hf : F (insert i s) = F {i} * F s := by
      funext j
      by_cases hji : j = i
      · simp [F, hji, hi]
      · simp [F, hji]
    rw [Finset.sum_insert hi, hf, frame_mul]
    obtain ⟨d,hd,h⟩ := h i
    refine Paid.mul (frame_single_paid k m i _ hd ?_) ih
    intro j x y n
    by_cases hji : j = i
    · simpa [F, hji] using h x y n
    · simp only [F, Finset.mem_singleton, ite_eq_right hji, pow_zero, one_mul, Matrix.one_apply]
      split
      · rw [coeff_one]
        split
        · exact isIntegral_one
        · exact isIntegral_zero
      · rw [map_zero]
        exact isIntegral_zero

end FramePay

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop

end
end
end

-- OAI.NumberTheory.Transcendence.Arith.AlgHeight.Denominator
section

/-!
# Choosing absolute homogeneous coordinates with integral values

In particular this gives small denominators, when they can be taken in the
algebraic closure. Uses the number-field scalar cover lemma, powering first
to absorb the loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Gauge Real

section

universe u
variable [ScalarCover.{u}] {ι : Type*}

lemma absolute_scalar {K : Type u} [Field K] [NumberField K]
    {R : Place K → ℝ} (hR : Light R)
    (hr : ∀ w : Place K, ¬w.IsInf → ∃ a, w.abv a = exp (R w))
    (hpos : 0 < mean R)
    {L : Type*} [Field L] [IsAlgClosed L] (i : K →+* L) :
    ∃ d : L, d ≠ 0 ∧ ∀ v : Emb L, v.abv d ≤ exp (R (v.comap i).place) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (fieldLoss K / mean R))
  obtain ⟨hn, hm⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨a, ha, h⟩ := ScalarCover.cover (hR.const_mul n)
    (fun w hw ↦ by
      obtain ⟨b, hb⟩ := hr w hw
      exact ⟨b ^ n, by rw [map_pow, hb, exp_nat_mul]⟩)
    (by rw [mean_mul _ hR]; exact (div_le_iff₀ hpos).mp hm.le) _ Function.hasFiniteSupport_zero
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (i a) hn'
  refine ⟨d, ?_, fun v ↦ le_of_pow_le_pow_left₀ hn'.ne' (exp_pos _).le ?_⟩
  · rintro rfl
    rw [zero_pow hn'.ne'] at hd
    exact ((map_ne_zero i).mpr ha) hd.symm
  · rw [← map_pow, hd, ← exp_nat_mul]
    simpa only [Emb.place_abv, sub_zero] using! h (v.comap i).place

variable {L : Type u} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [IsAlgClosed L]

/-- Scale into controlled projective coordinates. -/
lemma exists_absolute_coordinates {x : ι → L} (hx : (Set.range x).Finite)
    {a : ℝ} (ha : projectiveHeight x < a) :
    ∃ d : L, d ≠ 0 ∧ ∀ (v : Emb L) (j : ι), v.abv (d * x j) ≤ exp (v.arch a) := by
  by_cases hx0 : x = 0
  · subst x
    exact ⟨1, one_ne_zero, fun v j ↦ by simpa using (exp_pos (v.arch a)).le⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨j⟩
  let K := jointField x
  let y := jointRep x
  have : NumberField K := numberField_jointField hx
  have hy : (Set.range y).Finite := finiteRange_jointRep hx
  have hy0 : y ≠ 0 := Function.ne_iff.mpr ⟨j, fun h ↦ hj (congrArg Subtype.val h)⟩
  have hm : HasMean (fun w : Place K ↦ log (w.abvMax y)) (projectiveHeight x) := by
    refine ⟨Place.hasFiniteSupport_log_abvMax hy, ?_⟩
    rw [projectiveHeight_joint hx, Place.logHeight_eq _ hy]
    rfl
  have hR := (hasMean_arch a).sub hm

  let i := algebraMap K L
  obtain ⟨d, hd, h⟩ := absolute_scalar hR.light (fun w hw ↦ by
    obtain ⟨j, hj⟩ := w.exists_eq_abvMax hy
    refine ⟨(y j)⁻¹, ?_⟩
    simp [arch, hw, hj, exp_neg, exp_log (w.abvMax_pos hy hy0)])
    (by rw [hR.eq]; exact sub_pos.mpr ha) i
  refine ⟨d, hd, fun v j ↦ ?_⟩
  let w := (v.comap i).place
  have he : arch w a = v.arch a := by simp [w, arch, Place.IsInf, Emb.arch]
  have hu : v.abv (x j) ≤ exp (log (w.abvMax y)) := by
    refine le_trans ?_ ((w.le_abvMax hy j).trans (le_exp_log _))
    unfold w
    rw [Emb.place_abv]
    exact le_rfl
  have hd' : v.abv d ≤ exp (arch w a - log (w.abvMax y)) := h v
  simpa only [sub_add_cancel, he] using v.abv_mul_le hd' hu

lemma exists_absolute_denom {x : ι → L} (hx : (Set.range x).Finite)
    {a : ℝ} (ha : affineHeight x < a) :
    ∃ d : L, d ≠ 0 ∧
      (IsIntegral ℤ d ∧ ∀ σ : L →+* ℂ, ‖σ d‖ ≤ exp a) ∧
      ∀ i, IsIntegral ℤ (d * x i) ∧ ∀ σ : L →+* ℂ, ‖σ (d * x i)‖ ≤ exp a := by
  obtain ⟨d, hd, h⟩ := exists_absolute_coordinates (finiteRange_option hx 1) ha
  have H (y : L) (hy : ∀ v : Emb L, v.abv y ≤ exp (v.arch a)) :
      IsIntegral ℤ y ∧ ∀ σ : L →+* ℂ, ‖σ y‖ ≤ exp a :=
    ⟨(Emb.isIntegral_iff y).mpr fun v hv ↦ by simpa [Emb.arch, hv] using hy v,
      fun σ ↦ hy ⟨none, σ⟩⟩
  exact ⟨d, hd, H _ (fun v ↦ by simpa using h v none), fun i ↦ H _ (fun v ↦ h v (some i))⟩

end

lemma exists_denom_qbar [ScalarCover.{0}] {ι : Type*} [Finite ι] (x : ι → qbar) :
    ∃ d : qbar, d ≠ 0 ∧ IsIntegral ℤ d ∧
      (∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ exp (affineHeight x + 1)) ∧
      (∀ i, IsIntegral ℤ (d * x i)) := by
  obtain ⟨d, hd, ⟨hi, hn⟩, h⟩ := exists_absolute_denom (Set.finite_range x)
    (lt_add_of_pos_right _ zero_lt_one)
  exact ⟨d, hd, hi, hn, fun i ↦ (h i).1⟩

end OAI.NumberTheory.Transcendence.Arith

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Endpoint
section

/-!
# Tuning at the endpoints

We will modify both endpoint jet frames from the sandwich. First lift
the endpoint series matrix by the repetition, and only retain it
exactly up to order `retain` (different at each sample). This keeps
the denominator manageable through the clock representation, while
extending the series by arbitrary integral coefficients. We tune all
higher coefficients to approximate the originals **arbitrarily well**
in one complex embedding; their conjugate sizes don't grow with the
precision, thanks to unrestricted field degree.

The resulting patch:

* costs little in denominator;
* tends to the intended jet matrix at high, as tuning improves;
* at every embedding is obtained from that jet matrix by multiplication
on either side by a correction matrix; this has controlled size, and
its blocks on clocks are filtered.

Cf. paper 6 §i26. Here we tune directly on the underlying series entries.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Topology MatrixApprox

lemma den_of_height [Gauge.ScalarCover.{0}] {ι : Type} [Finite ι] (x : ι → qbar)
    {b : ℝ} (h : affineHeight x + 1 ≤ b) :
    ∃ d, Den b d ∧ ∀ i, IsIntegral ℤ (d * x i) := by
  obtain ⟨d,h0,h1,h2,h3⟩ := exists_denom_qbar x
  exact ⟨d, Den.mono ⟨h0,h1,h2⟩ h, h3⟩

abbrev inc : qbar →+* ℂ := algebraMap qbar ℂ

def tuned (s : ℕ) (z : ℂ) : qbar :=
  (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose

lemma tuned_integral (s : ℕ) (z : ℂ) : IsIntegral ℤ (tuned s z) :=
  (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.1

lemma tuned_small (s : ℕ) {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : ‖z‖ ≤ exp a)
    (σ : qbar →+* ℂ) : ‖σ (tuned s z)‖ ≤ exp (a + 2) := by
  refine ((tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.2.2 σ).trans ?_
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 2, Real.one_le_exp ha]

lemma tuned_limit (z : ℂ) : Tendsto (fun s => inc (tuned s z)) atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun s => (tuneRoot z (Real.exp_pos (-(s:ℝ)))).choose_spec.1)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)

variable {ι Y : Type} [Fintype ι] [Fintype Y] [DecidableEq ι] [DecidableEq Y]
variable {t : Transition ι} {h : Hol ι} {a : ι → ℕ} {b : Y → ℕ}
variable {L c n : ℕ} {p : Pace L} {q : ℝ}

abbrev Clk (p : Pace L) (Y : Type) := (aMask p Y).Idx

/-- Size loss coefficient to use in scheduling. -/
def loss (t : Transition ι) (c : ℕ) : ℝ := Module.finrank ℚ t.K * (c : ℝ)

lemma loss_nonneg (t : Transition ι) (c : ℕ) : 0 ≤ loss t c := by unfold loss; positivity

open PowerSeries

omit [Fintype Y] [DecidableEq Y] in
private def Tame (q : ℝ) (H : Matrix Y Y (PowerSeries qbar)) : Prop :=
  ∀ (σ : qbar →+* ℂ) x y n, ‖σ (coeff n (H x y))‖ ≤ exp (q + q * n)

private structure Apt (q : ℝ) (c : ℕ) (H : Hol Y) : Prop where
  tame : Tame q H.val
  inv : Tame q (H⁻¹).val
  initial (s : ℕ) : ∃ d, Den (c * (s:ℝ) + 1) d ∧
    ∀ x y n, n < s → IsIntegral ℤ (d * coeff n (H.val x y))

open Groups in
private lemma apt_of_light [Gauge.ScalarCover.{0}] [NumberField t.K]
    (hh : Light t c h) : Apt (loss t c) c h := by
  let f (s : ℕ) := fun p : (Bool × ι × ι) × Fin s => coeff p.2 (glEntries h p.1)
  have hb (σ : qbar →+* ℂ) (v) (n : ℕ) :
      ‖σ (coeff n (glEntries h v))‖ ≤ exp (loss t c + loss t c * n) := by
    refine le_trans (Emb.abv_le_numberField ⟨none, σ⟩ (Set.finite_range (f (n+1))) t.K
      (fun g hg i => ⟨i, ((mem_GK _).mp hg _ (hh.inField _ _)).symm⟩)
      (v,⟨n,Nat.lt_succ_self n⟩)) ?_
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (hh.height _) (Nat.cast_nonneg _)).trans
      (le_of_eq (by unfold loss; push_cast; ring))
  refine ⟨fun σ x y => hb σ (false,x,y), fun σ x y => hb σ (true,x,y), fun s => ?_⟩
  obtain ⟨d,hd,hcost⟩ := den_of_height (f s) (add_le_add_left (hh.height s) 1)
  exact ⟨d, hd, fun x y n hn => hcost ((false,x,y),⟨n,hn⟩)⟩

private lemma Tame.lift {H : Matrix ι ι (PowerSeries qbar)} (ht : Tame q H)
    (r : Repeat a b) (hq : 0 ≤ q) : Tame q (r.lift H) := by
  intro σ x y n
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e, Matrix.one_apply]
    have : 1 ≤ exp (q + q * n) := Real.one_le_exp (by positivity)
    split
    · rw [coeff_one]
      split
      · rwa [map_one, norm_one]
      · rw [map_zero, norm_zero]; positivity
    · rw [map_zero, map_zero, norm_zero]; positivity
  · rw [e]
    exact ht ..

private lemma Apt.lift (ha : Apt q c h) (r : Repeat a b) (hq : 0 ≤ q) :
    Apt q c (r.liftGL h) := by
  refine ⟨ha.tame.lift r hq, by rw [← map_inv]; exact ha.inv.lift r hq, fun s => ?_⟩
  obtain ⟨d,hd,h⟩ := ha.initial s
  refine ⟨d,hd,fun x y n hn => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with e|⟨x',y',e⟩
  · rw [e, Matrix.one_apply]
    split
    · rw [coeff_one]
      split
      · rw [mul_one]; exact hd.integral
      · rw [mul_zero]; exact isIntegral_zero
    · rw [map_zero, mul_zero]; exact isIntegral_zero
  · rw [e]
    exact h _ _ _ hn

private lemma tuneSlice {H : Hol Y} (ha : Apt q c H) (hq : 0 ≤ q) (k : ℕ) :
    ∃ A : ℕ → Matrix Y Y (PowerSeries qbar),
      (∀ s, Tame (q+2) (A s)) ∧
      (∀ s x y, X ^ k ∣ (A s - H.val) x y) ∧
      (∀ s, ∃ d, Den (c * (k:ℝ) + 1) d ∧
        ∀ x y n, IsIntegral ℤ (d * coeff n (A s x y))) ∧
      ∀ x y n, Tendsto (fun s => inc (coeff n (A s x y))) atTop
        (𝓝 (inc (coeff n (H.val x y)))) := by
  let A s := Matrix.of fun x y => mk fun n =>
    if n < k then coeff n (H.val x y) else tuned s (inc (coeff n (H.val x y)))
  refine ⟨A, fun s σ x y n => ?_, fun s x y => ?_, fun s => ?_, fun x y n => ?_⟩
  · simp only [A, of_apply, coeff_mk]
    split
    · exact (ha.tame σ x y n).trans (Real.exp_le_exp.mpr (by gcongr <;> linarith))
    · exact (tuned_small s (by positivity) (ha.tame inc x y n) σ).trans
        (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  · rw [X_pow_dvd_iff]
    intro n hn
    simp [A, hn]
  · obtain ⟨d,hd,h⟩ := ha.initial k
    refine ⟨d,hd,fun x y n => ?_⟩
    simp only [A, of_apply, coeff_mk]
    split
    · exact h _ _ _ ‹_›
    · exact hd.integral.mul (tuned_integral ..)

  · by_cases hn : n < k
    · simp [A, hn]
    · simpa [A, hn] using tuned_limit (inc (coeff n (H.val x y)))

lemma log_card_le {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b)
    (h : (Fintype.card ι : ℝ) ≤ exp b) : Real.log (Fintype.card ι) ≤ b := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with e|e
  · rwa [e, Nat.cast_zero, Real.log_zero]
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr h

omit [DecidableEq Y] in
lemma JetPlan.fee_ge_one (hp : JetPlan p Y c q) : 1 ≤ fee p :=
  le_trans (by exact_mod_cast hp.m_pos) hp.m_ok

omit [DecidableEq Y] in
private lemma frame_size (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {A : Samples L → Matrix Y Y (PowerSeries qbar)} {q' : ℝ}
    (hq : 0 ≤ q') (hq' : q' ≤ q+2)
    (h : ∀ i, Tame q' (A i)) (σ : qbar →+* ℂ) :
    MatSmall (fee p) ((frame (aMask p Y) n A).map σ) := by
  intro u v
  rw [map_apply, frame, jetMat_apply]
  split
  · have : (↑((u.2 : ℕ) - v.2) : ℝ) ≤ c * (M p : ℝ) := by
      exact_mod_cast (Nat.sub_le ..).trans (u.2.isLt.le.trans hn)
    refine (rep_series_bound hp.clock σ A hq (fun i => h i σ) _ _ _).trans
      (Real.exp_le_exp.mpr (le_trans ?_ hp.loglog))
    gcongr
    exact hq.trans hq'
  · rw [map_zero, norm_zero]; positivity

abbrev Local (p : Pace L) (Y : Type) (n : ℕ) := Clk p Y × Fin n

/-- A modest-size filtered correction. -/
structure Okay (W : Matrix (Local p Y n) (Local p Y n) ℂ) : Prop where
  small : MatSmall (3 * fee p) W
  filtered (u v) : Clock.Filtered (allowance p) (cut W u v)

/-- Properties of the sequence of tuned frames. -/
structure Patch (T : Matrix (Local p Y n) (Local p Y n) qbar) where
  val : ℕ → Matrix (Local p Y n) (Local p Y n) qbar
  paid (s) : Paid (fee p) (val s)
  limit : Tendsto (fun s => (val s).map inc) atTop (𝓝 (T.map inc))
  left (s) (σ : qbar →+* ℂ) : ∃ W, Okay W ∧ (val s).map σ = W * T.map σ
  right (s) (σ : qbar →+* ℂ) : ∃ W, Okay W ∧ (val s).map σ = T.map σ * W

private lemma okay_of_mul (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {A B : Samples L → Matrix Y Y (PowerSeries qbar)} {σ : qbar →+* ℂ}
    (ha : MatSmall (fee p) ((frame (aMask p Y) n A).map σ))
    (hb : MatSmall (fee p) ((frame (aMask p Y) n B).map σ))
    (h : ∀ i x y, X ^ retain p i ∣ (A i * B i - 1) x y) :
    Okay ((frame (aMask p Y) n (A * B)).map σ) where
  small := by
    rw [frame_mul, Matrix.map_mul]
    have hl : Real.log (Fintype.card (Local p Y n)) ≤ fee p := by
      apply le_trans _ hp.m_ok
      apply log_card_le (by positivity)
      simp only [Local, Clk, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _))
        hp.slots
    refine (ha.mul hb).mono ?_
    unfold Local Clk at hl
    linarith only [hl]
  filtered u v :=
    (frame_filtered _ n (A * B) (retain_pos p) h
      (fun i => (Nat.div_le_div_right hn).trans (hp.order i)) u v).map σ

private lemma patch_of_apt (hp : JetPlan p Y c q) (hn : n ≤ c * M p)
    {H : Hol Y} (ha : Apt q c H) :
    Nonempty (Patch (frame (aMask p Y) n (fun _ => H.val))) := by
  let T : Samples L → Matrix Y Y (PowerSeries qbar) := fun _ => H.val
  let B : Samples L → Matrix Y Y (PowerSeries qbar) := fun _ => (H⁻¹).val
  have tb (i) : T i * B i = 1 := H.val_inv
  have bt (i) : B i * T i = 1 := H.inv_val
  have tb' : T * B = 1 := funext tb
  have bt' : B * T = 1 := funext bt
  change Nonempty (Patch (frame (aMask p Y) n T))
  choose D hD hdiv hcost hlim using fun i => tuneSlice ha hp.q_ok (retain p i)
  let A (s : ℕ) (i) := D i s
  have hA (s) := frame_size hp hn (A := A s) (add_nonneg hp.q_ok (by norm_num)) le_rfl (fun i => hD i s)
  have hB := frame_size hp hn (A := B) hp.q_ok (le_add_of_nonneg_right (by norm_num))
    (fun _ => ha.inv)
  refine ⟨fun s => frame (aMask p Y) n (A s), fun s => ?_, ?_, fun s σ => ?_, fun s σ => ?_⟩
  · exact (frame_paid _ _ _ _ (fun i => hcost i s)).mono hp.exact_cost
  · exact frame_tendsto _ _ inc hlim
  · refine ⟨_, okay_of_mul hp hn (hA s σ) (hB σ) ?_, ?_⟩
    · intro i x y
      rw [←tb i, ← sub_mul, Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hdiv i s x j) _)
    · rw [←Matrix.map_mul, ←frame_mul, mul_assoc, bt', mul_one]
  · refine ⟨_, okay_of_mul hp hn (hB σ) (hA s σ) ?_, ?_⟩
    · intro i x y
      rw [←bt i, ←mul_sub, Matrix.mul_apply]
      exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdiv i s j y) _)
    · rw [←Matrix.map_mul, ←frame_mul, ← mul_assoc, tb', one_mul]

theorem patchable [Gauge.ScalarCover.{0}] [NumberField t.K]
    (r : Repeat a b) (hh : Light t c h)
    (hp : JetPlan p Y c (loss t c)) (hn : n ≤ c * M p) :
    Nonempty (Patch (jetMat n (run (repTest (aMask p Y) r) h))) := by
  rw [run_repTest]
  rw [←Repeat.coe_liftGL, ←frame]
  exact patch_of_apt hp hn ((apt_of_light hh).lift r hp.q_ok)

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop

end
end
end

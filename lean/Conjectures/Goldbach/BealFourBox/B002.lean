import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.C000
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.SpectralBound.Test
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] (S : State s q A)
def signals (t : ℝ) : NeutralSubstitution.Signals K S.P.env (A × Fin q) where
  cut := S.P.angle.cut
  y j x i := S.X j x (.inr i)
  typed _ := S.P.typed _
  t j := S.d j.1 + t
def lockTest (U : ℝ) : Test K S.P.env :=
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => cipherVal s (S.X j x) i) (S.d j.1 + U)) +
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => S.Z j x i) (S.d j.1))
def neutralTest (U : ℝ) : Test K S.P.env :=
  S.marks + S.lockTest U
def flagTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.neutralTest U + (S.signals t).flagTaps (s.flag v)
def archive : Test K S.P.env :=
  S.oldMarks + S.taps .idle
def archivePlus (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.archive + S.reserve .idle m H
theorem neutralTest_add (U t c : ℝ) :
    S.neutralTest U + (S.signals t).taps c = S.pureTest U (t-c) := by
  rw [neutralTest, pureTest, add_assoc]
  congr 1
  rw [lockTest, add_right_comm, taps_eq]
  rw [NeutralSubstitution.Signals.taps, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs =>
    rw [Fintype.sum_sum_type]
    lhs; rw [Fintype.sum_sum_type]
  simp only [resp_pure]
  simp only [Act.pure, Act.xOnly, pureH, Sum.elim_inl, Sum.elim_inr, add_zero,
    ← add_sub_assoc]
  rfl
theorem flagTaps_eq (U t : ℝ) (v : FinPlace K) :
    (S.signals t).flagTaps (s.flag v) =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => flagVal s v (S.X j x) i)
        (S.d j.1 + flagH s U t v (.inr i)) := by
  unfold NeutralSubstitution.Signals.flagTaps
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [flagVal, zsmul_eq_mul]
  refine congrArg (Test.tap _) ?_
  fin_cases i <;> simp [signals, flagH] <;> ring
theorem lockTest_taps (U : ℝ) : (S.lockTest U).Taps := by
  simp [lockTest, ask, Test.Taps]
theorem neutralTest_pure (U : ℝ) : (S.neutralTest U).Pure :=
  (Test.all_add ..).mpr ⟨S.marks_pure, (S.lockTest_taps U).pure⟩
theorem fee_neutralTest (U : ℝ) : (S.neutralTest U).fee = S.marks.fee := by
  rw [neutralTest, map_add, (S.lockTest_taps U).fee, add_zero]
theorem archive_pure : S.archive.Pure :=
  (Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps _).pure⟩
theorem archivePlus_pure (m : ℕ) (H : ℝ) : (S.archivePlus m H).Pure :=
  (Test.all_add ..).mpr ⟨S.archive_pure, (S.reserve_taps _ _ _).pure⟩
theorem fee_archivePlus (m : ℕ) (H : ℝ) : (S.archivePlus m H).fee = S.oldMarks.fee := by
  rw [archivePlus, archive, map_add, map_add, (S.taps_taps _).fee,
    (S.reserve_taps _ _ _).fee, add_zero, add_zero]
section Splice
open Cone
def splice (x y : S.P.Assign) : S.P.Assign
  | (a, .inl i) => x (a,.inl i)
  | (a, .inr i) => y (a,.inr i)
omit [Fintype A] in
@[simp] theorem splice_splice (x y : S.P.Assign) :
    S.splice (S.splice x y) (S.splice y x) = x := by
  funext ⟨a, i⟩
  cases i <;> rfl
def swapZ : Equiv.Perm (S.P.Assign × S.P.Assign) where
  toFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  invFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  left_inv p := by simp
  right_inv p := by simp
theorem splice_rel {I : Sector} {x x' y y' : S.P.Assign}
    (hx : S.P.env.rel I x x') (hy : S.P.env.rel I y y') :
    S.P.env.rel I (S.splice x y) (S.splice x' y') := by
  rintro ⟨a, i|i⟩
  · exact hx (a,.inl i)
  · exact hy (a,.inr i)
theorem swapZ_isIso :
    (S.P.env.prod S.P.env).IsIso (S.P.env.prod S.P.env) S.swapZ := by
  rw [Env.isIso_iff]
  constructor <;> exact fun _ _ _ h => ⟨S.splice_rel h.1 h.2, S.splice_rel h.2 h.1⟩
@[simp] theorem X_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.X j (S.splice x y) = S.X j x := rfl
@[simp] theorem Z_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.Z j (S.splice x y) = S.Z j y := rfl
end Splice
end OAI.NumberTheory.Beal.Calibration.State
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.MarkerError
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Real MeasureTheory Profile
open scoped Classical
theorem Angle.mem_leaf_of_double (a : Angle) {D : Band} {r : ℝ} (h : 2*r ∈ D) :
    r ∈ a.leaf D := by
  rw [Band.mem_iff, leaf_lo, leaf_hi]
  constructor
  · linarith [h.1, mul_pos a.pos D.pos]
  · linarith [h.2, mul_pos a.pos D.hi_pos]
namespace Echo
def depth (D : Band) (p : Nat.Primes) : ℝ :=
  2 / D.lo * (log p.val / p.val)
def profile (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if 2*r ∈ E ∧ 2*r/(κ*p.val) ∈ D then κ * log p.val / r else 0
def amount (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) : ℝ :=
  ∫ r, profile D κ E p r ∂logHaar
theorem p_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
theorem logp_pos (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)
variable (D : Band) {κ : ℝ} (hk : 0 < κ) (E : Band) (p : Nat.Primes)
theorem depth_pos : 0 < depth D p :=
  mul_pos (div_pos zero_lt_two D.pos) (div_pos (logp_pos p) (p_pos p))
theorem depth_le : depth D p ≤ 2 / D.lo :=
  mul_le_of_le_one_right (div_pos zero_lt_two D.pos).le ((div_le_one (p_pos p)).mpr
    ((log_le_sub_one_of_pos (p_pos p)).trans (sub_le_self _ zero_le_one)))
include hk
theorem profile_nonneg (r : ℝ) : 0 ≤ profile D κ E p r := by
  unfold profile
  split
  · rename_i h
    have : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    exact (div_pos (mul_pos hk (logp_pos p)) this).le
  · exact le_refl 0
theorem le_depth (r : ℝ) : profile D κ E p r ≤ depth D p := by
  unfold profile
  split
  · rename_i h
    have hp := p_pos p
    have hr : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    have x := (le_div_iff₀ (mul_pos hk hp)).mp h.2.1
    rw [depth, div_mul_div_comm, div_le_div_iff₀ hr (mul_pos D.pos hp)]
    have := logp_pos p
    linear_combination log p.val * x
  · exact (depth_pos D p).le
theorem le_old (a : Angle) (r : ℝ) :
    profile D κ E p r ≤ (a.leaf E).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf E
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p r)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right (fun he => h (a.mem_leaf_of_double he.1))]
theorem le_new (a : Angle) (r : ℝ) :
    profile D κ E p (p.val * r) ≤ (a.leaf (D.scale κ hk)).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf (D.scale κ hk)
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p _)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right]
    intro he
    apply h
    apply a.mem_leaf_of_double
    have := p_pos p
    rw [Band.mem_scale,
      show 2*r/κ = 2*(p.val*r)/(κ*p.val) by field_simp]
    exact he.2
theorem low {r : ℝ} (hr : 0 < r) :
    r * profile D κ E p r ≤ κ * log p.val := by
  unfold profile
  split
  · rw [mul_div_cancel₀ _ hr.ne']
  · rw [mul_zero]
    exact (mul_pos hk (logp_pos p)).le
theorem window : Window 0 (profile D κ E p) := by
  have he : IsBand {r : ℝ | 2*r ∈ E} := E.isBand.dilate zero_lt_two
  refine he.window ?_ ?_ (fun r _ => profile_nonneg D hk E p r)
    _ (fun r _ => le_depth D hk E p r)
  · have hd : MeasurableSet {r : ℝ | 2*r/(κ*p.val) ∈ D} :=
      D.measurableSet.preimage (show Measurable (fun r => 2*r/(κ*p.val)) by fun_prop)
    exact Measurable.ite (he.measurable.inter hd)
      (measurable_const.div measurable_id') measurable_const
  · exact fun _ _ h => ite_eq_right fun h' => h h'.1
private theorem rescale (u : ℝ) :
    profile D κ E p (κ*p.val/2*u) =
      if p.val*(κ*u) ∈ E ∧ u ∈ D then log p.val / p.val * (2 * u⁻¹) else 0 := by
  have := p_pos p
  rw [profile, show 2*(κ*p.val/2*u)/(κ*p.val) = u by field_simp,
    show 2*(κ*p.val/2*u) = p.val*(κ*u) by ring]
  split
  · rename_i h
    have := D.mem_pos h.2
    field_simp
  · rfl
theorem sum_amount (s : Finset Nat.Primes) (B : ℝ)
    (hs : ∀ u ∈ D, B ≤ ∑ p ∈ s.filter (fun p => p.val*(κ*u) ∈ E), log p.val / p.val) :
    B * (2 * D.width) ≤ ∑ p ∈ s, amount D κ E p := by
  let f (p : Nat.Primes) (u : ℝ) := profile D κ E p (κ*p.val/2*u)
  have hc (p : Nat.Primes) : 0 < κ*p.val/2 := div_pos (mul_pos hk (p_pos p)) zero_lt_two
  have hi (p : Nat.Primes) (_ : p ∈ s) : Integrable (f p) logHaar :=
    (logHaar_integrable_mul (hc p) _).mpr
      (by simpa only [sub_zero] using (window D hk E p).logIntegrable)
  calc
    _ = ∫ u, (D : Set ℝ).indicator (fun u => B * (2*u⁻¹)) u ∂logHaar := by
      rw [integral_indicator D.measurableSet, integral_const_mul, integral_const_mul,
        D.integral_inv]
    _ ≤ ∫ u, ∑ p ∈ s, f p u ∂logHaar := by
      refine integral_mono ((integrable_indicator_iff D.measurableSet).mpr
        ((D.integrable_inv.const_mul _).const_mul _)) (integrable_finsetSum s hi) ?_
      intro u
      by_cases hu : u ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hu]
        have := D.mem_pos hu
        refine (mul_le_mul_of_nonneg_right (hs u hu) (by positivity)).trans_eq ?_
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [f, rescale D hk, show u ∈ D from hu, and_true]
      · rw [Set.indicator_of_notMem hu]
        exact Finset.sum_nonneg fun p _ => profile_nonneg D hk E p _
    _ = _ := by
      rw [integral_finsetSum s hi]
      exact Finset.sum_congr rfl fun p _ => logHaar_integral_mul (hc p) (profile D κ E p)
end Echo
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
section
section
noncomputable section
open Real Filter
open scoped Classical
namespace OAI.NumberTheory.Beal.PrimeEstimate
lemma finite_log_le (x : ℝ) : {p : Nat.Primes | log p.val ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊exp x⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p (hp : log p.val ≤ x)
  exact Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp)
def primes (x : ℝ) : Finset Nat.Primes :=
  (finite_log_le x).toFinset
lemma mem_primes {x : ℝ} {p : Nat.Primes} :
    p ∈ primes x ↔ log p.val ≤ x := by
  simp [primes]
structure Result : Prop where
  theta : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ primes x, log p.val) - exp x| ≤ exp (x - c * √x)
  mertens : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
      (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
      (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
      |(∑ p ∈ s, log p.val / p.val) - (y - x)| ≤ exp (-c * √x)
  exists_prime : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ p : Nat.Primes, x < log p.val ∧ log p.val < x + exp (-c * √x)
end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.PrimeErrors
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Real OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
namespace Echo
def primes (u w : ℝ) : Finset Nat.Primes :=
  (PrimeEstimate.primes w).filter (fun p => u ≤ log p.val ∧ log p.val < w)
theorem mem_primes {u w : ℝ} {p : Nat.Primes} :
    p ∈ primes u w ↔ u ≤ log p.val ∧ log p.val < w := by
  rw [primes, Finset.mem_filter, PrimeEstimate.mem_primes]
  exact ⟨And.right, fun h => ⟨h.2.le,h⟩⟩
def Clear (u ε : ℝ) : Prop :=
  ∀ x y : ℝ, u ≤ x → x ≤ y →
    |(∑ p ∈ primes x y, log p.val / p.val) - (y-x)| ≤ ε
theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∃ c > 0, ∀ᶠ u : ℝ in atTop, ∀ ε ≥ exp (-c * √u), Clear u ε := by
  obtain ⟨c,hc,h⟩ := hp.mertens
  refine ⟨c,hc, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h] with u hu ε he x y hx hxy
  refine (hu x hx y hxy _
    (fun _ a b => mem_primes.mpr ⟨a.le,b⟩)
    (fun _ h => ⟨(mem_primes.mp h).1, (mem_primes.mp h).2.le⟩)).trans ?_
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx)
    (neg_nonpos.mpr hc.le))).trans he
variable {u w ε : ℝ} (D : Band)
theorem Clear.sum_depth (h : Clear u ε) (hle : u ≤ w) :
    ∑ p ∈ primes u w, depth D p ≤ (2 / D.lo) * (w-u+ε) := by
  simp only [depth, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two D.pos).le
  exact sub_le_iff_le_add'.mp (le_of_abs_le (h u w le_rfl hle))
private theorem mem_log {E : Band} (p : Nat.Primes) {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) :
    p.val * (κ*t) ∈ E ↔
      log E.lo - (log κ + log t) ≤ log p.val ∧ log p.val < log E.hi - (log κ + log t) := by
  have hx := mul_pos (p_pos p) (mul_pos hk ht)
  rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
    log_mul (p_pos p).ne' (mul_pos hk ht).ne', log_mul hk.ne' ht.ne',
    sub_le_iff_le_add, lt_sub_iff_add_lt]
theorem Clear.sum_amount (h : Clear u ε) {κ : ℝ} (hk : 0 < κ) (E : Band)
    (hlo : u ≤ log (E.lo/κ) - log D.hi)
    (hhi : log (E.lo/κ) - log D.lo + E.len ≤ w) :
    (E.len - ε) * (2 * D.width) ≤ ∑ p ∈ primes u w, amount D κ E p := by
  apply Echo.sum_amount D hk
  intro t ht
  let x := log E.lo - (log κ + log t)
  let y := log E.hi - (log κ + log t)
  have he : y-x = E.len := by rw [E.len_eq]; dsimp [x,y]; ring
  have ht0 := D.mem_pos ht
  rw [log_div E.pos.ne' hk.ne'] at hlo hhi
  rw [E.len_eq] at hhi
  have hx : u ≤ x := by dsimp [x]; linarith [log_le_log ht0 ht.2.le]
  have hy : y ≤ w := by dsimp [y]; linarith [log_le_log D.pos ht.1]
  rw [show ((primes u w).filter (fun p => p.val * (κ*t) ∈ E)) = primes x y by
    ext p
    rw [Finset.mem_filter, mem_log p hk ht0, mem_primes, mem_primes]
    exact ⟨And.right, fun H => ⟨⟨hx.trans H.1, H.2.trans_le hy⟩,H⟩⟩, ← he]
  have hxy : x ≤ y := sub_nonneg.mp (he.ge.trans' E.len_pos.le)
  apply sub_le_comm.mp
  exact le_of_abs_le (by rw [abs_sub_comm]; exact h x y hx hxy)
end Echo
namespace Calibration.State
open Spectral
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A] (S : State s q A)
def rebate (p : Nat.Primes) : ℝ :=
  2 * 𝔼 x : A, ∑ z : S.old x, Echo.amount s.band S.κ z.1.band p
theorem Regular.sum_rebate {S : State s q A} {g : Rate} {δ : ℝ}
    (hr : S.Regular g δ) {u w ε : ℝ} (hc : Echo.Clear u ε)
    (hlo : u ≤ g.r 49000 - log s.band.hi)
    (hhi : g.r 70000 - log s.band.lo + s.band.len ≤ w) :
    4 * s.band.width * (s.band.len - ε) * S.h ≤
      ∑ p ∈ Echo.primes u w, S.rebate p := by
  let m := (s.band.len - ε) * (2 * s.band.width)
  rw [show 4 * s.band.width * (s.band.len - ε) * S.h = 2 * (S.h * m) by dsimp [m]; ring]
  simp only [rebate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [h, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have hl := hr.len x z Multiset.coe_mem
  obtain ⟨ha,hb⟩ := hr.freq x z Multiset.coe_mem
  have hp := div_pos z.1.band.pos S.κ_pos
  rw [← le_log_iff_exp_le hp] at ha
  rw [← log_le_iff_le_exp hp] at hb
  dsimp only [m]
  rw [← hl]
  apply hc.sum_amount _ S.κ_pos
  · exact hlo.trans (sub_le_sub_right ha _)
  · rw [hl]
    exact (add_le_add (sub_le_sub_right hb _) le_rfl).trans hhi
end Calibration.State
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Comparison
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open WindowPrice Spectral Calibration NumberField Real OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
structure Covers (s : Input K) (small : Finset (FinPlace K)) : Prop where
  flag (v) : v ∉ small → (s.flag v).Null
  delta (v) : v ∉ small → s.δ v = 0
  disc (v) : v ∉ small → v.abv (discr K) = 1
structure Scene (s : Input K) where
  small : Finset (FinPlace K)
  covers : Covers s small
  t : ℝ
  U : ℝ
  width_lt : s.band.width < t
  t_lt : t < U
  flag_lt (v) : (s.flag v).w / 2 < t
  flag_add_lt (v) : t + (s.flag v).w / 2 < U
  low : ℝ
  low_pos : 0 < low
  loss : FinPlace K → ℝ
  M : ℕ
  M_pos : 0 < M
variable {s : Input K}
def Scene.gain (z : Scene s) (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K *
    (2 * s.band.len * z.t + (s.flag v).psi s.band + 2 * s.band.width * s.δ v) -
    2 * s.band.width * log (v.abv (discr K)) -
    4 * z.loss v
variable {q : ℕ} {A : Type}
structure Ready (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ) : Prop where
  q_pos : 0 < q
  m_pos : 0 < m
  dvd : z.M ∣ m
  basal (x : A) : 0 ≤ S.d x
  top (x : A) : 4 * (S.d x + z.U) ≤ S.top
  ceil (x : A) : S.d x + z.U ≤ H
  len (x : A) (a : Slot K) : a ∈ S.old x → a.band.len = s.band.len
  low_le : z.low ≤ S.top
  far_le : 2 / s.band.lo ≤ S.top
variable [Fintype A]
def capAt (S : State s q A) (l : ℝ) : ℝ :=
  2 * (s.band.len + 3 * S.P.angle.η) * l *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)
def shallow (S : State s q A) (l : ℝ) : Test K S.P.env :=
  S.marks.scale (l / S.top)
structure Record (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ)
    (C : TestPrice K) (W : FinPlace K → TestPrice K) : Prop where
  neutral (F : Finset (FinPlace K)) : Disjoint z.small F →
    (∑ v ∈ z.small, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.flagTest z.U z.t v))) +
      (∑ v ∈ F, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.pureTest z.U z.t))) ≤
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom
  archive (v) :
    S.cost (W v) S.archive ≤ S.cost C S.archive
  archivePlus (v : FinPlace K) :
    v.place.weight * (S.cost C (S.archivePlus m H) -
      S.cost (W v) (S.archivePlus m H)) ≤ S.κ * S.oldMarks.fee / S.denom
  recession (v) (T : Test K S.P.env) : T.Taps → ∀ l : ℝ, 0 ≤ l → l ≤ S.top →
    S.cost (W v) (S.marks + T) ≤ S.cost (W v) (shallow S l) +
      (1 - l / S.top) * S.cost C (S.marks + T) + (l / S.top) * S.cost C T
  near (v) : v ∈ z.small →
    S.cost (W v) (shallow S z.low) ≤ capAt S z.low - 4 * z.loss v
  far (v) : v ∉ z.small →
    S.cost (W v) (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime
  exchange (v) : v ∈ z.small →
    S.cost (W v) (S.flagTest z.U z.t v) +
      S.cost (W v) (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost (W v) (S.mixTest z.U z.t v) + S.cost (W v) S.archive
def Source (s : Input K) (C : TestPrice K) : Prop :=
  ∃ z : Scene s,
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A) (m : ℕ) (H : ℝ),
      Ready z S m H → ∃ W, Record z S m H C W
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.Asymptotic
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Beal
variable {ι : Type*} (u : Ultrafilter ι)
private def vanishing : Submodule ℝ (ι → ℝ) := {
  carrier := {f | Tendsto f u (𝓝 0)}
  zero_mem' := tendsto_const_nhds, add_mem' {f g} hf hg := by
    show Tendsto (fun i => f i + g i) u (𝓝 0)
    simpa using Tendsto.add hf hg
  smul_mem' c f hf := by
    show Tendsto (fun i => c * f i) u (𝓝 0)
    simpa using Tendsto.const_mul c hf }
def Asymptotic := (ι → ℝ) ⧸ vanishing u
namespace Asymptotic
instance : AddCommGroup (Asymptotic u) := inferInstanceAs (AddCommGroup (_ ⧸ vanishing u))
instance : Module ℝ (Asymptotic u) := inferInstanceAs (Module ℝ (_ ⧸ vanishing u))
def mk : (ι → ℝ) →ₗ[ℝ] Asymptotic u := (vanishing u).mkQ
theorem mk_surjective : Function.Surjective (mk u) := (vanishing u).mkQ_surjective
def const : ℝ →ₗ[ℝ] Asymptotic u := (mk u).comp (LinearMap.pi fun _ => .id)
theorem mk_const (a : ℝ) : mk u (fun _ => a) = const u a := by rw [const]; rfl
variable {u} {f g : ι → ℝ} {a b : ℝ}
theorem mk_eq :
    mk u f = mk u g ↔ Tendsto (fun i => f i - g i) u (𝓝 0) :=
  Submodule.Quotient.eq _ (x := f) (y := g)
theorem mk_eq_const : mk u f = const u a ↔ Tendsto f u (𝓝 a) := by
  rw [← mk_const, mk_eq, tendsto_sub_nhds_zero_iff]
theorem mk_eq_zero : mk u f = 0 ↔ Tendsto f u (𝓝 0) := by
  simpa using mk_eq_const (u := u) (f := f) (a := 0)
theorem mk_congr (h : f =ᶠ[u] g) : mk u f = mk u g := by
  apply mk_eq.mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [hi]
@[simp]
theorem const_inj : const u a = const u b ↔ a = b := by
  constructor
  · rw [← mk_const u a, mk_eq_const]
    exact tendsto_nhds_unique tendsto_const_nhds
  · exact congrArg _
@[simp]
theorem const_eq_zero : const u a = 0 ↔ a = 0 := by
  simpa only [map_zero] using const_inj (u := u) (a := a) (b := 0)
def rep (x : Asymptotic u) : ι → ℝ := (mk_surjective u x).choose
@[simp]
theorem mk_rep (x : Asymptotic u) : mk u x.rep = x := (mk_surjective u x).choose_spec
private def Pre (u : Ultrafilter ι) (f g : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε
private theorem pre_eq (h : mk u f = mk u g) : Pre u f g := by
  intro ε hε
  filter_upwards [(mk_eq.mp h).eventually (ge_mem_nhds hε)] with i hi
  change f i - g i ≤ ε at hi
  linarith
private theorem pre_ev (h : f ≤ᶠ[u] g) : Pre u f g := by
  intro ε hε
  filter_upwards [h] with i hi
  linarith
private theorem Pre.trans {k : ι → ℝ} (h : Pre u f g) (h' : Pre u g k) : Pre u f k := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
  linarith
instance : LinearOrder (Asymptotic u) where
  le x y := Pre u x.rep y.rep
  le_refl _ := pre_eq rfl
  le_trans _ _ _ := Pre.trans
  le_antisymm x y h h' := by
    rw [← mk_rep x, ← mk_rep y]
    apply mk_eq.mpr
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  le_total x y := by
    have : x.rep ≤ᶠ[u] y.rep ∨ y.rep ≤ᶠ[u] x.rep :=
      Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
    exact this.imp pre_ev pre_ev
  toDecidableLE := Classical.decRel _
theorem mk_le :
    mk u f ≤ mk u g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε := by
  change Pre u _ _ ↔ Pre u f g
  exact ⟨fun h => ((pre_eq (mk_rep _).symm).trans h).trans (pre_eq (mk_rep _)),
    fun h => ((pre_eq (mk_rep _)).trans h).trans (pre_eq (mk_rep _).symm)⟩
theorem mk_mono (h : f ≤ᶠ[u] g) : mk u f ≤ mk u g :=
  mk_le.mpr (pre_ev h)
theorem monotone_mk : Monotone (mk u) :=
  fun _ _ h => mk_mono (Eventually.of_forall h)
theorem mk_lt :
    mk u f < mk u g ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in u, f i + ε < g i := by
  rw [← not_le, mk_le]
  push Not
  simp only
theorem mk_lt_eventually (h : mk u f < mk u g) : ∀ᶠ i in u, f i < g i := by
  obtain ⟨ε, hε, hm⟩ := mk_lt.mp h
  filter_upwards [hm] with i hi
  linarith
instance : IsOrderedAddMonoid (Asymptotic u) :=
  { add_le_add_left x y h z := by
      obtain ⟨f, rfl⟩ := mk_surjective _ x
      obtain ⟨g, rfl⟩ := mk_surjective _ y
      obtain ⟨k, rfl⟩ := mk_surjective _ z
      rw [← map_add, ← map_add, mk_le]
      intro ε hε
      filter_upwards [mk_le.mp h ε hε] with i hi
      simp only [Pi.add_apply]
      linarith }
private theorem smul_pos_aux (ha : 0 < a) (x : Asymptotic u) (hx : 0 < x) : 0 < a • x := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← map_zero (mk u), mk_lt] at hx
  obtain ⟨ε, hε, hm⟩ := hx
  rw [← map_smul, ← map_zero (mk u), mk_lt]
  refine ⟨a * ε, mul_pos ha hε, ?_⟩
  filter_upwards [hm] with i hi
  simpa using mul_lt_mul_of_pos_left hi ha
instance : IsStrictOrderedModule ℝ (Asymptotic u) where
  smul_lt_smul_of_pos_left _ ha _ _ h := by
    rw [← sub_pos, ← smul_sub]
    exact smul_pos_aux ha _ (sub_pos.mpr h)
  smul_lt_smul_of_pos_right _ hx _ _ h := by
    rw [← sub_pos, ← sub_smul]
    exact smul_pos_aux (sub_pos.mpr h) _ hx
theorem const_strictMono : StrictMono (const u) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ (fun h => hab.ne (const_inj.mp h))
  rw [← mk_const, ← mk_const]
  exact monotone_mk fun _ => hab.le
@[simp]
theorem const_le : const u a ≤ const u b ↔ a ≤ b := const_strictMono.le_iff_le
@[simp]
theorem const_lt : const u a < const u b ↔ a < b := const_strictMono.lt_iff_lt
@[simp]
theorem const_nonneg : 0 ≤ const u a ↔ 0 ≤ a := by rw [← map_zero (const u), const_le]
@[simp]
theorem const_nonpos : const u a ≤ 0 ↔ a ≤ 0 := by rw [← map_zero (const u), const_le]
@[simp]
theorem const_pos : 0 < const u a ↔ 0 < a := by rw [← map_zero (const u), const_lt]
instance : Nontrivial (Asymptotic u) :=
  ⟨⟨_, _, (const_pos.mpr one_pos).ne⟩⟩
theorem const_max (x y : ℝ) :
    const u (max x y) = max (const u x) (const u y) :=
  const_strictMono.monotone.map_max
theorem const_min (x y : ℝ) :
    const u (min x y) = min (const u x) (const u y) :=
  const_strictMono.monotone.map_min
theorem const_abs (x : ℝ) : const u |x| = |const u x| := by
  simp only [abs_eq_max_neg, const_max, map_neg]
theorem mk_max (f g : ι → ℝ) :
    mk u (fun i => max (f i) (g i)) = max (mk u f) (mk u g) := by
  have : f ≤ᶠ[u] g ∨ g ≤ᶠ[u] f :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases this with h|h
  · rw [max_eq_right (mk_mono h)]
    exact mk_congr (h.mono fun _ => max_eq_right)
  · rw [max_eq_left (mk_mono h)]
    exact mk_congr (h.mono fun _ => max_eq_left)
theorem mk_min (f g : ι → ℝ) :
    mk u (fun i => min (f i) (g i)) = min (mk u f) (mk u g) := by
  have : f ≤ᶠ[u] g ∨ g ≤ᶠ[u] f :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases this with h|h
  · rw [min_eq_left (mk_mono h)]
    exact mk_congr (h.mono fun _ => min_eq_left)
  · rw [min_eq_right (mk_mono h)]
    exact mk_congr (h.mono fun _ => min_eq_right)
theorem mk_abs (f : ι → ℝ) : mk u (fun i => |f i|) = |mk u f| := by
  simpa only [abs_eq_max_neg, map_neg, Pi.neg_apply] using (mk_max (u := u) f (-f))
variable {x y : Asymptotic u}
theorem le_of_forall_le_add_const (h : ∀ ε : ℝ, 0 < ε → x ≤ y + const u ε) : x ≤ y := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  obtain ⟨g, rfl⟩ := mk_surjective _ y
  apply mk_le.mpr
  intro ε hε
  specialize h _ (half_pos hε)
  rw [← mk_const, ← map_add, mk_le] at h
  filter_upwards [h _ (half_pos hε)] with i hi
  simp only [Pi.add_apply] at hi
  linarith
theorem eq_of_forall_abs_sub_le_const (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ const u ε) : x = y := by
  have : |x - y| ≤ 0 := le_of_forall_le_add_const fun ε hε => by simpa using h ε hε
  simpa [sub_eq_zero] using this
theorem exists_eq_const (hx : const u a ≤ x) (hx' : x ≤ const u b) :
    ∃ c : ℝ, x = const u c := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← mk_const, mk_le] at hx hx'
  have : (u.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (a-1) (b+1)) := by
    rw [le_principal_iff]
    change ∀ᶠ i in u, f i ∈ Set.Icc (a-1) (b+1)
    filter_upwards [hx _ one_pos, hx' _ one_pos] with i hi hi'
    exact ⟨by linarith, hi'⟩
  obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (u.map f) this
  exact ⟨c, mk_eq_const.mpr hc⟩
def st : Asymptotic u →ₗ[ℝ] ℝ := (const u).leftInverse
@[simp]
theorem st_const (a : ℝ) : st (const u a) = a :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr const_strictMono.injective) _
theorem const_st (hx : const u a ≤ x) (hx' : x ≤ const u b) :
    const u (st x) = x := by
  obtain ⟨c, rfl⟩ := exists_eq_const hx hx'
  simp
theorem const_st_of_nonneg (hx : 0 ≤ x) (hx' : x ≤ const u b) :
    const u (st x) = x := const_st (a := 0) (by simpa using hx) hx'
theorem const_mul (a b : ℝ) : const u (a*b) = a • const u b :=
  map_smul (const u) a b
theorem mk_add (f g : ι → ℝ) :
    mk u (fun i => f i + g i) = mk u f + mk u g := map_add (mk u) f g
theorem mk_sub (f g : ι → ℝ) :
    mk u (fun i => f i - g i) = mk u f - mk u g := map_sub (mk u) f g
theorem mk_neg (f : ι → ℝ) :
    mk u (fun i => -f i) = -mk u f := map_neg (mk u) f
theorem mk_const_mul (a : ℝ) (f : ι → ℝ) :
    mk u (fun i => a * f i) = a • mk u f := map_smul (mk u) a f
theorem mk_sum {J : Type*} (s : Finset J) (f : J → ι → ℝ) :
    mk u (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, mk u (f j) := by
  rw [← map_sum]
  simp [← Finset.sum_apply]
end Asymptotic
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Asymptotic.Iteration
section
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Beal
variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)
def tensor : Ultrafilter (ι × κ) :=
  u.bind fun i => v.map (Prod.mk i)
theorem eventually_tensor {p : ι × κ → Prop} :
    (∀ᶠ ik in tensor u v, p ik) ↔ ∀ᶠ i in u, ∀ᶠ k in v, p (i,k) := Iff.rfl
namespace Asymptotic
private theorem iterMono {f g : ι × κ → ℝ}
    (h : ∀ᶠ i in u, mk v (fun k => f (i,k)) ≤ mk v (fun k => g (i,k))) :
    mk (tensor u v) f ≤ mk (tensor u v) g :=
  mk_le.mpr fun ε hε => (eventually_tensor ..).mpr (h.mono fun _ hi => mk_le.mp hi ε hε)
private theorem iterEq {f g : ι × κ → ℝ}
    (h : ∀ i, mk v (fun k => f (i,k)) = mk v (fun k => g (i,k))) :
    mk (tensor u v) f = mk (tensor u v) g :=
  le_antisymm (iterMono _ _ (.of_forall fun i => (h i).le))
    (iterMono _ _ (.of_forall fun i => (h i).ge))
def pack : (ι → Asymptotic v) →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun x := mk (tensor u v) fun ik => (x ik.1).rep ik.2
  map_add' x y := by
    rw [← map_add]
    apply iterEq
    intro i
    simp [mk_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    apply iterEq
    intro i
    simp [mk_const_mul]
theorem pack_mk (f : ι → κ → ℝ) :
    pack u v (fun i => mk v (f i)) = mk (tensor u v) (fun ik => f ik.1 ik.2) :=
  iterEq _ _ (fun i => mk_rep (mk v (f i)))
theorem pack_surjective : Function.Surjective (pack u v) := by
  rintro z
  obtain ⟨f, rfl⟩ := mk_surjective _ z
  exact ⟨_, pack_mk u v (fun i k => f (i,k))⟩
@[simp]
theorem pack_const_const (a : ℝ) :
    pack u v (fun _ => const v a) = const _ a := by
  simp_rw [← mk_const, pack_mk]
variable {u v} {x y : ι → Asymptotic v}
theorem pack_mono (h : x ≤ᶠ[u] y) : pack u v x ≤ pack u v y :=
  iterMono _ _ (by simp; exact h)
theorem pack_congr (h : x =ᶠ[u] y) : pack u v x = pack u v y :=
  le_antisymm (pack_mono h.le) (pack_mono h.ge)
theorem monotone_pack : Monotone (pack u v) := fun _ _ h => pack_mono (.of_forall h)
theorem pack_add (x y : ι → Asymptotic v) :
    pack u v (fun i => x i + y i) = pack u v x + pack u v y := map_add (pack u v) x y
theorem pack_sub (x y : ι → Asymptotic v) :
    pack u v (fun i => x i - y i) = pack u v x - pack u v y := map_sub (pack u v) x y
theorem pack_sum {J : Type*} (s : Finset J) (f : J → ι → Asymptotic v) :
    pack u v (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, pack u v (f j) := by
  rw [← map_sum]; simp [← Finset.sum_apply]
theorem pack_lt_eventually (h : pack u v x < pack u v y) : ∀ᶠ i in u, x i < y i :=
  (Ultrafilter.eventually_or.mp (.of_forall fun i => lt_or_ge (x i) (y i))).resolve_right
    (fun hh => h.not_ge (pack_mono hh))
theorem pack_le :
    pack u v x ≤ pack u v y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, x i ≤ y i + const v ε := by
  constructor
  · intro h ε hε
    have hh : pack u v x < pack u v (y + fun _ => const v ε) := by
      rw [map_add, pack_const_const]
      exact h.trans_lt (lt_add_of_pos_right _ (const_pos.mpr hε))
    exact (pack_lt_eventually hh).mono fun _ hi => hi.le
  · intro h
    apply le_of_forall_le_add_const
    intro ε hε
    rw [← pack_const_const, ← map_add]
    exact pack_mono (h ε hε)
theorem pack_max (x y : ι → Asymptotic v) :
    pack u v (fun i => max (x i) (y i)) = max (pack u v x) (pack u v y) := by
  have : x ≤ᶠ[u] y ∨ y ≤ᶠ[u] x :=
    Ultrafilter.eventually_or.mp (.of_forall fun _ => le_total _ _)
  rcases this with h|h
  · rw [max_eq_right (pack_mono h)]
    exact pack_congr (h.mono fun _ => max_eq_right)
  · rw [max_eq_left (pack_mono h)]
    exact pack_congr (h.mono fun _ => max_eq_left)
theorem pack_abs (x : ι → Asymptotic v) :
    pack u v (fun i => |x i|) = |pack u v x| := by
  simpa only [abs_eq_max_neg, Pi.neg_apply, map_neg] using pack_max (u := u) x (-x)
theorem pack_eq :
    pack u v x = pack u v y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, |x i - y i| ≤ const v ε := by
  simp_rw [abs_sub_le_iff, sub_le_iff_le_add', eventually_and, forall_and]
  rw [← pack_le, ← pack_le, le_antisymm_iff]
variable (u v)
theorem pack_const_le {f g : ι → ℝ} :
    pack u v (fun i => const v (f i)) ≤ pack u v (fun i => const v (g i)) ↔
    mk u f ≤ mk u g := by
  simp_rw [pack_le, mk_le, ← map_add, const_le]
private def outerFn (z : Asymptotic u) : Asymptotic (tensor u v) :=
  pack u v (fun i => const v (z.rep i))
private theorem outerFn_mk (f : ι → ℝ) :
    outerFn u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := by
  have : outerFn u v (mk u f) = pack u v (fun i => const v (f i)) := by
    rw [outerFn, le_antisymm_iff, pack_const_le, pack_const_le, mk_rep]
    exact ⟨le_rfl, le_rfl⟩
  simp_rw [this, ← mk_const, pack_mk]
def outer : Asymptotic u →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun := outerFn u v
  map_add' z t := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    obtain ⟨g,rfl⟩ := mk_surjective _ t
    rw [← map_add, outerFn_mk, outerFn_mk, outerFn_mk, ← map_add]
    rfl
  map_smul' c z := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    rw [← map_smul, outerFn_mk, outerFn_mk, ← map_smul]
    rfl
theorem outer_mk (f : ι → ℝ) :
    outer u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := outerFn_mk ..
theorem pack_const (f : ι → ℝ) :
    pack u v (fun i => const v (f i)) = outer u v (mk u f) := by
  simp_rw [← mk_const, pack_mk, outer_mk]
@[simp]
theorem outer_const (a : ℝ) :
    outer u v (const u a) = const _ a := by simp_rw [← mk_const, outer_mk]
variable {u v} {z t : Asymptotic u}
@[simp]
theorem outer_le : outer u v z ≤ outer u v t ↔ z ≤ t := by
  change outerFn .. ≤ outerFn .. ↔ _
  rw [outerFn, outerFn, pack_const_le, mk_rep, mk_rep]
@[simp]
theorem outer_inj : outer u v z = outer u v t ↔ z = t := by
  rw [le_antisymm_iff, outer_le, outer_le, ← le_antisymm_iff]
theorem strictMono_outer : StrictMono (outer u v) :=
  fun _ _ h => lt_of_not_ge (fun hh => h.not_ge (outer_le.mp hh))
theorem outer_abs (z : Asymptotic u) : outer u v |z| = |outer u v z| := by
  rw [abs_eq_max_neg, strictMono_outer.monotone.map_max, map_neg, ← abs_eq_max_neg]
end Asymptotic
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Cone.PriceModel
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis
structure PriceAt (K : Type) [Field K] where
  av : AbsoluteValue K ℝ
  price : PlanePrice av
  onto : ∀ x : ℝ, 0 < x → ∃ a, av a = x
structure PriceModel where
  K : Type
  [field : Field K]
  core : PriceAt K
instance (L : PriceModel) : Field L.K := L.field
namespace PriceAt
variable {K : Type} [Field K] (p : PriceAt K)
theorem ultra : IsNonarchimedean p.av := p.price.ultra
def int : Subring K := {
  carrier := {a | p.av a ≤ 1}
  one_mem' := (map_one p.av).le
  mul_mem' {a b} ha hb := (map_mul p.av a b).le.trans <| (mul_le_of_le_one_left (p.av.nonneg _) ha).trans hb
  zero_mem' := (map_zero p.av).le.trans zero_le_one, add_mem' {a b} ha hb := (p.ultra a b).trans (max_le ha hb)
  neg_mem' {a} ha := (p.av.map_neg a).le.trans ha }
theorem mem_int {a : K} : a ∈ p.int ↔ p.av a ≤ 1 := Iff.rfl
abbrev lab : PriceModel := ⟨K, p⟩
end PriceAt
namespace PriceModel
variable (L : PriceModel)
abbrev av : AbsoluteValue L.K ℝ := L.core.av
abbrev price : PlanePrice L.av := L.core.price
abbrev int : Subring L.K := L.core.int
theorem onto : ∀ x : ℝ, 0 < x → ∃ a, L.av a = x := L.core.onto
theorem ultra : IsNonarchimedean L.av := L.core.ultra
theorem mem_int {a : L.K} : a ∈ L.int ↔ L.av a ≤ 1 := Iff.rfl
end PriceModel
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.LocalModel
section
section
namespace OAI.NumberTheory.Beal
noncomputable section
open Cone Filter
namespace LocalModel
open scoped Classical
def ι (B : Type) : Type := ℕ × Finset (ℕ → B)
def U (B : Type) : Ultrafilter (ι B) :=
  (Ultrafilter.of atTop : Ultrafilter (ℕ × Finset (ℕ → B)))
variable {B : Type}
def prec (i : ι B) : ℕ := i.1 + 1
theorem prec_pos (i : ι B) : 0 < prec i := Nat.succ_pos _
theorem eventually_ge_mem (k : ℕ) (s : Finset (ℕ → B)) :
    ∀ᶠ i in U B, k ≤ prec i ∧ s ⊆ i.2 := by
  filter_upwards [show ∀ᶠ (i : ι B) in U B, (k, s) ≤ (i : ℕ × Finset (ℕ → B)) from
    Ultrafilter.of_le (atTop : Filter (ℕ × Finset (ℕ → B))) (eventually_ge_atTop (k, s))] with i hi
  exact ⟨le_trans hi.1 (Nat.le_add_right ..), hi.2⟩
theorem tendsto_prec : Tendsto prec (U B).toFilter atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_mem k ∅).mono fun _ hi => hi.1
end LocalModel
open LocalModel in
structure LocalModel (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    extends PriceAt B where
  av_p_lt : av p.val < 1
  hasQbar : Nonempty (AlgebraicClosure ℚ →+* B)
  O : Subring B
  O_le_int : O ≤ toPriceAt.int
  mem_O_of_lt : ∀ {x}, av x < 1 → x ∈ O
  mem_O_of_alg : ∀ {x}, av x ≤ 1 → IsAlgebraic ℚ x → x ∈ O
  S : ι B → Subring B
  S_le_O : ∀ i, S i ≤ O
  eventually_mem_S_seq : ∀ (x : ℕ → B), (∀ n, x n ∈ O) →
    ∀ᶠ i in U B, x (prec i) ∈ S i
  R : ι B → Type
  [commRing : ∀ i, CommRing (R i)]
  [finite : ∀ i, Finite (R i)]
  π : ∀ i, S i →+* R i
  π_surj : ∀ i, Function.Surjective (π i)
  π_eq_zero : ∀ {i} (x : S i), π i x = 0 ↔ av x ≤ av p.val ^ prec i
instance {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
    (i : LocalModel.ι B) : CommRing (L.R i) := L.commRing i
instance {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
    (i : LocalModel.ι B) : Finite (L.R i) := L.finite i
namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical
theorem mem_O_of_isIntegral (hx : IsIntegral ℤ x) : x ∈ L.O :=
  L.mem_O_of_alg
    (OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral L.ultra hx)
    (hx.tower_top.isAlgebraic)
theorem av_le_one (hx : x ∈ L.O) : L.av x ≤ 1 :=
  L.mem_int.mp (L.O_le_int hx)
theorem av_le_one_of_mem (hx : x ∈ L.S i) : L.av x ≤ 1 :=
  L.av_le_one (L.S_le_O i hx)
theorem eventually_mem_S (hx : x ∈ L.O) : ∀ᶠ i in U B, x ∈ L.S i :=
  L.eventually_mem_S_seq (fun _ => x) fun _ => hx
theorem av_p_pos : 0 < L.av p.val :=
  L.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)
def threshold (i : ι B) : ℝ := L.av p.val ^ prec i
theorem threshold_pos (i : ι B) : 0 < L.threshold i :=
  pow_pos L.av_p_pos _
theorem threshold_lt (i : ι B) : L.threshold i < 1 :=
  pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (prec_pos i).ne'
open scoped Topology in
theorem tendsto_threshold : Tendsto L.threshold (U B) (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt).comp tendsto_prec
theorem π_eq_iff {x y : L.S i} :
    L.π i x = L.π i y ↔ L.av ((x : B) - y) ≤ L.threshold i := by
  rw [← sub_eq_zero, ← map_sub]
  exact L.π_eq_zero (x - y)
instance (i : ι B) : Nontrivial (L.R i) :=
  nontrivial_of_ne (L.π i 1) 0 fun h =>
    (L.threshold_lt i).not_ge (by simpa [threshold] using (L.π_eq_zero _).mp h)
def red (i : ι B) (x : B) : L.R i :=
  if h : x ∈ L.S i then L.π i ⟨x, h⟩ else 0
theorem red_of_mem (hx : x ∈ L.S i) : L.red i x = L.π i ⟨x, hx⟩ :=
  dite_eq_left hx
@[simp] theorem red_coe (x : L.S i) : L.red i x = L.π i x :=
  L.red_of_mem x.property
theorem red_eq_iff (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i x = L.red i y ↔ L.av (x - y) ≤ L.threshold i := by
  rw [L.red_of_mem hx, L.red_of_mem hy]
  exact L.π_eq_iff
@[simp] theorem red_zero (i : ι B) : L.red i 0 = 0 :=
  (L.red_of_mem (L.S i).zero_mem).trans (map_zero (L.π i))
@[simp] theorem red_one (i : ι B) : L.red i 1 = 1 :=
  (L.red_of_mem (L.S i).one_mem).trans (map_one (L.π i))
theorem red_add (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x + y) = L.red i x + L.red i y := by
  rw [L.red_of_mem ((L.S i).add_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_add (L.π i) ⟨x, hx⟩ ⟨y, hy⟩
theorem red_mul (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x * y) = L.red i x * L.red i y := by
  rw [L.red_of_mem ((L.S i).mul_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_mul (L.π i) ⟨x, hx⟩ ⟨y, hy⟩
theorem red_sub (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x - y) = L.red i x - L.red i y := by
  rw [L.red_of_mem ((L.S i).sub_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_sub (L.π i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] theorem red_neg (i : ι B) (x : B) : L.red i (-x) = -L.red i x := by
  by_cases hx : x ∈ L.S i
  · simpa using L.red_sub (L.S i).zero_mem hx
  · simp [red, hx]
theorem red_pow (hx : x ∈ L.S i) (n : ℕ) :
    L.red i (x ^ n) = L.red i x ^ n := by
  rw [L.red_of_mem ((L.S i).pow_mem hx _), L.red_of_mem hx]
  exact map_pow (L.π i) ⟨x, hx⟩ n
@[simp] theorem red_natCast (i : ι B) (n : ℕ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_natCast (L.π i) n)
@[simp] theorem red_intCast (i : ι B) (n : ℤ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_intCast (L.π i) n)
theorem lift_aux (i : ι B) (x : L.R i) :
    ∃ y ∈ L.S i, L.red i y = x ∧ (x = 0 → y = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, (L.S i).zero_mem, (L.red_zero _).trans hx.symm, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := L.π_surj i x
  exact ⟨y, y.property, (L.red_coe y).trans hy, fun h => (hx h).elim⟩
def lift (i : ι B) (x : L.R i) : B := (L.lift_aux i x).choose
theorem lift_mem (x : L.R i) : L.lift i x ∈ L.S i :=
  (L.lift_aux i x).choose_spec.1
theorem lift_av (x : L.R i) : L.av (L.lift i x) ≤ 1 :=
  L.av_le_one_of_mem (L.lift_mem x)
@[simp] theorem red_lift (x : L.R i) : L.red i (L.lift i x) = x :=
  (L.lift_aux i x).choose_spec.2.1
@[simp] theorem lift_zero (i : ι B) : L.lift i 0 = 0 :=
  (L.lift_aux i 0).choose_spec.2.2 rfl
theorem lift_red_sub (hx : x ∈ L.S i) :
    L.av (L.lift i (L.red i x) - x) ≤ L.threshold i :=
  (L.red_eq_iff (L.lift_mem _) hx).mp (L.red_lift _)
end LocalModel
end
end OAI.NumberTheory.Beal
end
end

-- OAI.NumberTheory.Beal.ScaledModel
section
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology
namespace OAI.NumberTheory.Beal
variable {K : Type} [Field K] [NumberField K]
structure ScaledModel (v : FinPlace K) (κ : ℝ) where
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  emb : K →+* B
  I : Type
  u : Ultrafilter I
  lab : I → LocalModel B v.resPrime
  b : I → ℝ
  b_pos : ∀ i, 0 < b i
  t : I → ℝ
  t_pos : ∀ i, 0 < t i
  tendsto_b : Tendsto b u atTop
  tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ)
  bt_eq (hκ : 0 < κ) (i : I) : b i * t i = κ
  av_emb (i : I) (x : K) : (lab i).av (emb x) = v.abv x ^ t i
  emb_mem (x : 𝓞 K) (i : I) (j : LocalModel.ι B) : emb x ∈ (lab i).S j
instance {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) : Field L.B := L.field
instance {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) : CharZero L.B := L.charZero
namespace ScaledModel
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
include L in
theorem nonneg : 0 ≤ κ :=
  ge_of_tendsto' L.tendsto_bt fun i => (mul_pos (L.b_pos i) (L.t_pos i)).le
theorem tendsto_t : Tendsto L.t L.u (𝓝 0) :=
  (L.tendsto_bt.div_atTop L.tendsto_b).congr fun i =>
    mul_div_cancel_left₀ _ (L.b_pos i).ne'
abbrev ι := L.I × LocalModel.ι L.B
abbrev U : Ultrafilter L.ι := tensor L.u (LocalModel.U L.B)
theorem eventually_iff {P : L.ι → Prop} :
    (∀ᶠ j in L.U, P j) ↔ ∀ᶠ i in L.u, ∀ᶠ k in LocalModel.U L.B, P (i,k) := Iff.rfl
theorem eventually_fst {P : L.I → Prop} :
    (∀ᶠ j in L.U.toFilter, P j.1) ↔ (∀ᶠ i in L.u, P i) := by
  rw [L.eventually_iff]
  simp
theorem tendsto_fst : Tendsto Prod.fst L.U.toFilter L.u.toFilter :=
  fun _ => L.eventually_fst.mpr
instance countablyIncomplete : Fact (¬ CountableInterFilter L.U.toFilter) :=
  ⟨(OAI.SetTheory.not_countableInterFilter_iff_exists_tendsto_atTop L.U).mpr
    ⟨_, tendsto_nat_floor_atTop.comp (L.tendsto_b.comp L.tendsto_fst)⟩⟩
theorem map_fst : Filter.map Prod.fst L.U.toFilter = L.u.toFilter :=
  Filter.ext fun _ => L.eventually_fst
variable (j : L.ι)
abbrev R := (L.lab j.1).R j.2
abbrev red : L.B → L.R j := (L.lab j.1).red j.2
def glob : 𝓞 K →+* L.R j :=
  ((L.lab j.1).π j.2).comp <|
    (L.emb.comp (algebraMap _ _)).codRestrict _ fun x => L.emb_mem x _ _
@[simp] theorem red_emb (x : 𝓞 K) : L.red j (L.emb x) = L.glob j x :=
  (L.lab _).red_of_mem (L.emb_mem x _ _)
end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Cone.Family
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
structure Fam (K X : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : X → idx → K
instance {K X : Type} (s : Fam K X) : Finite s.idx := s.finite
namespace Fam
variable {K K' X Y I : Type}
abbrev comap (t : Fam K X) (f : Y → X) : Fam K Y :=
  ⟨t.idx, t.lay, fun y => t.coeff (f y)⟩
abbrev map (t : Fam K X) (f : Plane → Plane) : Fam K X :=
  ⟨t.idx, t.lay.map f, t.coeff⟩
abbrev mapCoeff (t : Fam K X) (f : K → K') : Fam K' X :=
  ⟨t.idx, t.lay, fun x i => f (t.coeff x i)⟩
abbrev unit (K X : Type) [One K] : Fam K X :=
  ⟨Unit, .subsingle .., fun _ _ => 1⟩
abbrev atom [Finite I] (a : Plane) (f : I → X → K) : Fam K X :=
  ⟨I, .atom a I, fun x i => f i x⟩
abbrev basis [Zero K] [One K] [Finite I] (D : Layout Plane I) (e : X → I) : Fam K X :=
  ⟨I, D, fun x i => if e x = i then 1 else 0⟩
abbrev view (K : Type) [Zero K] [One K] [Finite X] (V : View Plane X) : Fam K X :=
  basis V.layout V.encode
abbrev tmul [Mul K] (t u : Fam K X) : Fam K X :=
  ⟨_, t.lay.prod u.lay, fun x p => t.coeff x p.1 * u.coeff x p.2⟩
abbrev tpi [Fintype I] [CommMonoid K] (t : I → Fam K X) : Fam K X :=
  ⟨_, Layout.pi (fun i => (t i).lay), fun x p => ∏ i, (t i).coeff x (p i)⟩
def total [AddCommMonoid K] (t : Fam K X) : t.idx → K :=
  fun i => ∑ᶠ x, t.coeff x i
theorem total_apply [AddCommMonoid K] [Fintype X] (t : Fam K X) (i) :
    t.total i = ∑ x, t.coeff x i := finsum_eq_sum_of_fintype _
variable [CommRing K] {R : Subring K} {t u v : Fam K X}
def Sim (R : Subring K) (t u : Fam K X) : Prop :=
  ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
    ∀ x j, u.coeff x j = ∑ᶠ i, t.coeff x i * f (i,j)
theorem sim_iff [Fintype t.idx] :
    t.Sim R u ↔ ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
      ∀ x j, u.coeff x j = ∑ i, t.coeff x i * f (i,j) := by
  simp only [Sim, finsum_eq_sum_of_fintype]
theorem Sim.trans (h : t.Sim R u) (k : u.Sim R v) : t.Sim R v := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite u.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (t.idx × v.idx) × u.idx) := (p.1.1, p.2)
  let b (p : (t.idx × v.idx) × u.idx) := (p.2, p.1.2)
  have ha : ((t.lay.prod v.lay).prod u.lay).Local (t.lay.prod u.lay) a :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((t.lay.prod v.lay).prod u.lay).Local (u.lay.prod v.lay) b :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro x j
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem sim_pull (e : u.idx → t.idx) (hl : u.lay.Local t.lay e)
    (hc : ∀ x j, u.coeff x j = t.coeff x (e j)) :
    t.Sim R u := by
  let := Fintype.ofFinite t.idx
  refine sim_iff.mpr ⟨_, Layout.pure_eq (t.lay.local_fst u.lay)
    (hl.comp (t.lay.local_snd u.lay)), fun x j => ?_⟩
  simp [hc, apply_ite (fun x : R => (x : K))]
theorem sim_refl (t : Fam K X) : t.Sim R t :=
  sim_pull id (fun _ _ _ h => h) (fun _ _ => rfl)
theorem Sim.comap (h : t.Sim R u) (f : Y → X) : (t.comap f).Sim R (u.comap f) := by
  obtain ⟨k,hk,e⟩ := h
  exact ⟨k,hk,fun y => e (f y)⟩
theorem Sim.map (h : t.Sim R u) (f : Plane → Plane) : (t.map f).Sim R (u.map f) := by
  obtain ⟨k,hk,e⟩ := h
  have hk' := hk.map f
  rw [Layout.map_prod] at hk'
  exact ⟨k,hk',e⟩
theorem Sim.tmul {v w : Fam K X} (h : t.Sim R u) (k : v.Sim R w) :
    (t.tmul v).Sim R (u.tmul w) := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite v.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := k
  let D := (t.tmul v).lay.prod (u.tmul w).lay
  have hl : D.Local (t.lay.prod u.lay) (fun x => (x.1.1,x.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hr : D.Local (v.lay.prod w.lay) (fun x => (x.1.2,x.2.2)) :=
    fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull hl).mul (hg.pull hr), ?_⟩
  intro x j
  simp only [Fam.tmul, Fintype.sum_prod_type, e, d, Finset.sum_mul_sum, Subring.coe_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    mul_mul_mul_comm _ _ _ _
def Init (R : Subring K) (t : Fam K X) : Prop := t.Sim R (unit K X)
theorem init_unit : (unit K X).Init R := sim_refl _
theorem init_coord (i : t.idx) (h : ∀ x, t.coeff x i = 1) : t.Init R :=
  sim_pull (fun _ => i) (fun _ _ _ _ => t.lay.refl ..) (fun x _ => (h x).symm)
theorem Init.tmul (h : t.Init R) (k : u.Init R) : (t.tmul u).Init R :=
  (Sim.tmul h k).trans (init_coord ((),()) (fun _ => mul_one _))
theorem Init.comap (h : t.Init R) (f : Y → X) : (t.comap f).Init R :=
  Sim.comap h f
theorem Init.map (h : t.Init R) (f : Plane → Plane) : (t.map f).Init R :=
  (Sim.map h f).trans (init_coord () (fun _ => rfl))
theorem sim_equiv (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) :
    t.Sim R u ∧ u.Sim R t := by
  refine ⟨sim_pull e.symm ?_ ?_, sim_pull e (fun _ _ _ => (hl ..).mp) hc⟩
  · intro a i j
    rw [hl]
    simp
  · intro x i
    rw [hc, e.apply_symm_apply]
end Fam
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.Body
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
structure Body (L : PriceModel) (X : Type) where
  lower : Set (Fam L.K X)
  principal : ∃ t : Fam L.K X, lower = {s | t.Sim L.int s}
  init : Fam.unit _ _ ∈ lower
namespace Body
variable {L : PriceModel} {X Y Z : Type}
variable {b c d : Body L X} {t u : Fam L.K X}
def Gen (b : Body L X) (t : Fam L.K X) := b.lower = {s | t.Sim L.int s}
def out (b : Body L X) : Fam L.K X := b.principal.choose
theorem out_gen (b : Body L X) : b.Gen b.out := b.principal.choose_spec
theorem lower_injective : Function.Injective (lower (L := L) (X := X)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl
instance : PartialOrder (Body L X) := PartialOrder.lift lower lower_injective
theorem Gen.mem (h : b.Gen t) : t ∈ b.lower := by rw [h]; exact Fam.sim_refl _
theorem Gen.sim (h : b.Gen t) (hu : u ∈ b.lower) : t.Sim L.int u := by
  rw [h] at hu
  exact hu
theorem Gen.init (h : b.Gen t) : t.Init L.int := h.sim b.init
theorem Gen.le_iff (h : b.Gen t) (k : c.Gen u) :
    b ≤ c ↔ u.Sim L.int t := by
  change b.lower ⊆ c.lower ↔ _
  refine ⟨fun hle => k.sim (hle h.mem), fun hs => ?_⟩
  rw [h,k]
  exact fun _ hv => hs.trans hv
theorem Gen.eq_iff (h : b.Gen t) (k : c.Gen u) :
    b = c ↔ t.Sim L.int u ∧ u.Sim L.int t := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, and_comm]
theorem Gen.unique (h : b.Gen t) (k : c.Gen t) : b = c :=
  lower_injective (Eq.trans h (Eq.symm k))
theorem Gen.change (h : b.Gen t) (hs : t.Sim L.int u) (hr : u.Sim L.int t) : b.Gen u := by
  rw [Gen,h]
  exact Set.ext fun _ => ⟨fun hv => hr.trans hv, fun hv => hs.trans hv⟩
theorem Gen.reindex (h : b.Gen t) (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) : b.Gen u :=
  h.change (Fam.sim_equiv e hl hc).1 (Fam.sim_equiv e hl hc).2
def ofFam (L : PriceModel) (t : Fam L.K X) (h : t.Init L.int) : Body L X :=
  ⟨_, ⟨t,rfl⟩, h⟩
theorem ofFam_gen (h : t.Init L.int) : (ofFam L t h).Gen t := rfl
instance : Zero (Body L X) := ⟨ofFam L _ Fam.init_unit⟩
theorem zero_gen : (0 : Body L X).Gen (Fam.unit _ _) := rfl
@[simp] theorem nonneg (b : Body L X) : 0 ≤ b :=
  (zero_gen.le_iff b.out_gen).mpr b.out_gen.init
instance : Add (Body L X) :=
  ⟨fun b c => ofFam L _ (b.out_gen.init.tmul c.out_gen.init)⟩
theorem Gen.add (h : b.Gen t) (k : c.Gen u) : (b + c).Gen (t.tmul u) :=
  (show (b + c).Gen (b.out.tmul c.out) from rfl).change
    ((b.out_gen.sim h.mem).tmul (c.out_gen.sim k.mem))
    ((h.sim b.out_gen.mem).tmul (k.sim c.out_gen.mem))
instance : AddCommMonoid (Body L X) := {
  zero_add b := by
    refine (zero_gen.add b.out_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.uniqueProd _ _)
    · intro a i j; exact and_iff_right trivial
    · exact fun _ _ => one_mul _, add_zero b := by
    refine (b.out_gen.add zero_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.prodUnique _ _)
    · intro a i j; exact and_iff_left trivial
    · exact fun _ _ => mul_one _, add_assoc b c d :=
    (((b.out_gen.add c.out_gen).add d.out_gen).eq_iff
      (b.out_gen.add (c.out_gen.add d.out_gen))).mpr <|
      Fam.sim_equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc) (fun _ _ => mul_assoc ..), add_comm b c :=
    ((b.out_gen.add c.out_gen).eq_iff (c.out_gen.add b.out_gen)).mpr <|
      Fam.sim_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ _ => mul_comm ..)
  nsmul := nsmulRec }
instance : IsOrderedAddMonoid (Body L X) :=
  { add_le_add_left b c h d :=
      ((b.out_gen.add d.out_gen).le_iff (c.out_gen.add d.out_gen)).mpr
        (((b.out_gen.le_iff c.out_gen).mp h).tmul (Fam.sim_refl d.out)) }
theorem le_add (b c : Body L X) : b ≤ b + c := le_add_of_nonneg_right c.nonneg
def comap (b : Body L X) (f : Y → X) : Body L Y := ofFam L _ (b.out_gen.init.comap f)
theorem Gen.comap (h : b.Gen t) (f : Y → X) : (b.comap f).Gen (t.comap f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).comap f) ((h.sim b.out_gen.mem).comap f)
theorem comap_mono (h : b ≤ c) (f : Y → X) : b.comap f ≤ c.comap f :=
  ((b.out_gen.comap f).le_iff (c.out_gen.comap f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).comap f)
@[simp] theorem comap_zero (f : Y → X) : (0 : Body L X).comap f = 0 :=
  (zero_gen.comap f).unique zero_gen
@[simp] theorem comap_add (b c : Body L X) (f : Y → X) :
    (b+c).comap f = b.comap f + c.comap f :=
  ((b.out_gen.add c.out_gen).comap f).unique
    ((b.out_gen.comap f).add (c.out_gen.comap f))
@[simp] theorem comap_id (b : Body L X) : b.comap id = b :=
  (b.out_gen.comap id).unique b.out_gen
@[simp] theorem comap_comap (b : Body L X) (f : Y → X) (g : Z → Y) :
    (b.comap f).comap g = b.comap (f ∘ g) :=
  ((b.out_gen.comap f).comap g).unique (b.out_gen.comap (f ∘ g))
def map (b : Body L X) (f : Plane → Plane) : Body L X := ofFam L _ (b.out_gen.init.map f)
theorem Gen.map (h : b.Gen t) (f : Plane → Plane) : (b.map f).Gen (t.map f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).map f) ((h.sim b.out_gen.mem).map f)
theorem map_mono (h : b ≤ c) (f : Plane → Plane) : b.map f ≤ c.map f :=
  ((b.out_gen.map f).le_iff (c.out_gen.map f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).map f)
@[simp] theorem zero_map (f : Plane → Plane) : (0 : Body L X).map f = 0 := by
  apply ((zero_gen.map f).eq_iff zero_gen).mpr
  exact Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩)
    (fun _ _ => rfl)
@[simp] theorem add_map (b c : Body L X) (f : Plane → Plane) :
    (b+c).map f = b.map f + c.map f := by
  apply ((b.out_gen.add c.out_gen).map f).unique
  dsimp only [Fam.map,Fam.tmul]
  rw [Layout.map_prod]
  exact (b.out_gen.map f).add (c.out_gen.map f)
@[simp] theorem map_id (b : Body L X) : b.map id = b := by
  apply (b.out_gen.map id).unique
  unfold Fam.map
  rw [Layout.map_id]
  exact b.out_gen
@[simp] theorem map_map (b : Body L X) (f g : Plane → Plane) :
    (b.map f).map g = b.map (g ∘ f) := by
  apply ((b.out_gen.map f).map g).unique
  dsimp only [Fam.map]
  rw [← Layout.map_comp]
  exact b.out_gen.map (g ∘ f)
@[simp] theorem comap_map (b : Body L X) (f : Plane → Plane) (g : Y → X) :
    (b.map f).comap g = (b.comap g).map f :=
  ((b.out_gen.map f).comap g).unique ((b.out_gen.comap g).map f)
def shift (b : Body L X) (a : Plane) : Body L X := b.map (· + a)
theorem shift_mono (h : b ≤ c) (a : Plane) : b.shift a ≤ c.shift a :=
  map_mono h _
@[simp] theorem shift_zero (b : Body L X) : b.shift 0 = b := by
  unfold shift
  rw [show (· + (0 : Plane)) = id from funext fun _ => add_zero _, map_id]
@[simp] theorem zero_shift (a : Plane) : (0 : Body L X).shift a = 0 :=
  zero_map _
@[simp] theorem add_shift (b c : Body L X) (a : Plane) :
    (b+c).shift a = b.shift a + c.shift a := add_map ..
@[simp] theorem comap_shift (b : Body L X) (a : Plane) (f : Y → X) :
    (b.shift a).comap f = (b.comap f).shift a :=
  comap_map ..
@[simp] theorem shift_shift (b : Body L X) (a a' : Plane) :
    (b.shift a).shift a' = b.shift (a+a') := by
  unfold shift
  rw [map_map, show (· + a') ∘ (· + a) = (· + (a+a')) from funext fun _ => add_assoc ..]
variable {I : Type*}
@[simp] theorem comap_sum (s : Finset I) (b : I → Body L X) (f : Y → X) :
    (∑ i ∈ s, b i).comap f = ∑ i ∈ s, (b i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, comap_add, ih]
@[simp] theorem sum_map (s : Finset I) (b : I → Body L X) (f : Plane → Plane) :
    (∑ i ∈ s, b i).map f = ∑ i ∈ s, (b i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_map, ih]
@[simp] theorem sum_shift (s : Finset I) (b : I → Body L X) (a : Plane) :
    (∑ i ∈ s, b i).shift a = ∑ i ∈ s, (b i).shift a :=
  sum_map ..
end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.Tap
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {X Y I J : Type}
namespace Fam
variable {K : Type} [CommRing K] {R : Subring K}
variable [Finite I] {D : Layout Plane I} {e : X → I}
theorem sim_basis_kernel {t : Fam K X} {k : X × t.idx → R}
    (hk : ((D.view.comap e).prod t.lay.view).Pure k)
    (h : ∀ x j, t.coeff x j = k (x,j)) :
    (basis D e).Sim R t := by
  change ((D.prod t.lay).view.comap (Prod.map e id)).Pure k at hk
  obtain ⟨g,hg,he⟩ := hk.exists_extend
  let := Fintype.ofFinite I
  refine sim_iff.mpr ⟨g,hg, fun x j => ?_⟩
  rw [h, ← he]
  simp [basis]
theorem init_basis : (basis D e).Init R :=
  sim_basis_kernel (View.pure_const _ 1) (fun _ _ => rfl)
theorem sim_basis [Finite J] {D' : Layout Plane J} {g : X → J}
    (h : D'.view.comap g ≤ D.view.comap e) :
    (basis D e).Sim R (basis D' g) := by
  apply sim_basis_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq D'.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro x j
    dsimp only [basis]
    split <;> rfl
end Fam
namespace Body
variable (L : PriceModel) [Finite X]
def view (V : View Plane X) : Body L X := ofFam L (Fam.view _ V) Fam.init_basis
def tap (a : Plane) (f : X → Y) : Body L X := view L (.copy a f)
def taps (S : Finset Plane) (f : X → Y) : Body L X := view L (.copies S f)
variable (V W : View Plane X)
theorem view_gen : (view L V).Gen (Fam.view _ V) := rfl
theorem view_mono {V W : View Plane X} (h : V ≤ W) : view L V ≤ view L W :=
  ((view_gen L _).le_iff (view_gen L _)).mpr
    (Fam.sim_basis (by rwa [View.comap_encode, View.comap_encode]))
theorem view_gen_basis [Finite I] (D : Layout Plane I) (e : X → I)
    (h : D.view.comap e = V) :
    (view L V).Gen (Fam.basis D e) :=
  (view_gen L V).change (Fam.sim_basis (by rw [View.comap_encode,h]))
    (Fam.sim_basis (by rw [View.comap_encode,h]))
@[simp] theorem view_bot : view L (⊥ : View Plane X) = 0 := by
  let D := Layout.subsingle Plane Unit
  have hg := view_gen_basis L (⊥ : View Plane X) D (fun _ => ()) (View.ext fun _ _ _ => Iff.rfl)
  apply (hg.eq_iff zero_gen).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.basis]
theorem view_sup : view L (V ⊔ W) = view L V + view L W := by
  let D := V.layout.prod W.layout
  let e : X → V.Space × W.Space := fun x => (V.encode x, W.encode x)
  have h : D.view.comap e = V ⊔ W := by
    apply View.ext; intro s x y
    simp [D,e]
  apply ((view_gen_basis L _ D e h).eq_iff ((view_gen L V).add (view_gen L W))).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  rintro x ⟨i,j⟩
  by_cases hi : V.encode x = i <;> simp [Fam.tmul,Fam.view,Fam.basis,e,hi]
  split <;> simp_all
@[simp] theorem view_add_self : view L V + view L V = view L V := by
  rw [← view_sup,sup_idem]
theorem view_join {I : Type*} [Fintype I] (v : I → View Plane X) :
    view L (.join v) = ∑ i, view L (v i) := by
  rw [View.join_eq_sup]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sup_insert, view_sup, ih, Finset.sum_insert h]
@[simp] theorem comap_view [Finite Y] (f : Y → X) :
    (view L V).comap f = view L (V.comap f) :=
  ((view_gen L V).comap f).unique <|
    view_gen_basis L _ V.layout (V.encode ∘ f) (by apply View.ext; intro s x y; simp)
@[simp] theorem map_view (p : Plane → Plane) : (view L V).map p = view L (V.map p) :=
  ((view_gen L V).map p).unique <|
    view_gen_basis L _ (V.layout.map p) V.encode (by apply View.ext; intro s x y; simp)
@[simp] theorem shift_view (a : Plane) :
    (view L V).shift a = view L (V.map (· + a)) := map_view ..
variable {Z : Type} (a : Plane) (S T : Finset Plane) (f : X → Y)
@[simp] theorem tap_add_self : tap L a f + tap L a f = tap L a f := view_add_self ..
@[simp] theorem taps_add_self : taps L S f + taps L S f = taps L S f := view_add_self ..
theorem tap_mono {f : X → Y} {g : X → Z} (h : ∀ x x', g x = g x' → f x = f x') :
    tap L a f ≤ tap L a g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k ha))
theorem taps_mono {S T : Finset Plane} {f : X → Y} {g : X → Z} (hs : S ⊆ T)
    (h : ∀ x x', g x = g x' → f x = f x') :
    taps L S f ≤ taps L T g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k (hs ha)))
theorem tap_pair (g : X → Z) :
    tap L a (fun x => (f x, g x)) = tap L a f + tap L a g := by
  unfold tap
  rw [← view_sup]
  exact congrArg _ (View.ext fun _ _ _ => by simp [imp_and])
@[simp] theorem tap_const (y : Y) : tap L a (fun _ : X => y) = 0 := by
  unfold tap; rw [← view_bot]
  exact congrArg _ (View.ext fun _ _ _ => by simp)
@[simp] theorem taps_empty : taps L ∅ f = 0 := by simp [taps]
@[simp] theorem taps_singleton : taps L {a} f = tap L a f := by simp [taps,tap]
theorem taps_union : taps L (S ∪ T) f = taps L S f + taps L T f := by
  simp only [taps,View.copies_union,view_sup]
theorem tap_le_taps {a : Plane} {S : Finset Plane} (ha : a ∈ S) : tap L a f ≤ taps L S f :=
  view_mono L (View.has_copies ha f).copy_le
@[simp] theorem comap_tap [Finite Z] (g : Z → X) :
    (tap L a f).comap g = tap L a (f ∘ g) := comap_view ..
@[simp] theorem comap_taps [Finite Z] (g : Z → X) :
    (taps L S f).comap g = taps L S (f ∘ g) := comap_view ..
@[simp] theorem map_tap (p : Plane → Plane) :
    (tap L a f).map p = tap L (p a) f := by simp only [tap,map_view,View.map_copy]
@[simp] theorem map_taps (p : Plane → Plane) :
    (taps L S f).map p = taps L (S.image p) f := by simp only [taps,map_view,View.map_copies]
@[simp] theorem shift_tap (p : Plane) : (tap L a f).shift p = tap L (a+p) f :=
  map_tap L _ _ (· + p)
@[simp] theorem shift_taps (p : Plane) :
    (taps L S f).shift p = taps L (S.image (· + p)) f := map_taps ..
end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.Separation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {L : PriceModel} {X Y Z : Type} [Finite X]
variable {b c : Body L X} {V : View Plane X} {f : X → Y}
def Encodes (b : Body L X) (f : X → Y) : Prop :=
  ∃ V : View Plane X, b + view L V ≤ b ∧
    ∀ x x', (∀ a, V.rel a x x') → f x = f x'
def Sep (b : Body L X) : Prop := b.Encodes id
theorem Encodes.mono {g : X → Z} (h : b.Encodes f)
    (hf : ∀ x x', f x = f x' → g x = g x') : b.Encodes g := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,hb,fun x y k => hf x y (hV x y k)⟩
theorem Encodes.add_right (h : b.Encodes f) (c : Body L X) : (b+c).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,by rw [add_right_comm]; exact add_le_add hb le_rfl,hV⟩
theorem Encodes.add_left (h : b.Encodes f) (c : Body L X) : (c+b).Encodes f := by
  rw [add_comm]; exact h.add_right c
theorem Encodes.pair {g : X → Z} (h : b.Encodes f) (k : b.Encodes g) :
    b.Encodes (fun x => (f x, g x)) := by
  obtain ⟨V,hb,hV⟩ := h
  obtain ⟨W,hc,hW⟩ := k
  refine ⟨V ⊔ W, ?_, fun x y r => Prod.ext (hV x y (fun a => (r a).1))
    (hW x y (fun a => (r a).2))⟩
  rw [view_sup, ← add_assoc]
  exact (add_le_add hb le_rfl).trans hc
theorem Encodes.comap [Finite Z] (h : b.Encodes f) (r : Z → X) :
    (b.comap r).Encodes (f ∘ r) := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.comap r, by simpa using comap_mono hb r, fun _ _ => hV _ _⟩
theorem Encodes.map (h : b.Encodes f) (p : Plane → Plane) : (b.map p).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.map p, by simpa using map_mono hb p, fun x y r => hV x y (fun a => r _ a rfl)⟩
theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, b.Encodes (fun x => f x i)) : b.Encodes f := by
  choose V hb hV using h
  refine ⟨.join V, ?_, fun x y r => funext fun i => hV i x y (fun a => r a i)⟩
  let := Fintype.ofFinite I
  rw [view_join]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, ← add_assoc]
    exact (add_le_add (hb i) le_rfl).trans ih
theorem Sep.encodes (h : b.Sep) (f : X → Y) : b.Encodes f :=
  Encodes.mono h (fun _ _ => congrArg f)
theorem Sep.add_right (h : b.Sep) (c : Body L X) : (b+c).Sep :=
  Encodes.add_right h c
theorem Sep.add_left (h : b.Sep) (c : Body L X) : (c+b).Sep :=
  Encodes.add_left h c
theorem Sep.encodes_comap [Finite Y] (h : b.Sep) (r : Y → X) : (b.comap r).Encodes r :=
  Encodes.comap h r
theorem Sep.comap [Finite Y] (h : b.Sep) {r : Y → X} (hr : Function.Injective r) :
    (b.comap r).Sep :=
  (h.encodes_comap r).mono (fun _ _ e => hr e)
theorem Sep.map (h : b.Sep) (p : Plane → Plane) : (b.map p).Sep :=
  Encodes.map h p
theorem Sep.shift (h : b.Sep) (a : Plane) : (b.shift a).Sep := h.map _
theorem Sep.prod [Finite Y] {c : Body L Y} (h : b.Sep) (k : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).Sep :=
  ((h.encodes_comap Prod.fst).add_right _).pair ((k.encodes_comap Prod.snd).add_left _)
theorem sep_pi {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
    {b : ∀ i, Body L (Y i)} (h : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, Y i => x i)).Sep := by
  apply encodes_pi
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((h i).encodes_comap _).add_right _
theorem sep_view (h : V.Separates) : (view L V).Sep :=
  ⟨V, (view_add_self ..).le, fun _ _ e => h e⟩
@[simp] theorem encodes_tap (a : Plane) (f : X → Y) : (tap L a f).Encodes f :=
  ⟨.copy a f, (view_add_self ..).le, fun _ _ k => k a rfl⟩
@[simp] theorem sep_tap (a : Plane) : (tap L a (id : X → X)).Sep := encodes_tap _ _
theorem encodes_taps {S : Finset Plane} (h : S.Nonempty) (f : X → Y) :
    (taps L S f).Encodes f :=
  ⟨.copies S f, (view_add_self ..).le, fun _ _ k => k _ h.choose_spec⟩
theorem sep_taps {S : Finset Plane} (h : S.Nonempty) :
    (taps L S (id : X → X)).Sep :=
  encodes_taps h _
theorem sep_subsingleton [Subsingleton X] : b.Sep :=
  ⟨⊥, by simp, fun _ _ _ => Subsingleton.elim ..⟩
end OAI.NumberTheory.Beal.Cone.Body
end
end
end

-- OAI.NumberTheory.Beal.Cone.Leg
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open scoped Classical
structure Leg (L : PriceModel) (X : Type) where
  space : Submodule L.int (X → L.K)
  fg : space.FG
  one : 1 ∈ space
namespace Leg
variable {L : PriceModel} {X Y Z I J : Type}
theorem ext {M N : Leg L X} (e : M.space = N.space) : M = N := by
  cases M
  cases N
  congr
instance : PartialOrder (Leg L X) := PartialOrder.lift space (fun _ _ => Leg.ext)
theorem le_iff {M N : Leg L X} : M ≤ N ↔ M.space ≤ N.space := Iff.rfl
instance : Zero (Leg L X) :=
  ⟨⟨1, by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _,
    Submodule.one_le.mp le_rfl⟩⟩
instance : Add (Leg L X) :=
  ⟨fun M N => ⟨M.space * N.space, M.fg.mul N.fg, by
    simpa using Submodule.mul_mem_mul M.one N.one⟩⟩
@[simp] theorem space_zero : (0 : Leg L X).space = 1 := rfl
@[simp] theorem space_add (M N : Leg L X) : (M + N).space = M.space * N.space := rfl
instance : AddCommMonoid (Leg L X) := {
  zero_add M := Leg.ext (one_mul M.space), add_zero M := Leg.ext (mul_one M.space),
  nsmul := nsmulRec, add_assoc M N P := Leg.ext (mul_assoc M.space N.space P.space),
  zero := 0, add_comm M N := Leg.ext (mul_comm M.space N.space) }
instance : IsOrderedAddMonoid (Leg L X) :=
  { add_le_add_left _ _ h _ := by
      rw [le_iff, space_add, space_add, Submodule.mul_le]
      exact (fun _ hm _ hn => Submodule.mul_mem_mul (h hm) hn) }
@[simp] theorem nonneg (M : Leg L X) : 0 ≤ M := Submodule.one_le.mpr M.one
def precompHom (L : PriceModel) (g : Y → X) : (X → L.K) →ₐ[L.int] (Y → L.K) :=
  .pi fun y => Pi.evalAlgHom _ _ (g y)
def comap (M : Leg L X) (g : Y → X) : Leg L Y where
  space := M.space.map (precompHom L g).toLinearMap
  fg := M.fg.map _
  one := ⟨1, M.one, rfl⟩
theorem comap_mono {M N : Leg L X} (h : M ≤ N) (g : Y → X) : M.comap g ≤ N.comap g :=
  Submodule.map_mono h
theorem mem_comap {M : Leg L X} {g : Y → X} {f : Y → L.K} :
    f ∈ (M.comap g).space ↔ ∃ u ∈ M.space, u ∘ g = f := Iff.rfl
@[simp] theorem comap_zero (g : Y → X) : (0 : Leg L X).comap g = 0 :=
  Leg.ext (Submodule.map_one _)
@[simp] theorem comap_add (M N : Leg L X) (g : Y → X) :
    (M + N).comap g = M.comap g + N.comap g :=
  Leg.ext (Submodule.map_mul _ _ _)
def Gen (M : Leg L X) (f : I → X → L.K) : Prop :=
  Submodule.span L.int (Set.range f) = M.space
def span (L : PriceModel) [Finite I] (f : I → X → L.K)
    (h : 1 ∈ Submodule.span L.int (Set.range f)) : Leg L X :=
  ⟨_, Submodule.fg_span (Set.finite_range f), h⟩
theorem gen_span [Finite I] (f : I → X → L.K) (h) : (span L f h).Gen f := rfl
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}
theorem Gen.mem (h : M.Gen f) (i : I) : f i ∈ M.space := by
  rw [← h]
  exact Submodule.subset_span ⟨_,rfl⟩
theorem Gen.le (h : M.Gen f) (k : ∀ i, f i ∈ N.space) : M ≤ N := by
  rw [le_iff, ← h, Submodule.span_le, Set.range_subset_iff]
  exact k
theorem Gen.unique (h : M.Gen f) (k : N.Gen f) : M = N :=
  Leg.ext (Eq.trans (Eq.symm h) k)
theorem exists_gen (M : Leg L X) : ∃ (n : ℕ) (f : Fin n → X → L.K), M.Gen f :=
  Submodule.fg_iff_exists_fin_generating_family.mp M.fg
theorem gen_zero : (0 : Leg L X).Gen (fun _ : Unit => 1) := by
  rw [Gen, space_zero, Submodule.one_eq_span, Set.range_const]
theorem Gen.add (h : M.Gen f) (k : N.Gen g) :
    (M + N).Gen (fun i : I × J => f i.1 * g i.2) := by
  rw [Gen, space_add, ← h, ← k, Submodule.span_mul_span, ← Set.image2_range]
  rfl
theorem Gen.comap (h : M.Gen f) (g : Y → X) :
    (M.comap g).Gen (fun i => f i ∘ g) := by
  unfold Gen Leg.comap
  dsimp only
  rw [← h, Submodule.map_span, ← Set.range_comp]
  rfl
@[simp] theorem comap_id (M : Leg L X) : M.comap id = M := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact (h.comap id).unique h
@[simp] theorem comap_comap (M : Leg L X) (f : Y → X) (g : Z → Y) :
    (M.comap f).comap g = M.comap (f ∘ g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((h.comap f).comap g).unique (h.comap _)
def tapSpace (L : PriceModel) (v : X → Y) : Submodule L.int (X → L.K) := {
  carrier := {f | (∀ x, f x ∈ L.int) ∧ ∀ x x', v x = v x' → f x = f x'}
  zero_mem' := ⟨fun _ => L.int.zero_mem, fun _ _ _ => rfl⟩, add_mem' hf hg := ⟨fun x => L.int.add_mem (hf.1 x) (hg.1 x),
    fun x x' h => congrArg₂ (· + ·) (hf.2 x x' h) (hg.2 x x' h)⟩
  smul_mem' a _ hf := ⟨fun x => L.int.mul_mem a.2 (hf.1 x),
    fun x x' h => congrArg (a • ·) (hf.2 x x' h)⟩ }
theorem tapSpace_ind {v : X → Y} (y : Y) :
    (fun x => if v x = y then 1 else 0) ∈ tapSpace L v := by
  constructor
  · intro x; dsimp only; split <;> simp
  · intro x x' h; dsimp only; rw [h]
variable [Finite X] {v : X → Y}
theorem tapSpace_span :
    Submodule.span L.int
      (Set.range (fun i : Set.range v => (fun x => if v x = i then 1 else 0 : X → L.K)))
      = tapSpace L v := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun i => tapSpace_ind _
  · intro u hu
    let := Fintype.ofFinite (Set.range v)
    choose r hr using fun i : Set.range v => i.2
    let c (i : Set.range v) : L.int := ⟨u (r i), hu.1 _⟩
    have h : u = ∑ i, c i • (fun x => if v x = i then 1 else 0 : X → L.K) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (Set.rangeFactorization v x)]
      · rw [Pi.smul_apply, ite_eq_left (show v x = (Set.rangeFactorization v x).1 from rfl)]
        change u x = u (r (Set.rangeFactorization v x)) * 1
        exact (hu.2 _ _ (hr (Set.rangeFactorization v x)).symm).trans (mul_one _).symm
      · intro i _ hne
        rw [Pi.smul_apply, ite_eq_right, smul_zero]
        exact fun he => hne (Subtype.ext he.symm)
      · simp
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
def tap (L : PriceModel) (v : X → Y) : Leg L X where
  space := tapSpace L v
  fg := by rw [← tapSpace_span]; exact Submodule.fg_span (Set.finite_range _)
  one := ⟨fun _ => L.int.one_mem, fun _ _ _ => rfl⟩
theorem mem_tap {u : X → L.K} :
    u ∈ (tap L v).space ↔ (∀ x, u x ∈ L.int) ∧ ∀ x x', v x = v x' → u x = u x' := Iff.rfl
theorem gen_tap_range :
    (tap L v).Gen (fun i : Set.range v => fun x => if v x = i then 1 else 0) :=
  tapSpace_span
theorem gen_tap :
    (tap L v).Gen (fun y x => if v x = y then 1 else 0) := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun y => tapSpace_ind y
  · rw [← gen_tap_range]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (fun i => ⟨i.1,rfl⟩))
@[simp] theorem comap_tap [Finite Z] (r : Z → X) :
    (tap L v).comap r = tap L (v ∘ r) :=
  (gen_tap.comap _).unique gen_tap
theorem mem_add_tap {u : X → L.K}
    (h : ∀ i : Set.range v, ∃ f ∈ M.space, ∀ x, v x = i → u x = f x) :
    u ∈ (M + tap L v).space := by
  choose f hf he using h
  let := Fintype.ofFinite (Set.range v)
  have hu : u = ∑ i, f i * (fun x => if v x = i then 1 else 0 : X → L.K) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (Set.rangeFactorization v x)]
    · rw [Pi.mul_apply, ite_eq_left (show v x = (Set.rangeFactorization v x).1 from rfl), mul_one]
      exact he _ _ rfl
    · intro i _ hne
      rw [Pi.mul_apply, ite_eq_right, mul_zero]
      exact fun he => hne (Subtype.ext he.symm)
    · simp
  rw [hu, space_add]
  exact Submodule.sum_mem _ (fun i _ => Submodule.mul_mem_mul (hf i) (gen_tap.mem _))
end Leg
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cone.AtSite
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Leg
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {L : PriceModel} {X Y I J : Type}
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}
theorem Gen.sim [Finite I] [Finite J] (hf : M.Gen f) (a : Plane)
    (hg : ∀ j, g j ∈ M.space) : (Fam.atom a f).Sim L.int (Fam.atom a g) := by
  let := Fintype.ofFinite I
  rw [← hf] at hg
  choose k hk using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hg j)
  refine Fam.sim_iff.mpr ⟨(fun p => k p.2 p.1), Layout.At.pure (s := a) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x j
    dsimp only [Fam.atom]
    rw [← hk,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (k j i : L.K) _
theorem Gen.init [Finite I] (hf : M.Gen f) (a : Plane) : (Fam.atom a f).Init L.int :=
  (hf.sim (g := fun _ : Unit => 1) a (fun _ => M.one)).trans
    (Fam.init_coord () (fun _ => rfl))
private theorem exists_body (M : Leg L X) (a : Plane) :
    ∃ b : Body L X, ∀ (I : Type) [Finite I] (f : I → X → L.K),
      M.Gen f → b.Gen (Fam.atom a f) := by
  obtain ⟨_,_,hg⟩ := M.exists_gen
  exact ⟨Body.ofFam L _ (hg.init a), fun _ _ _ hf =>
    (Body.ofFam_gen _).change (hg.sim a hf.mem) (hf.sim a hg.mem)⟩
def atSite (M : Leg L X) (a : Plane) : Body L X := (exists_body M a).choose
theorem Gen.atSite [Finite I] (hf : M.Gen f) (a : Plane) :
    (M.atSite a).Gen (Fam.atom a f) :=
  (exists_body M a).choose_spec _ _ hf
theorem atSite_mono (h : M ≤ N) (a : Plane) : M.atSite a ≤ N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  exact ((hf.atSite a).le_iff (hg.atSite a)).mpr (hg.sim a (fun i => h (hf.mem i)))
@[simp] theorem atSite_zero (a : Plane) : (0 : Leg L X).atSite a = 0 :=
  ((gen_zero.atSite a).eq_iff Body.zero_gen).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩)
      (fun _ _ => rfl)
@[simp] theorem atSite_add (M N : Leg L X) (a : Plane) :
    (M+N).atSite a = M.atSite a + N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  refine (((hf.add hg).atSite a).eq_iff ((hf.atSite a).add (hg.atSite a))).mpr <|
    Fam.sim_equiv (Equiv.refl _) ?_ (fun _ _ => rfl)
  rintro _ ⟨i,j⟩ ⟨i',j'⟩
  simp [Fam.atom,Fam.tmul,imp_and]
@[simp] theorem comap_atSite (M : Leg L X) (a : Plane) (v : Y → X) :
    (M.atSite a).comap v = (M.comap v).atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  exact ((hf.atSite a).comap v).unique ((hf.comap v).atSite a)
@[simp] theorem map_atSite (M : Leg L X) (a : Plane) (p : Plane → Plane) :
    (M.atSite a).map p = M.atSite (p a) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply ((hf.atSite a).map p).unique
  dsimp only [Fam.map,Fam.atom]
  rw [Layout.map_atom]
  exact hf.atSite (p a)
@[simp] theorem shift_atSite (M : Leg L X) (a p : Plane) :
    (M.atSite a).shift p = M.atSite (a+p) := map_atSite ..
@[simp] theorem tap_atSite [Finite X] (a : Plane) (v : X → Y) :
    (tap L v).atSite a = Body.tap L a v := by
  let D := Layout.atom a (Set.range v)
  let e := Set.rangeFactorization v
  have h : (Body.tap L a v).Gen (Fam.basis D e) :=
    Body.view_gen_basis _ _ _ _ (by apply View.ext; intro s x y; simp [D,e])
  refine ((gen_tap_range.atSite a).eq_iff h).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.atom,Fam.basis,e,Subtype.ext_iff]
end OAI.NumberTheory.Beal.Cone.Leg
end
end
end

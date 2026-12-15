import Conjectures.Erdos.Oai14Beal.RatePart01
import Conjectures.Erdos.Oai14Beal.BosePart02
import Conjectures.Erdos.Oai14Beal.BosePart03
import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.CalibrationPart03
import Conjectures.Erdos.Oai14Beal.CalibrationPart04
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart03
import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.GaussPart02
import Conjectures.Erdos.Oai14Beal.JetBoundsPart03
import Conjectures.Erdos.Oai14Beal.JetBoundsPart04
import Conjectures.Erdos.Oai14Beal.NeutralSubstitutionPart01
import Conjectures.Erdos.Oai14Beal.PrimeEstimatePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.ProfilePart04
import Conjectures.Erdos.Oai14Beal.SensorPart02
import Conjectures.Erdos.Oai14Beal.WidthPart02
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart02

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/SpectralBound/MarkerError.lean -/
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

/- OAI/NumberTheory/Beal/SpectralBound/PrimeErrors.lean -/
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

/- OAI/NumberTheory/Beal/SpectralBound/Test.lean -/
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

/- OAI/NumberTheory/Beal/SpectralBound/Comparison.lean -/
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

/- OAI/NumberTheory/Beal/SpectralBound/Discriminant.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] {s : Input K}

theorem exists_covers (s : Input K) : ∃ small, Covers s small := by
  let P (v : FinPlace K) := (s.flag v).Null ∧ s.δ v = 0 ∧ v.abv (discr K) = 1
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have he : ∀ᶠ v in cofinite, P v :=
    (eventually_cofinite.mpr s.finite).and
      ((eventually_cofinite.mpr s.finite_δ).and
      (Place.eventually_iff_fin.mp (Place.eventually_one hd)))
  let small := (eventually_cofinite.mp he).toFinset
  have h (v : FinPlace K) : v ∉ small → P v := by simp [small]
  exact ⟨small, fun v hv => (h v hv).1, fun v hv => (h v hv).2.1, fun v hv => (h v hv).2.2⟩

theorem Scene.t_pos (z : Scene s) : 0 < z.t := s.band.width_pos.trans z.width_lt

theorem Scene.U_pos (z : Scene s) : 0 < z.U := z.t_pos.trans z.t_lt

variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}

theorem Ready.top_pos (h : Ready z S m H) : 0 < S.top := z.low_pos.trans_le h.low_le

theorem Ready.denom_pos [Fintype A] [Nonempty A] (h : Ready z S m H) : 0 < S.denom :=
  S.denom_pos h.q_pos

variable (s)

def summand (v : FinPlace K) : ℝ :=
  (s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v

def charge (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * summand s v -
    2 * s.band.width * log (v.abv (discr K))

def targetL : ℝ :=
  Module.finrank ℚ K * wsum (summand s) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

def targetR : ℝ :=
  Module.finrank ℚ K * (s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

theorem bound_iff : s.Bound ↔ targetL s ≤ targetR s := by
  rw [targetL, targetR, add_le_add_iff_right,
    mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Module.finrank_pos)]
  rfl

variable {s}

private theorem total_disc (K : Type) [Field K] [NumberField K] :
    Total (fun v : FinPlace K => log (v.abv (discr K)))
      (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)) := by
  rw [OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  simpa using total_log (discr K : K)

theorem Scene.sum_charge (z : Scene s) :
    ∑ v ∈ z.small, v.place.weight * charge s v = targetL s := by
  have hs (v) (hv : v ∉ z.small) : summand s v = 0 := by
    have hf := z.covers.flag v hv
    simp [summand, hf.psi_eq_zero, hf.1, z.covers.delta v hv]
  have ht : Total (summand s) (wsum (summand s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono fun v hv => hs v hv)
  have hc : Total (charge s) (targetL s) := by
    simpa only [targetL, mul_neg, sub_neg_eq_add] using!
      (ht.mul (Module.finrank ℚ K)).sub ((total_disc K).mul (2 * s.band.width))
  exact (hc.eq_sum z.small (fun v hv => by simp [charge, hs v hv, z.covers.disc v hv])).symm

end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/TotalCost.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Calibration Spectral Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A]
  (z : Scene s) (S : State s q A)

def Scene.change (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * z.t + (s.flag v).w * s.S v)

theorem Scene.charge_eq (v : FinPlace K) :
    charge s v = z.gain v + 4 * z.loss v - z.change v := by
  unfold charge summand gain change
  ring

def backlog : ℝ :=
  4 * s.band.width * s.band.len * S.h

def margin (g : Rate) : ℝ :=
  6 * S.P.angle.η * (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K) +
    g.r 40000 / S.top

def Scene.penalty : ℝ :=
  (2 + 4 * Module.finrank ℚ K * s.band.width) + 1 +
    ∑ v ∈ z.small, (3 * v.place.weight + 1)

structure Balanced (g : Rate) (ε : ℝ) : Prop where
  oldFee : S.κ * S.oldMarks.fee / S.denom ≤ ε
  fee : S.κ * S.marks.fee / S.denom ≤
    4 * Module.finrank ℚ K * s.band.width *
      (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) + ε
  low (v) : v ∈ z.small →
    margin S g * z.low - (z.low / S.top) * (z.change v + ε) ≤ ε
  solvency : ∃ P : Finset Nat.Primes, Disjoint z.small (overPrimes K P) ∧
    backlog S - ε ≤ ∑ p ∈ P, (S.rebate p - margin S g * Echo.depth s.band p)

structure Settled (g : Rate) (ε : ℝ) (m : ℕ) (C : TestPrice K)
    (W : FinPlace K → TestPrice K) : Prop where
  ready : Ready z S m (g.r 500000)
  record : Record z S m (g.r 500000) C W
  good : S.Good C z.U z.t z.small g ε m
  balanced : Balanced z S g ε

private theorem margin_identity (g : Rate) (l : ℝ) (h : 0 < S.top) :
    margin S g * l = capAt S l + l / S.top * (g.r 40000 - S.budget) := by
  unfold margin capAt State.budget
  field_simp
  ring

namespace Settled

variable {z S} {g : Rate} {ε : ℝ} {m : ℕ} {C : TestPrice K} {W : FinPlace K → TestPrice K}
  (h : Settled z S g ε m C W)
include h

private theorem recede (v : FinPlace K)
    (T : Test K S.P.env) (ht : T.Taps)
    {anchor change : ℝ}
    (moved : S.cost C (S.marks + T) ≤ anchor + change)
    (bare : S.cost C T ≤ anchor - S.budget + g.r 40000)
    {l saving : ℝ} (hn : 0 ≤ l) (hl : l ≤ S.top)
    (shallow_bound : S.cost (W v) (shallow S l) ≤ capAt S l - saving) :
    saving - change - (margin S g * l - l / S.top * change) ≤
      anchor - S.cost (W v) (S.marks + T) := by
  rw [margin_identity _ _ _ h.ready.top_pos]
  have r := h.record.recession v T ht l hn hl
  have hr0 := div_nonneg hn h.ready.top_pos.le
  have hr1 := sub_nonneg.mpr ((div_le_one h.ready.top_pos).mpr hl)
  linear_combination r + shallow_bound + (1-l/S.top)*moved + (l/S.top)*bare

theorem far_lower (v : FinPlace K) (hv : v ∉ z.small) :
    S.rebate v.resPrime - margin S g * Echo.depth s.band v.resPrime ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t) := by
  simpa only [sub_zero, mul_zero] using!
    h.recede v _ (S.taps_taps _) (change := 0) (by rw [add_zero]; exact le_rfl) h.good.pureBare
      (Echo.depth_pos _ _).le ((Echo.depth_le ..).trans h.ready.far_le) (h.record.far v hv)

private theorem mixed_lower (v : FinPlace K) (hv : v ∈ z.small) :
    4 * z.loss v - z.change v - 2*ε ≤
      S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.mixTest z.U z.t v) := by
  have hm : S.cost C (S.mixTest z.U z.t v) ≤
      S.cost C (S.pureTest z.U z.t) + (z.change v + ε) := by
    rw [← add_assoc]
    exact h.good.mixed v hv
  refine le_trans ?_
    (h.recede v _ (S.taps_taps _) hm (h.good.mixedBare v hv)
      z.low_pos.le h.ready.low_le (h.record.near v hv))
  linear_combination h.balanced.low v hv

theorem near_lower (v : FinPlace K) (hv : v ∈ z.small) :
    v.place.weight * charge s v - (3 * v.place.weight + 1) * ε ≤
      v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
  have reserve : S.cost C S.archive + S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.archivePlus m (g.r 500000)) + ε :=
    h.good.sharp
  have plus := (h.record.archivePlus v).trans h.balanced.oldFee
  have hw := v.place.weight_pos
  rw [z.charge_eq]
  linear_combination plus + v.place.weight *
    (reserve + h.record.archive v + h.record.exchange v hv + h.mixed_lower v hv)

private theorem neutral_rhs :
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom ≤
    targetR s + backlog S + (2 + 4 * Module.finrank ℚ K * s.band.width) * ε := by
  have hc := h.good.pure
  unfold State.b at hc
  unfold targetR backlog
  linear_combination hc + h.balanced.fee

theorem bound : targetL s ≤ targetR s + z.penalty * ε := by
  obtain ⟨P,hd,hb⟩ := h.balanced.solvency
  have small :
      targetL s - (∑ v ∈ z.small, (3 * v.place.weight + 1)) * ε ≤
      ∑ v ∈ z.small, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
    rw [← z.sum_charge, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum h.near_lower
  have large :
      backlog S - ε ≤
      ∑ v ∈ overPrimes K P, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t)) := by
    refine hb.trans ?_
    rw [← sum_overPrimes K]
    refine Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (h.far_lower v ?_) v.place.weight_pos.le
    exact fun hv' => Finset.disjoint_left.mp hd hv' hv
  have joint := (add_le_add small large).trans ((h.record.neutral _ hd).trans h.neutral_rhs)
  unfold Scene.penalty
  linear_combination joint

end Settled
end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/GlobalEstimate.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K} (z : Scene s)

private theorem eventually_ready :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        ∀ {m : ℕ}, 0 < m → z.M ∣ m → Ready z S m (g.r 500000) := by
  filter_upwards [Rate.big_r z.U, Rate.big_r z.low, Rate.big_r (2 / s.band.lo)] with
    g hU hlow hfar q A _ S ε hr m hm hM
  exact {
    q_pos := by exact Rate.Ladder.Helper.nOfLt 0 q (Rate.Ladder.Fits.lt (Rate.Ladder.Fits.lit g 0) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 10000000) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (g.n 10000000) q hr.q_lo)) (Eq.refl true))
    m_pos := hm
    dvd := hM
    basal x := (hr.d_bounds x).1
    top x := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 4) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hU))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))) (Eq.refl true)
    ceil x := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hU)) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Eq.refl true)
    len := hr.len
    low_le := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlow) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))) (Eq.refl true)
    far_le := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hfar) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))) (Eq.refl true) }

private theorem eventually_margin (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        margin S g ∈ Set.Icc 0 (g.r (-150000)) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_n (Module.finrank ℚ K)] with g hcard hrank q A _ _ S ε hr
  unfold margin
  constructor
  · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.zero g) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Fintype.card (Letter s.m))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Fintype.card (Letter s.m)) (g.n 1) hcard))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (State.h_nonneg S)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (State.Regular.h_le hr)))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Module.finrank ℚ K)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Module.finrank ℚ K) (g.n 1) hrank))))) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 40000) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))))) (Eq.refl true)
  · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Fintype.card (Letter s.m))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Fintype.card (Letter s.m)) (g.n 1) hcard))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (State.h_nonneg S)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (State.Regular.h_le hr)))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Module.finrank ℚ K)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Module.finrank ℚ K) (g.n 1) hrank))))) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 40000) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top))))) (Rate.Ladder.Fits.home g (Int.negSucc 149999) (Eq.refl true)) (Eq.refl true)

private def rangeOf (g : Rate) :=
  Echo.primes (g.r 48000) (g.r 71000)

private theorem eventually_disjoint :
    ∀ᶠ g : Rate in atTop, Disjoint z.small (overPrimes K (rangeOf g)) := by
  simp only [Finset.disjoint_left, mem_overPrimes]
  refine z.small.eventually_all.mpr fun v _ => ?_
  filter_upwards [Rate.big_r (log v.resPrime.val)] with g h hv
  have hlo := (Echo.mem_primes.mp hv).1
  exact not_lt.mpr (hlo.trans h) (by exact Rate.Ladder.Fits.lt (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) h) hlo)) (Eq.refl true))

private theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, Echo.Clear (g.r 48000) (g.r (-1000000)) := by
  obtain ⟨c,hc,h⟩ := Echo.eventually_clear hp
  filter_upwards [(Rate.tendsto_atTop (k := 48000) (by decide)).eventually h,
    Rate.small hc] with g hg hc'
  exact hg _ (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.exp (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.neg (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hc')) (Rate.Ladder.Fits.sqrt (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true))))) (Rate.Ladder.Fits.home g (Int.negSucc 999999) (Eq.refl true)) (Eq.refl true))

private theorem eventually_solvent (hp : PrimeEstimate.Result) (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, g.r (-1) ≤ ε → S.Regular g ε →
        backlog S - ε ≤ ∑ p ∈ rangeOf g, (S.rebate p - margin S g * Echo.depth s.band p) := by
  filter_upwards [eventually_clear hp, eventually_margin s, Rate.both s.band.pos,
    Rate.both s.band.hi_pos, Rate.big_r s.band.len, Rate.both s.band.width_pos] with
    g hc hm hlo hhi hlen hw q A _ _ S ε hε hr
  have hm' := hm S hr
  have hd := hc.sum_depth s.band (w := g.r 71000) (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true)) (Rate.Ladder.Fits.home g (Int.ofNat 71000) (Eq.refl true)) (Eq.refl true))
  have herr :
      4 * s.band.width * g.r (-1000000) * S.h +
        margin S g * (∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), Echo.depth s.band p) ≤ ε := by
    exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 4) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hw.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hw.2))) (Rate.Ladder.Fits.home g (Int.negSucc 999999) (Eq.refl true))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (State.Regular.h_le hr))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) hm'.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 149999) (Eq.refl true)) hm'.2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.div (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlo.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlo.2))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.home g (Int.ofNat 71000) (Eq.refl true)) (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true))) (Rate.Ladder.Fits.home g (Int.negSucc 999999) (Eq.refl true)))) hd))) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε) (Eq.refl true)
  have hr' := hr.sum_rebate hc (w := g.r 71000) (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.ofNat 48000) (Eq.refl true)) (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.home g (Int.ofNat 49000) (Eq.refl true)) (Rate.Ladder.Fits.log (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hhi.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hhi.2)))) (Eq.refl true)) (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.home g (Int.ofNat 70000) (Eq.refl true)) (Rate.Ladder.Fits.log (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlo.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlo.2)))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlen)) (Rate.Ladder.Fits.home g (Int.ofNat 71000) (Eq.refl true)) (Eq.refl true))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, backlog, rangeOf]
  linear_combination hr' + herr

variable [IsGalois ℚ K]

private theorem eventually_balanced (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, ε ∈ Set.Icc (g.r (-1)) 1 → S.Regular g ε →
        Balanced z S g ε := by
  have hchange : ∀ᶠ g : Rate in atTop, ∀ v ∈ z.small, |z.change v| ≤ g.r 1 :=
    z.small.eventually_all.mpr fun v _ => Rate.big_r _
  filter_upwards [State.eventually_old_fee s, State.eventually_fee s,
    eventually_margin s, Rate.both z.low_pos, hchange, eventually_disjoint z,
    eventually_solvent hp s] with g hold hfee hm hlow hc hd hs q A _ _ S ε hε hr
  exact {
    oldFee := (hold S hr hε.2).trans (by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2)) (Eq.refl true))
    fee := (hfee S hr hε.2).trans (by gcongr; exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home g (Int.negSucc 8999999) (Eq.refl true)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2)) (Eq.refl true))
    low v hv := by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.sub (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hm S hr).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 149999) (Eq.refl true)) (hm S hr).2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlow.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlow.2))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.div (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlow.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlow.2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top)))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.abs_back (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.abs (Rate.Ladder.Fits.any g (z.change v))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) (hc v hv)))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2))))) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hε.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε.2)) (Eq.refl true)
    solvency := ⟨rangeOf g, hd, hs S hε.1 hr⟩ }

theorem bound (hp : PrimeEstimate.Result) {C : TestPrice K}
    (hwarm : Source s C) (hcold : Calibrated s C) : s.Bound := by
  obtain ⟨z,hz⟩ := hwarm
  rw [bound_iff]
  have hlim : Tendsto (fun r : Rate => targetR s + z.penalty * r.r (-500))
      atTop (nhds (targetR s)) := by
    simpa using tendsto_const_nhds (x := targetR s) |>.add
      ((Rate.tendsto_zero (k := -500) (by decide)).const_mul z.penalty)
  apply ge_of_tendsto hlim
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  obtain ⟨g, ⟨q,A,_,_,S,m,hm,hM,hgood⟩, hε,hrdy,hbal⟩ :=
    (hr.and ((Rate.small (r.r_pos (-500))).and
      ((eventually_ready z).and (eventually_balanced z hp)))).exists
  have hready := hrdy S hgood.toRegular hm hM
  obtain ⟨W,hrecord⟩ := hz S m _ hready
  have h : Settled z S g (r.r (-500)) m C W :=
    ⟨hready, hrecord, hgood, hbal S ⟨hε, by exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.home r (Int.negSucc 499) (Eq.refl true)) (Rate.Ladder.Fits.one r) (Eq.refl true)⟩ hgood.toRegular⟩
  exact h.bound

end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/Setup.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral Cone ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] (s : Input K)

def LeafReady (v : FinPlace K) (l loss : ℝ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
    Nonempty (L.LeafPack hk s I l loss)

def HasOverlap (v : FinPlace K) (t U loss : ℝ) (M : ℕ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ)
    (m : ℕ) [NeZero m] (_ : M ∣ m) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
    Nonempty (L.FlagOverlap hk s c d t U loss m)

structure Prepared {s : Input K} (z : Scene s) : Prop where
  leaf (v) : v ∈ z.small → LeafReady s v z.low (z.loss v)
  flagOverlap (v) : v ∈ z.small → HasOverlap s v z.t z.U (z.loss v) z.M

theorem exists_prepared [IsGalois ℚ K] [JetAPI K] : ∃ z : Scene s, Prepared z := by
  classical
  obtain ⟨S, hS⟩ := exists_covers s
  obtain ⟨b,hb⟩ := s.exists_bound_w
  obtain ⟨t,hwt,hbt⟩ := ((eventually_gt_atTop s.band.width).and
    (eventually_gt_atTop (b/2))).exists
  have ht (v) : (s.flag v).w / 2 < t := by linarith [hb v]
  choose loss _ leaf flagOverlap using fun v => JetAPI.flagOverlap s v t (ht v).le
  have hl : ∀ᶠ l in atTop, ∀ v ∈ S, LeafReady s v l (loss v) :=
    S.eventually_all.mpr fun v _ => leaf v
  obtain ⟨l,hlpos,hleaf⟩ := ((eventually_gt_atTop 0).and hl).exists
  have hU : ∀ᶠ U in atTop, ∀ v ∈ S, ∃ q > 0, HasOverlap s v t U (loss v) q :=
    S.eventually_all.mpr fun v _ => flagOverlap v
  obtain ⟨U,hU',htu,hu⟩ := (hU.and ((eventually_gt_atTop t).and
    (eventually_gt_atTop (t + b/2)))).exists
  choose! q hq hp using hU'
  refine ⟨⟨S,hS,t,U,hwt,htu,ht,fun v => by linarith [hb v],l,hlpos,loss,
    ∏ v ∈ S, q v, Finset.prod_pos hq⟩, hleaf, ?_⟩
  intro v hv κ L hk m _ dvd
  exact hp v hv L hk m ((Finset.dvd_prod_of_mem q hv).trans dvd)

end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/Local.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

theorem Scene.flagH_mem (z : Scene s) (i : Coord s.m) :
    flagH s z.U z.t v i ∈ Set.Icc 0 z.U :=
  Act.mix_h_mem s v (sub_nonneg.mpr (z.flag_lt v).le) (z.flag_add_lt v).le (.inl i)

open Matrix

variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

def Tapped (W : World L.series) (c : Cut) (d : ℝ) (m : ℕ) {J : Type}
    (x : W.Val (fun _ => J → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c d m (fun n w => x n w i)

def Flagged (W : World L.series) (z : Scene s) (c : Cut) (d : ℝ)
    (x : W.Val (fun _ => Coord s.m → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c (d + flagH s z.U z.t v i) 0
    (fun n w => (cipherFlag s v *ᵥ x n w) i)

variable {z : Scene s} {c : Cut} {d : ℝ} {m : ℕ}

section

variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)}

theorem Tapped.left (h : Tapped W c d m (x+y)) (hy : Tapped W c d m y) :
    Tapped W c d m x := by
  rw [← add_sub_cancel_right x y]
  exact fun i => (h i).sub (hy i)

theorem Flagged.left (h : Flagged W z c d (x+y)) (hy : Flagged W z c d y) :
    Flagged W z c d x := by
  rw [← add_sub_cancel_right x y]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact (h i).sub (hy i)

theorem Flagged.basal (h : Flagged W z c d x) : Tapped W c d 0 x :=
  (World.hasTapMod_mulVec_iff (cipherFlag_unit s v)).mp
    (fun i => (h i).mono (le_add_of_nonneg_right (z.flagH_mem i).1))

theorem flagged_iff :
    Flagged W z c d x ↔
      (∀ i, W.HasTapMod c (d + z.U) 0 (fun n w => cipherVal s (x n w) i)) ∧
        (∀ i, W.HasTapMod c (d + flagH s z.U z.t v (.inr i)) 0
          (fun n w => flagVal s v (x n w) i)) := by
  simp only [Flagged, cipherFlag_mulVec, Sum.forall]
  rfl

theorem flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H : ℝ} (ha : W.At (up H) x) (hle : d + z.U ≤ H) :
    Flagged W z c d x := by
  intro i
  let f := fun p => (cipherFlag s v *ᵥ p) i
  exact World.hasTapMod_of_at (ht.map (fun _ => f)) (hf.map (fun _ => f))
    (ha.map (fun _ => f)) (fun _ _ => by
      simpa using (add_le_add_right (z.flagH_mem (v := v) i).2 d).trans hle)

end

variable {J : Type}

def residue (m : ℕ) : (J → 𝓞 K) →+ (J → ModO K m) where
  toFun x i := modO m (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem Tapped.dvd {x : W.Val (fun _ => J → 𝓞 K)} (h : Tapped W c d 0 x) :
    Tapped W c d m x := fun i => (h i).dvd (dvd_zero _)

variable [NeZero m]

theorem tapped_iff [Finite J] {x : W.Val (fun _ => J → 𝓞 K)}
    (ht : W.Typed c.I x) (hf : W.At 0 x) :
    Tapped W c d m x ↔ W.Has (Probe.mask (I := c.I) c.J 0 (up d))
      (fun n w => residue m (x n w)) := by
  rw [World.has_mask_pi c.le]
  exact forall_congr' fun i => World.hasTapMod_iff_mod
    (ht.map (fun _ a => a i)) (hf.map (fun _ a => a i))

section

variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)} {hk : 0 < κ}

theorem Flagged.flagOverlap
    (P : L.FlagOverlap hk s c d z.t z.U (z.loss v) m)
    (h : Flagged W z c d (x + y)) (hy : Tapped W c d 0 y)
    (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d+z.U)
      (fun n w => x n w (.inl (s.slot τ)))) :
    W.Has (P.probe.focus c.I 0) (fun n w => residue m (y n w)) := by
  have hx := P.by_marker (fun i n w => x n w i) (h.basal.left hy) feed
  suffices hp : W.Has (P.probe.focus c.I 0) (fun n w => residue m ((x + y) n w)) by
    rw [← add_sub_cancel_left x y]
    simp only [Pi.sub_apply, map_sub]
    exact hp.sub hx
  obtain ⟨hc,hf⟩ := flagged_iff.mp h
  refine P.by_taps (fun i n w => (x+y) n w i) h.basal ?_ ?_ ?_
  · intro i
    apply (hc i).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [cipherVal, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
  · apply (hf 0).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Finset.sum_apply, Pi.smul_apply]
  · apply (hf 1).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Finset.sum_apply, Pi.smul_apply]

end

end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/Evaluation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} {H : ℝ}

def X (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.X j (x n w)

def Z (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.Z j (x n w)

open Calibration.State (archive flagTest mixTest)

theorem sees_archive :
    W.Sees (S.archive.read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [archive, Test.read_add, World.sees_sup, State.sees_taps]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  simp only [Act.idle, add_zero]
  rfl

theorem sees_idle_reserve (hx : W.Assigns (fun _ => S.P.env) x) :
    W.Sees ((S.reserve .idle m H).read L) x ↔
      ∀ j, Tapped W S.P.angle.cut H m (X W j x) ∧ Tapped W S.P.angle.cut H m (Z W j x) := by
  rw [State.sees_reserve, and_iff_right hx]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  rfl

theorem sees_mix :
    W.Sees ((S.mixTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x + Z W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [mixTest, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  rw [Test.read_add, World.sees_sup, State.sees_taps, and_iff_right hx.assigns]
  refine and_congr_right fun _ => ?_
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_mix, ← cipherFlag_mulVec]
  simp only [Act.mix, Sum.elim_inl, Sum.elim_inr, add_zero]
  rfl

theorem sees_flag :
    W.Sees ((S.flagTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [flagTest, State.neutralTest, add_assoc, State.lockTest, add_right_comm _ (∑ _, _) _,
    S.flagTaps_eq z.U, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  simp only [Test.read_add, World.sees_sup, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, hx.assigns, true_and, Finset.mem_univ, forall_true_left,
    flagged_iff, forall_and]
  rfl

theorem archive_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h₁ : W.Sees (S.archive.read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (S.archive.read L) x := by
  rw [sees_archive, State.oldMarks, Packet.sees_markers] at h₁ h₂ ⊢
  refine ⟨⟨hx,?_⟩, h₁.2.1, h₂.2.2⟩
  rintro ⟨a,i|i⟩
  · exact h₁.1.2 (a,.inl i)
  · exact h₂.1.2 (a,.inr i)

theorem new_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h : W.Sees (S.newMarks.read L) (fun n w => S.splice (x n w) (y n w))) :
    W.Sees (S.newMarks.read L) x := by
  simp only [State.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker] at h ⊢
  exact ⟨hx, fun a ha => ⟨hx, fun τ ht => ⟨hx, ((h.2 a ha).2 τ ht).2⟩⟩⟩

theorem feeds_scaled {r t : ℝ}
    (h : W.Sees ((S.newMarks.scale r).read L) x)
    (j : A × Fin q) (le : 4*t ≤ r*S.top) (τ : Gal(K/ℚ)) :
    L.Feeds W S.P.angle.cut ⟨τ,S.band⟩ t
      (fun n w => S.X j (x n w) (.inl (s.slot τ))) := by
  simp only [State.newMarks_eq_sum, map_sum, Packet.scale_marker, Test.read_sum,
    World.sees_finset_sup, Packet.sees_marker] at h
  unfold State.X State.primed
  refine ScaledModel.Feeds.pointwise_sum fun a _ => ?_
  exact (S.P.feeds_out x (a,.inl (.inl (s.slot τ))) le
    (((h.2 a (Finset.mem_univ _)).2 τ (Finset.mem_univ _)).2) _).smul _

theorem archive_of_mix (h : W.Sees ((S.mixTest z.U z.t v).read L) x) :
    W.Sees (S.archive.read L) x := by
  obtain ⟨ho, -, hf,hz⟩ := sees_mix.mp h
  exact sees_archive.mpr ⟨ho, fun j => (hf j).basal.left (hz j), hz⟩

theorem flag_unswap
    (hr : Ready z S m H)
    (hx : W.Assigns (fun _ => S.P.env) x)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w)))
    (ha : W.At (up H) y) :
    W.Sees ((S.flagTest z.U z.t v).read L) x := by
  obtain ⟨ho, -, hz⟩ := sees_archive.mp (archive_unswap hx (archive_of_mix h₁) h₂)
  obtain ⟨-, hn,hf,-⟩ := sees_mix.mp h₁
  exact sees_flag.mpr ⟨ho, new_unswap hx hn, fun j => (hf j).left (flagged_of_at
    (hy.typed (.of_forall fun _ => S.P.typed (S.Z j))) (hy.zero.map (fun _ => S.Z j))
    (ha.map (fun _ => S.Z j)) (hr.ceil _)), hz⟩

end Eval
end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/CostBounds.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open ProbeCalculus WindowPrice Cone Filter Profile

section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}

def Afford (R B : Read L A) (d : ℝ) : Prop :=
  R.UB B (Asymptotic.const u d)

namespace Afford

variable {R R' B B' : Read L A} {d d' : ℝ}

theorem mono (h : Afford R B d) (hr : R' ≤ R) (hb : B ≤ B') :
    Afford R' B' d :=
  Read.UB.mono h hr hb

theorem weaken (h : Afford R B d) (hle : d ≤ d') :
    Afford R B d' :=
  Read.UB.weaken h (Asymptotic.const_le.mpr hle)

theorem trans (h : Afford R B d) (h' : Afford B B' d') : Afford R B' (d+d') := by
  unfold Afford
  rw [map_add]
  exact Read.UB.trans h h'

theorem attach (h : Afford R B d) : Afford (R ⊔ B) B d :=
  (Read.UB.sup_right h B).mono le_rfl (sup_le le_rfl le_rfl)

variable {J : Type*} [Fintype J] {f : J → Read L A}

theorem sum {c : J → ℝ} (h : ∀ j, Afford (f j) B (c j)) :
    Afford (Finset.univ.sup f) B (∑ j, c j) := by
  unfold Afford
  rw [map_sum]
  exact (Read.ub_finset_sup (fun j _ => h j)).mono le_rfl (Finset.sup_le (fun _ _ => le_rfl))

theorem many (h : ∀ j, Afford (f j) B d) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d) := by
  simpa using sum h

theorem one {a : ℝ} (h : ∀ j, Afford (f j) B d)
    (h' : ∃ j, Afford (f j) B (d - a)) :
    Afford (Finset.univ.sup f) B (Fintype.card J * d - a) := by
  classical
  obtain ⟨j,hj⟩ := h'
  have hs := sum (B := B) (f := f) (c := fun i => d - if i = j then a else 0) (by
    intro i
    split
    · exact ‹i = j› ▸ hj
    · simpa using h i)
  simpa [Finset.sum_sub_distrib] using hs

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {I : Sector} {g : ∀ i, X i → Y i}

theorem read (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P Q : Probe L I Y) (hle : P.defect Q ≤ Asymptotic.const u d)
    (hq : ∀ (W : World L) (x : W.Val X), W.Sees B x → W.Has Q (fun i w => g i (x i w))) :
    Afford (P.read g) B d :=
  ((Probe.read_ub hg P Q).mono le_rfl <| Read.le_iff.mpr fun W x hx =>
    (World.sees_read hg).mpr ⟨hx.assigns,hq W x hx⟩).weaken hle

theorem base (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Y) (hp : Probe.tap 0 ≤ P) (hc : P.cap 0 = Asymptotic.const u d) :
    Afford (A := A) (P.read g) ⊥ d := by
  unfold Afford
  rw [← hc, ← Probe.defect_tap_right hp]
  exact Probe.read_ub_bot hg P

end Afford

end

open NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory

theorem Afford.win {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (D : Band) {h : ℝ} (hh : 0 ≤ h)
    {B : Read L.series (fun _ => A)}
    {g : ℝ → ℝ} (hg : Window 0 g) (hle : ∀ r, 0 < r → g r ≤ D.up 0 h r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W w.cut g (fun i ω => w.x (x i ω))) :
    Afford (w.read L D h 0) B (w.cut.J.mass * (D.len * h - ∫ r, g r ∂logHaar)) := by
  rw [Win.read, Band.lid_zero]
  refine read w.glob_typed _ (L.view w.cut Shape.id 0 g) ?_ (fun W x hx => (hs W x hx).has)
  have hc := L.view_cap_up (c := w.cut) (a := 0) (t := h) D
  rw [up_zero, max_eq_right hh, sub_zero, Probe.cap_zero] at hc
  rw [Probe.defect_of_ge (L.view_mono hg.toRadial (D.window_up ..).toRadial hle),
    hc, ← Probe.cap_zero, L.view_cap_zero hg, ScaledModel.Shape.card_id, Nat.cast_one, one_mul,
    ← map_sub, mul_assoc, ← mul_sub]

end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/Reserve.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval
open Real

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} [NeZero m] {H : ℝ}

abbrev Middle (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  Probe L.series S.P.angle.mid (fun _ => Coord s.m → ModO K m)

def peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Read L.series (fun _ => S.P.env) :=
  (Q.focus S.P.angle.all 0).read (fun _ x => residue m (f x))

theorem sees_peek (Q : Middle L m) (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek Q f) x ↔
      W.Assigns (fun _ => S.P.env) x ∧
      W.Has (Q.focus S.P.angle.all 0) (fun n w => residue m (f (x n w))) :=
  World.sees_read (.of_forall fun _ => S.P.typed _)

theorem sees_peek_tap (hx : W.Assigns (fun _ => S.P.env) x)
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    W.Sees (peek (Probe.tap (up H) : Middle L m) f) x ↔
      Tapped W S.P.angle.cut H m (fun n w => f (x n w)) := by
  rw [sees_peek, and_iff_right hx]
  exact (tapped_iff (c := S.P.angle.cut) (hx.typed (.of_forall fun _ => S.P.typed f))
    (hx.zero.map (fun _ => f))).symm

def allowance (S : State s q A) (m : ℕ) (d H : ℝ) :=
  ∑ _ : Coord s.m,
    S.P.angle.ω * ((H - d) * (Module.finrank ℚ K * log m))

omit [Fintype A] in

private theorem cap_allowance (d H : ℝ) :
    (Probe.tap (up H) : Middle L m).cap (up d) = Asymptotic.const L.U (allowance S m d H) := by
  rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Sector.dot_up, Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
    allowance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring

private theorem peek_upgrade (Q : Middle L m)
    (hle : Q ≤ Probe.tap (up H)) {d gain : ℝ}
    (hc : Asymptotic.const L.U gain ≤ Q.cap (up d))
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Afford (peek (Probe.tap (up H) : Middle L m) f) (peek Q f) (allowance S m d H - gain) := by
  unfold Afford peek
  refine (Probe.read_ub (.of_forall fun _ => S.P.typed _) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ S.P.angle.mid_le, Probe.defect_of_ge hle,
    map_sub, ← cap_allowance]
  unfold Probe.cap at *
  exact le_sub_comm.mp (by rwa [sub_sub_sub_cancel_left])

abbrev Doors (z : Scene s) (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  ∀ j : A × Fin q, L.FlagOverlap S.κ_pos s S.P.angle.cut (S.d j.1) z.t z.U (z.loss v) m

variable (P : Doors z L m)

def reserveReading : Read L.series (fun _ => S.P.env) :=
  S.archive.read L ⊔ Finset.univ.sup fun j => peek (P j).probe (S.Z j)

private theorem archive_le_reserveReading : S.archive.read L ≤ reserveReading P := le_sup_left

private theorem up_X (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.X j)) (reserveReading P)
      (allowance S m (S.d j.1) H) := by
  let d := S.d j.1
  have hle : d ≤ H := (le_add_of_nonneg_right z.U_pos.le).trans (hr.ceil _)
  rw [← sub_zero (allowance ..)]
  refine (peek_upgrade (Probe.tap (up d))
    (Probe.tap_mono (by simp [hle])) (by simp [Probe.cap, d]) _).mono le_rfl ?_
  refine le_trans ?_ (archive_le_reserveReading P)
  exact Read.le_iff.mpr fun W x hx => (sees_peek_tap hx.assigns (S.X j)).mpr
    ((sees_archive.mp hx).2.1 j).dvd

private theorem up_Z (hr : Ready z S m H) (j : A × Fin q) :
    Afford (peek (Probe.tap (up H) : Middle L m) (S.Z j)) (reserveReading P)
      (allowance S m (S.d j.1) H - S.P.angle.ω * z.gain v) := by
  have hle := (P j).ceil.trans (Probe.tap_mono (b := up H)
    (fun _ _ => by simpa using hr.ceil j.1))
  refine (peek_upgrade (P j).probe hle ?_ (S.Z j)).mono le_rfl
    (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))
  simpa only [Angle.cut_J, Angle.mass_mid] using! (P j).le_cap

private theorem afford_sup {R T B : Read L.series (fun _ => S.P.env)} {c d : ℝ}
    (h : Afford R B c) (k : Afford T B d) : Afford (R ⊔ T) B (c+d) := by
  unfold Afford at *
  simpa using h.sup k

theorem upgrade [Nonempty A] (hr : Ready z S m H) :
    Afford ((S.archivePlus m H).read L) (reserveReading P)
      (S.denom * (S.resCost .idle m H - z.gain v)) := by
  rw [mul_sub, ← S.sum_j_const (z.gain v), S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  let both (j : A × Fin q) :=
    peek (Probe.tap (up H) : Middle L m) (S.X j) ⊔
    peek (Probe.tap (up H) : Middle L m) (S.Z j)
  have hrsv : (S.reserve .idle m H).read L ≤ Finset.univ.sup both := by
    refine Read.le_iff.mpr fun W x hx => (sees_idle_reserve hx.assigns).mpr fun j => ?_
    obtain ⟨a,b⟩ := World.sees_sup.mp ((World.sees_finset_sup.mp hx).2 j (Finset.mem_univ j))
    exact ⟨(sees_peek_tap hx.assigns _).mp a, (sees_peek_tap hx.assigns _).mp b⟩
  rw [State.archivePlus, add_comm, Test.read_add]
  refine (Afford.sum ?_).attach.mono (sup_le_sup hrsv (archive_le_reserveReading P)) le_rfl
  intro j
  rw [Fintype.sum_sum_type, add_sub_assoc]
  simp only [Act.idle, add_zero]
  exact afford_sup (up_X P hr j) (up_Z P hr j)

theorem reserveReading_unswap
    (hr : Ready z S m H)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (reserveReading P) y := by
  refine World.sees_sup.mpr ⟨archive_unswap hy h₂ (archive_of_mix h₁),
    World.sees_finset_sup.mpr ⟨hy, fun j _ => (sees_peek _ _).mpr ⟨hy,?_⟩⟩⟩
  obtain ⟨-,hn,hf,hz⟩ := sees_mix.mp h₁
  refine (hf j).flagOverlap (P j) (hz j) ?_
  exact feeds_scaled (r := 1) (by simpa using hn) j (by rw [one_mul]; exact hr.top _)

end Eval
end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/ShallowMarkers.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Cell

variable (L : ScaledModel v S.κ) (l : ℝ) (j : A × Fin q) (b : Bool)

def win (i : Letter s.m) (o : Slot K) : Read L.series (fun _ => S.P.env) :=
  (S.P.markerWin (j.1,i) o b j.2).read L (S.P.angle.leaf o.band) l 0

def live : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun τ : Gal(K/ℚ) =>
    win L l j b (.inl (.inl (s.slot τ))) ⟨τ, S.band⟩

def full : Read L.series (fun _ => S.P.env) :=
  (Finset.univ.sup fun o : S.old j.1 =>
    Finset.univ.sup fun i => win L l j b i o) ⊔ live L l j b

theorem shallow_le (ht : 0 < S.top) :
    (shallow S l).read L ≤ Finset.univ.sup fun j => Finset.univ.sup fun b => full L l j b := by
  rw [shallow, State.marks, S.oldMarks_eq_sum, S.newMarks_eq_sum]
  simp only [map_add, map_sum, Packet.scale_marker, div_mul_cancel₀ _ ht.ne',
    Test.read_add, Test.read_sum, Packet.read_marker, sup_le_iff, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro x o i b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_left (Finset.le_sup_of_le
        (Finset.mem_univ o) (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))))
  · intro x τ b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_right (Finset.le_sup_of_le
        (Finset.mem_univ τ) le_rfl)))

def limit (S : State s q A) (l : ℝ) :=
  (s.band.len + 3 * S.P.angle.η) * l

structure Plan (d : ℝ) (coupon : Slot K → ℝ) : Prop where
  live_cost (j : A × Fin q) (b : Bool) :
    Afford (live L l j b) ⊥ (S.P.angle.ω * (Module.finrank ℚ K * limit S l - d))
  use_coupon (j : A × Fin q) (b : Bool) (o : Slot K) (hlen : o.band.len = s.band.len) :
    ∃ i, Afford (win L l j b i o) (live L l j b)
      (S.P.angle.ω * (limit S l - coupon o))

omit [Fintype A] in
private theorem length_limit (hl : 0 ≤ l) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    (S.P.angle.leaf o.band).len * l ≤ limit S l := by
  apply mul_le_mul_of_nonneg_right _ hl
  rw [← hlen]
  exact S.P.angle.leaf_len_le _

theorem win_save [L.WindowLaws] (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len)
    {B : Read L.series (fun _ => S.P.env)}
    {g : ℝ → ℝ} (hg : Window 0 g)
    (hle : ∀ r, 0 < r → g r ≤ (S.P.angle.leaf o.band).up 0 l r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W (.full (S.P.angle.side b)) g
        (o.σ⁻¹ • fun n w => S.P.sig (j.1,i) b j.2 (x n w))) :
    Afford (win L l j b i o) B (S.P.angle.ω * (limit S l - ∫ r, g r ∂logHaar)) := by
  refine (Afford.win _ _ hl hg hle hs).weaken ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (length_limit l hl o hlen) _) S.P.angle.omega_pos.le

variable [L.WindowLaws]

theorem win_full (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    Afford (win L l j b i o) ⊥ (S.P.angle.ω * limit S l) := by
  refine Afford.weaken (Win.read_ub_bot L _ hl le_rfl) ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (length_limit l hl o hlen) S.P.angle.omega_pos.le

namespace Plan

variable {L l} {z : Scene s} {m : ℕ} {H : ℝ} {d : ℝ} {coupon : Slot K → ℝ}
variable (h : Plan L l d coupon) (hl : 0 ≤ l) (hr : Ready z S m H)
include h hl hr

private theorem old_cost (o : S.old j.1) :
    Afford (Finset.univ.sup fun i => win L l j b i o) (live L l j b)
      (S.P.angle.ω * (Fintype.card (Letter s.m) * limit S l - coupon o)) := by
  have hlen := hr.len _ _ (show o.1 ∈ _ from Multiset.coe_mem)
  rw [mul_sub, mul_left_comm]
  refine Afford.one (fun i => (win_full L l j b hl i o hlen).mono le_rfl bot_le) ?_
  rw [← mul_sub]
  exact h.use_coupon j b o hlen

private theorem full_cost :
    Afford (full L l j b) ⊥
      (S.P.angle.ω * ((Multiset.card (S.old j.1) * (Fintype.card (Letter s.m) * limit S l)
        - ∑ o : S.old j.1, coupon o) + (Module.finrank ℚ K * limit S l - d))) := by
  rw [mul_add]
  refine Afford.trans (Afford.attach ?_) (h.live_cost j b)
  rw [← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Afford.sum (h.old_cost j b hl hr)

theorem bound [Nonempty A] :
    S.cost L.testPrice (shallow S l) ≤
      capAt S l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [State.cost, div_le_iff₀' hr.denom_pos, ← Asymptotic.const_le (u := L.U), L.const_testPrice]
  have ub := Afford.sum fun j => Afford.many fun b => h.full_cost j b hl hr
  have ua := ub.mono (shallow_le L l hr.top_pos) le_rfl
  have uc := Read.UB.cost ua
  rw [Read.cost_bot, zero_add] at uc
  refine uc.trans (Asymptotic.const_le.mpr (le_of_eq ?_))
  rw [Fintype.card_bool, Nat.cast_ofNat, ← Finset.mul_sum]
  let old := (Fintype.card (Letter s.m) : ℝ) * limit S l
  let net := (Module.finrank ℚ K : ℝ) * limit S l - d
  let rebate (x : A) := ∑ o : S.old x, coupon o
  rw [S.sum_j_denom (fun x => Multiset.card (S.old x) * old - rebate x + net)]
  dsimp only [old, net, rebate]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul, ← State.h]
  unfold capAt limit
  ring

end Plan
end Cell
end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/Exchange.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

open Eval

variable (L : ScaledModel v S.κ) {z : Scene s} {m : ℕ} {H : ℝ}

private theorem decouple [NeZero m] (P : Doors z L m) (hr : Ready z S m H) :
    ((S.flagTest z.U z.t v).read L).cost + (reserveReading P).cost ≤
      ((S.mixTest z.U z.t v).read L).cost + (S.archive.read L).cost := by
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap (.of_forall fun _ => S.swapZ_isIso)]
  refine Read.cost_decouple ?_ (Read.tap (up H) (fun _ => id)) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local), World.sees_prod,
      World.sees_right]
    rintro ⟨ha,h,k⟩
    exact ⟨ha,reserveReading_unswap P (x := fun n w => (x n w).1)
      hr (World.assigns_prod.mp ha).2 h k⟩
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local),
      World.sees_prod, World.sees_left, World.sees_right, World.sees_tap]
    rintro ⟨⟨ha,h,k⟩,-,-,ht⟩
    obtain ⟨hx,hy⟩ := World.assigns_prod.mp ha
    exact ⟨ha,flag_unswap hr hx hy h k ht⟩

theorem exchange_lab [Nonempty A] [L.WindowLaws]
    (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (S.flagTest z.U z.t v) +
      S.cost L.testPrice (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost L.testPrice (S.mixTest z.U z.t v) + S.cost L.testPrice S.archive := by
  have : NeZero m := ⟨hr.m_pos.ne'⟩
  let P : Doors z L m := fun j =>
    (hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _ (hr.basal j.1)).some
  rw [show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros; ring, sub_le_iff_le_add]
  unfold State.cost
  rw [← add_div, ← add_div, div_le_iff₀' hr.denom_pos, mul_add, mul_div_cancel₀ _ hr.denom_pos.ne',
    ← Asymptotic.const_le (u := L.U)]
  simp only [map_add, L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl (Read.UB.cost (upgrade P hr))
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add (decouple L P hr) le_rfl

end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/Markers.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

open Cell

variable {z : Scene s} {m : ℕ} {H : ℝ}

section Far

variable [IsGalois ℚ K] [JetAPI K]
    (L : ScaledModel v S.κ) [L.WindowLaws]

private theorem far_plan (hu : v.abv (discr K) = 1) :
    Plan L (Echo.depth s.band v.resPrime) 0
      (fun o => Echo.amount s.band S.κ o.band v.resPrime) := by
  have hl := (Echo.depth_pos s.band v.resPrime).le
  constructor
  · intro j b
    rw [sub_zero, mul_left_comm, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    exact Afford.many fun _ => win_full L _ j b hl _ _ (s.band.len_scale _ S.κ_pos)
  · intro j b o hlen
    let τ := o.σ * frob v
    refine ⟨.inl (.inl (s.slot τ)), win_save L _ j b hl _ o hlen
      (Echo.window _ S.κ_pos _ _) (fun r _ => Echo.le_old _ S.κ_pos _ _ _ r) ?_⟩
    intro W x hx
    have h := (World.sees_finset_sup.mp hx).2 τ (Finset.mem_univ _)
    rw [win, Win.sees_read, Band.lid_zero] at h
    rw [show o.σ⁻¹ = frob v * τ⁻¹ by simp [τ], mul_smul]
    have hw := Echo.window s.band S.κ_pos o.band v.resPrime
    refine JetAPI.realizesProfile_frob S.κ_pos hu hw (fun _ => Echo.low _ S.κ_pos _ _) ?_
    exact h.2.mono (Band.window_up ..).toRadial
      (hw.dilate (Echo.p_pos _)).toRadial (fun r _ => Echo.le_new _ S.κ_pos _ _ _ r)

theorem far_lab [Nonempty A] (hv : v ∉ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime := by
  simpa only [State.rebate, mul_zero, sub_zero] using
    (far_plan L (z.covers.disc v hv)).bound (Echo.depth_pos ..).le hr

end Far

section Near

open MeasureTheory

variable [IsGalois ℚ K] (L : ScaledModel v S.κ) [L.WindowLaws]

private theorem live_near (hz : Prepared z) (hv : v ∈ z.small)
    (j : A × Fin q) (b : Bool) :
    Afford (live L z.low j b) ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * limit S z.low - 2*z.loss v)) := by
  have hk := S.κ_pos
  obtain ⟨p⟩ := hz.leaf _ hv L hk (S.P.angle.side b)
  let f (i : s.Rows) := S.P.sig (j.1, .inl (.inl i)) b j.2
  let y (_ : L.ι) (x : S.P.Assign) (i : s.Rows) := modO p.N (f i x)
  have ty : ∀ᶠ n in L.U, S.P.env.Typed (S.P.angle.side b) (y n) :=
    .of_forall fun _ _ _ h => funext fun _ => congrArg _ (S.P.typed_sig _ _ _ h)
  let R : Read L.series (fun _ => S.P.env) := p.probe.read y
  have base : Afford R ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * s.band.len * z.low - 2*z.loss v)) :=
    Afford.base ty p.probe p.floor (by rw [p.cap, Angle.mass_side])
  let D := s.band.scale (S.κ/2) (by positivity)
  have hi : ∫ r, D.up 0 z.low r ∂logHaar = s.band.len * z.low := by
    simpa only [max_eq_right z.low_pos.le, sub_zero, D, Band.len_scale] using D.integral_up 0 z.low
  have hle (r) (hr : 0 < r) :
      D.up 0 z.low r ≤ (S.P.angle.leaf S.band).up 0 z.low r := by
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, Band.up_of_mem]
      apply S.P.angle.mem_leaf_of_double
      rw [State.band, Band.mem_scale, show 2*r/S.κ = r/(S.κ/2) by field_simp]
      exact (Band.mem_scale ..).mp hd
    · rw [D.up_of_notMem _ _ hd]; exact (Band.window_up ..).le hr
  have higher : Afford (live L z.low j b) R
      (Module.finrank ℚ K * (S.P.angle.ω * (limit S z.low - s.band.len * z.low))) := by
    rw [← hi, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    refine Afford.many fun τ => win_save L _ _ _ z.low_pos.le _ _ (s.band.len_scale _ hk)
      (D.window_up _ _) hle ?_
    intro W x hx
    obtain ⟨ha,hp⟩ := (World.sees_read ty).mp hx
    exact p.supply (fun i n w => f i (x n w))
      (fun _ => ha.typed (.of_forall fun _ => S.P.typed_sig ..))
      (fun i => ha.zero.map (fun _ => f i)) hp τ
  exact (higher.trans base).weaken (le_of_eq (by ring))

theorem near_lab [Nonempty A] (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S z.low) ≤ capAt S z.low - 4*z.loss v := by
  have plan : Plan L z.low (2*z.loss v) (fun _ => 0) := by
    refine ⟨live_near L hz hv, ?_⟩
    intro j b o hlen
    simp only [sub_zero]
    exact ⟨.inl (.inr 0), (win_full L _ _ _ z.low_pos.le _ _ hlen).mono le_rfl bot_le⟩
  rw [show 4*z.loss v = 2*(2*z.loss v) by ring]
  simpa using plan.bound z.low_pos.le hr

end Near

end OAI.NumberTheory.Beal.SpectralBound

end
end
end

/- OAI/NumberTheory/Beal/SpectralBound/WarmComparisons.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
variable {z : Scene s} {m : ℕ} {H : ℝ}

private theorem slot_request (hr : Ready z S m H)
    {L : ScaledModel v S.κ} {W : World L.series}
    {x : W.Val (fun _ => S.P.Assign)}
    {r : ℝ} (hr0 : 0 < r)
    (hx : W.Sees (((S.neutralTest z.U).scale r).read L) x)
    (j : A × Fin q) (τ : Gal(K/ℚ)) :
    ∃ slot : W.Val (fun _ => 𝓞 K),
      L.Feeds W S.P.angle.cut ⟨τ,S.band⟩ (r*(S.d j.1 + z.U)) slot ∧
      W.HasTapMod S.P.angle.cut (r*(S.d j.1 + z.U)) 0
        (fun n w => slot n w - ∑ i, s.L (s.slot τ) i * (S.signals z.t).y j (x n w) i) := by
  simp only [State.neutralTest, State.marks, State.lockTest, map_add, Test.read_add,
    World.sees_sup] at hx
  obtain ⟨⟨-,hn⟩,hc,-⟩ := hx
  refine ⟨_, Eval.feeds_scaled hn j ?_ τ, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr.top _) hr0.le
  simp only [map_sum, State.scale_ask, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, Finset.mem_univ, forall_true_left] at hc
  exact ((hc.2 j).2 (s.slot τ)).2

private theorem supply (hr : Ready z S m H) (v : FinPlace K) :
    NeutralSubstitution.Supply s (S.signals z.t) (S.neutralTest z.U) S.κ_pos (z.U - z.t) v := by
  intro a ha _ L W x hx j τ
  rw [show (S.signals z.t).t j + (z.U - z.t) = S.d j.1 + z.U by
    simp only [State.signals]; ring]
  rw [map_add, Test.read_add, World.sees_sup] at hx
  obtain ⟨slot, hs, ht⟩ := slot_request hr ha hx.1 j τ
  rw [← sub_sub_cancel slot (fun i w => ∑ k,
    s.L (s.slot τ) k * (S.signals z.t).y j (x i w) k)]
  exact hs.sub (.exact ht)

variable [IsGalois ℚ K] [JetAPI K] [Profiles]

private theorem record [Nonempty A] (P : PriceSystem K)
    (hz : Prepared z) (hr : Ready z S m H)
    (rule : NeutralSubstitution.Rule P s) :
    Record z S m H P.C (fun v => P.W v S.κ) where
  neutral F hd := by
    simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    have hl : (S.signals z.t).Large s :=
      ⟨fun j => z.width_lt.le.trans (le_add_of_nonneg_left (hr.basal j.1)),
       fun j v => (z.flag_lt v).le.trans (le_add_of_nonneg_left (hr.basal j.1))⟩
    simpa only [State.neutralTest_add, sub_zero, State.fee_neutralTest, State.flagTest]
      using rule _ _ hl (S.neutralTest_pure z.U) S.κ_pos (sub_pos.mpr z.t_lt)
        (.of_forall (supply hr)) z.small F
        (fun v hv => by_contra fun h => hv (z.covers.flag v h).1) hd
  archive v := div_le_div_of_nonneg_right (P.dom v S.κ_pos S.archive_pure) hr.denom_pos.le
  archivePlus v := by
    rw [State.cost, State.cost, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    simpa only [Finset.sum_singleton, State.fee_archivePlus] using
      P.pf_pure S.κ_pos {v} (S.archivePlus_pure m H)
  recession v T ht l h0 hl := by
    have htop := hr.top_pos
    have hs : l / S.top ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h0 htop.le, (div_le_one htop).mpr hl⟩
    simp only [State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
    exact div_le_div_of_nonneg_right
      (P.recession_add v S.κ_pos hs ht.pure S.marks) hr.denom_pos.le
  near v hv := by
    unfold State.cost
    refine TestPrice.transferLE (P.W_transfer v S.κ_pos) (fun oracle => oracle.cost (shallow S z.low) / S.denom) (fun oracle => capAt S z.low - 4 * z.loss v) (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (shallow S z.low))) S.denom) (TestPrice.Aff.const (capAt S z.low - 4 * z.loss v)) ?_
    exact fun L => near_lab L hz hv hr
  far v hv := by
    unfold State.cost
    refine TestPrice.transferLE (P.W_transfer v S.κ_pos) (fun oracle => oracle.cost (shallow S (Echo.depth s.band v.resPrime)) / S.denom) (fun oracle => capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime) (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (shallow S (Echo.depth s.band v.resPrime)))) S.denom) (TestPrice.Aff.const (capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime)) ?_
    exact fun L => far_lab L hv hr
  exchange v hv := by
    unfold State.cost
    refine TestPrice.transferLE (P.W_transfer v S.κ_pos) (fun oracle => oracle.cost (S.flagTest z.U z.t v) / S.denom + oracle.cost (S.archivePlus m H) / S.denom - S.resCost Act.idle m H + z.gain v) (fun oracle => oracle.cost (S.mixTest z.U z.t v) / S.denom + oracle.cost S.archive / S.denom) (TestPrice.Aff.add (id (TestPrice.Aff.sub (id (TestPrice.Aff.add (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.flagTest z.U z.t v))) S.denom)) (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.archivePlus m H))) S.denom)))) (id (TestPrice.Aff.const (S.resCost Act.idle m H))))) (id (TestPrice.Aff.const (z.gain v)))) (TestPrice.Aff.add (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.mixTest z.U z.t v))) S.denom)) (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost S.archive)) S.denom))) ?_
    exact fun L => exchange_lab L hz hv hr

theorem source (P : PriceSystem K) (s : Input K) (rule : NeutralSubstitution.Rule P s) :
    Source s P.C := by
  obtain ⟨z,hz⟩ := exists_prepared s
  exact ⟨z, fun S m H hr => ⟨_, record P hz hr rule⟩⟩

end OAI.NumberTheory.Beal.SpectralBound

end
end

/- OAI/NumberTheory/Beal/SpectralBound/Inequality.lean -/
section
namespace OAI.NumberTheory.Beal.Spectral

theorem inequality : SpectralInequality := by
  intro K _ _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K
  have := Jets.jets K
  have h := SpectralBound.source P s (NeutralSubstitution.rule PrimeEstimate.result P s)
  exact SpectralBound.bound PrimeEstimate.result h (Calibration.calibrate s P)

end OAI.NumberTheory.Beal.Spectral

end

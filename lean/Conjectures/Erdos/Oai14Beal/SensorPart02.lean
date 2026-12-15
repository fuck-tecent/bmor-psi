import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.SensorPart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Sensor/Regions.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Sensor

open MeasureTheory Profile Set

variable (B : Band)

def rate (n : ℕ) : ℝ := (bandAt B n).lo / (1 - ratio B)

def lead (n : ℕ) (r : ℝ) : ℝ := rate B n / r - n

theorem rate_pos (n : ℕ) : 0 < rate B n :=
  div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _))

theorem lo_succ (n : ℕ) : (bandAt B (n+1)).lo = (bandAt B n).hi := by
  rw [bandAt_lo, bandAt_hi, pow_succ, div_mul_eq_div_div_swap]
  rw [show B.lo / ratio B = B.hi by
    unfold ratio; field_simp [B.pos.ne']]

theorem lo_mono : Monotone (fun n => (bandAt B n).lo) :=
  monotone_nat_of_le_succ fun n => (bandAt B n).lt.le.trans_eq (lo_succ ..).symm

theorem lo_base (n : ℕ) : B.lo ≤ (bandAt B n).lo := by
  simpa using lo_mono B (Nat.zero_le n)

theorem rate_succ (n : ℕ) : rate B (n+1) = rate B n + (bandAt B n).hi := by
  have h : (bandAt B n).lo = ratio B * (bandAt B n).hi :=
    (div_eq_iff (bandAt B n).hi_pos.ne').mp (ratio_bandAt B n)
  have : 0 < 1 - ratio B := sub_pos.mpr (ratio_lt _)
  rw [rate, lo_succ, rate, h]
  field_simp
  ring

theorem lead_succ (n : ℕ) (r : ℝ) :
    lead B (n+1) r - lead B n r = (bandAt B n).hi / r - 1 := by
  rw [lead, rate_succ, add_div, lead]
  push_cast
  ring

variable {N : ℕ}

def region (j : Fin (N+1)) : Set ℝ :=
  if j = Fin.last N then Ici (bandAt B j.val).lo else (bandAt B j.val : Set ℝ)

theorem region_cast (j : Fin N) : region B j.castSucc = (bandAt B j.val : Set ℝ) := by
  simp [region]

theorem measurableSet_region (j : Fin (N+1)) : MeasurableSet (region B j) := by
  unfold region; split
  · exact measurableSet_Ici
  · exact Band.measurableSet _

variable {B}

theorem mem_region {j : Fin (N+1)} {r : ℝ} :
    r ∈ region B j ↔
      (bandAt B j.val).lo ≤ r ∧ (j ≠ Fin.last N → r < (bandAt B j.val).hi) := by
  unfold region
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h, Band.mem_iff]

theorem region_subset (B : Band) (j : Fin (N+1)) :
    region B j ⊆ Ici B.lo := fun _ h => (lo_base ..).trans (mem_region.mp h).1

theorem region_unique {j k : Fin (N+1)} {r : ℝ}
    (hj : r ∈ region B j) (hk : r ∈ region B k) : j = k := by
  wlog h : j ≤ k
  · exact (this hk hj (le_of_not_ge h)).symm
  by_contra hne
  have hlt : j < k := lt_of_le_of_ne h hne
  have hj' := (mem_region.mp hj).2 (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _)))
  rw [← lo_succ] at hj'
  exact (not_lt_of_ge ((lo_mono B (Nat.succ_le_iff.mpr hlt)).trans (mem_region.mp hk).1)) hj'

private theorem mem_region_of_min {r : ℝ} (hr : B.lo < r)
    (he : ∀ n, r ≠ (bandAt B n).hi)
    {j : Fin (N+1)} (hj : ∀ k : Fin (N+1), lead B j.val r ≤ lead B k.val r) :
    r ∈ region B j := by
  have hp := B.pos.trans hr
  rw [mem_region]
  constructor
  · cases j using Fin.cases with
    | zero => simpa using hr.le
    | succ j =>
      rw [Fin.val_succ, lo_succ, ← div_le_one hp, ← sub_nonpos, ← lead_succ]
      exact sub_nonpos.mpr (hj j.castSucc)
  · intro h
    refine lt_of_le_of_ne ?_ (he _)
    cases j using Fin.lastCases with
    | last => exact False.elim (h rfl)
    | cast j =>
      rw [← one_le_div hp, ← sub_nonneg, ← lead_succ]
      exact sub_nonneg.mpr (hj j.succ)

variable (B)

structure Winner (j : Fin (N+1)) (r : ℝ) : Prop where
  gt : B.lo < r
  mem : r ∈ region B j
  lt {k : Fin (N+1)} : k ≠ j → lead B j.val r < lead B k.val r

theorem ae_winner (N : ℕ) :
    ∀ᵐ r ∂logHaar, r < B.lo ∨ ∃ j : Fin (N+1), Winner B j r := by
  have h (x : ℝ) : ∀ᵐ r ∂logHaar, r ≠ x := by simp [ae_iff]
  filter_upwards [h B.lo, ae_all_iff.mpr (fun n => h (bandAt B n).hi)] with r hr he
  rcases hr.lt_or_gt with hr|hr
  · exact .inl hr
  · obtain ⟨j,hj⟩ := Finite.exists_min (fun j : Fin (N+1) => lead B j.val r)
    have hj' := mem_region_of_min hr he hj
    refine .inr ⟨j, hr, hj', fun {k} hk => ?_⟩
    exact lt_of_not_ge fun h => hk <| region_unique
      (mem_region_of_min hr he fun _ => h.trans (hj _)) hj'

theorem integrableOn_region_inv (j : Fin (N+1)) :
    IntegrableOn (fun r => r⁻¹) (region B j) logHaar :=
  (logHaar_integrableOn_Ici_inv B.pos).mono_set (region_subset ..)

theorem integral_region_inv (j : Fin (N+1)) :
    ∫ r in region B j, r⁻¹ ∂logHaar = prob B j / B.lo := by
  unfold prob region
  split
  · rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      logHaar_integral_Ioi_inv (bandAt _ _).pos, bandAt_lo, inv_div, mul_one]
  · rw [Band.integral_inv, Band.width, ← lo_succ, one_div, one_div,
      bandAt_lo, bandAt_lo, inv_div, inv_div, pow_succ]
    ring

end OAI.NumberTheory.Beal.Sensor

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Trajectory.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Sensor

open Filter

structure Trajectory (N : ℕ) where
  B : Band
  h : ℝ
  pos : 0 < h
  off : ℝ
  large : (N : ℝ) ≤ off
  top : Fin (N+1) → ℝ
  last : top (Fin.last N) = 0

namespace Trajectory

variable {N : ℕ} (z : Trajectory N)

def curve (γ : Fin (N+1) → ℝ) (T : ℝ) : Curve N where
  H := z.h*T^2
  Q := z.h*T^2 * z.B.lo
  level j := (z.off - j.val) * (z.h*T) + z.top j
  slope j := rate z.B j.val * (z.h*T) + γ j

def port (d : ℝ) (σ : Fin N → ℝ) (T : ℝ) : Port N where
  level j := (d - j.val) * (z.h*T)
  slope j := rate z.B j.val * (z.h*T) + σ j

theorem eventually_step {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T in atTop, b ≤ a * (z.h*T) :=
  ((tendsto_id.const_mul_atTop z.pos).const_mul_atTop ha).eventually
    (eventually_ge_atTop b)

private theorem eventually_nonneg {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T in atTop, 0 ≤ a * (z.h*T) + b :=
  (z.eventually_step ha (-b)).mono fun _ h => by linarith

private theorem eventually_affine {a a' : ℝ} (ha : a < a') (b b' : ℝ) :
    ∀ᶠ T in atTop, a * (z.h*T) + b ≤ a' * (z.h*T) + b' := by
  filter_upwards [z.eventually_step (sub_pos.mpr ha) (b-b')] with T h
  linarith

private theorem eventually_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ T in atTop, b * (z.h*T) + c ≤ a * (z.h*T^2) := by
  filter_upwards [z.eventually_step one_pos (max c 0),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (b+1))] with T h h'
  change b + 1 ≤ a * T at h'
  rw [one_mul, max_le_iff] at h
  linarith [mul_le_mul_of_nonneg_right h' h.2]

theorem eventually_curve (γ : Fin (N+1) → ℝ) :
    ∀ᶠ T in atTop, (z.curve γ T).Valid := by
  have hl : ∀ᶠ T in atTop, ∀ j, 0 ≤ (z.curve γ T).level j := by
    refine eventually_all.mpr fun j => ?_
    cases j using Fin.lastCases with
    | last =>
      filter_upwards [eventually_ge_atTop 0] with T hT
      simpa only [curve, Fin.val_last, z.last, add_zero] using
        mul_nonneg (sub_nonneg.mpr z.large) (mul_nonneg z.pos.le hT)
    | cast j =>
      have : (j.val : ℝ) < z.off := (Nat.cast_lt.mpr j.isLt).trans_le z.large
      exact z.eventually_nonneg (sub_pos.mpr this) _
  filter_upwards [eventually_gt_atTop 0, hl,
    eventually_all.mpr (fun j : Fin (N+1) => z.eventually_nonneg (rate_pos z.B j.val) (γ j))]
    with T h hl hs
  exact ⟨mul_pos (mul_pos z.pos (pow_pos h _)) z.B.pos, hl, hs⟩

theorem eventually_port {d : ℝ} (hd : z.off ≤ d) (σ : Fin N → ℝ) :
    ∀ᶠ T in atTop, (z.port d σ T).Valid := by
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr (fun j : Fin N => z.eventually_nonneg (rate_pos z.B j.val) (σ j))]
    with T h hs
  refine ⟨fun j => ?_, hs⟩
  exact mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr j.isLt.le).trans (z.large.trans hd)))
    (mul_nonneg z.pos.le h)

variable (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ)

theorem curve_line (T : ℝ) (j : Fin (N+1)) (r : ℝ) :
    (z.curve γ T).line j r =
      (z.off + lead z.B j.val r) * (z.h*T) + (z.top j + γ j / r) := by
  simp only [curve, Curve.line, lead]
  ring

theorem port_line (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.port d σ T).line j r =
      (d + lead z.B j.val r) * (z.h*T) + σ j / r := by
  simp only [port, Port.line, lead]
  ring

theorem line_gap (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.curve γ T).line j.castSucc r - (z.port d σ T).line j r =
      (z.top j.castSucc + (γ j.castSucc - σ j) / r) - (d - z.off) * (z.h*T) := by
  rw [curve_line, port_line, Fin.val_castSucc]
  ring

theorem full (T r : ℝ) :
    (z.curve γ T).full r = max 0 ((1 - z.B.lo / r) * (z.h*T^2)) := by
  simp only [curve, Curve.full]
  congr 1
  ring

variable {r : ℝ}

theorem full_zero (T : ℝ) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).full r = 0 :=
  (z.full γ T r).trans <| max_eq_left <| mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((one_le_div hr).mpr hb)) (mul_nonneg z.pos.le (sq_nonneg T))

theorem cap_zero {T : ℝ} (hc : (z.curve γ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r = 0 :=
  ((Curve.cap_le_full ..).trans_eq (z.full_zero γ T hr hb)).antisymm (hc.radial_cap.le hr)

theorem eventually_cap {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, (z.curve γ T).cap r = (z.curve γ T).line j r := by
  have hl : ∀ᶠ T in atTop, ∀ k, (z.curve γ T).line j r ≤ (z.curve γ T).line k r := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k = j
    · subst k; exact Eventually.of_forall fun _ => le_rfl
    · simp_rw [curve_line]
      exact z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  have hu : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.curve γ T).full r := by
    simp_rw [curve_line, full]
    have : 0 < 1 - z.B.lo / r :=
      sub_pos.mpr ((div_lt_one (z.B.pos.trans hj.gt)).mpr hj.gt)
    exact (z.eventually_quadratic this _ _).mono fun _ h => h.trans (le_max_right ..)
  filter_upwards [hl, hu] with T hl hu
  exact le_antisymm (Curve.cap_le_line ..) (le_min hu (Curve.le_lid _ hl))

theorem eventually_other {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, ∀ k : Fin N, k.castSucc ≠ j →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line k r := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun hk => ?_
  have hl : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.port z.off σ T).line k r := by
    simp_rw [curve_line, port_line]
    exact z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  exact hl.mono fun _ h => (Curve.cap_le_line ..).trans h

end Trajectory

end OAI.NumberTheory.Beal.Sensor

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Depth.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Sensor.Trajectory

open MeasureTheory Set Profile Filter Topology

variable {N : ℕ} (z : Trajectory N)
  (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ) (lower : Bool) (j : Fin N)

private theorem div_bound {r : ℝ} (hb : z.B.lo ≤ r) (x : ℝ) : x / r ≤ |x| / z.B.lo :=
  div_le_div₀ (abs_nonneg _) (le_abs_self _) z.B.pos hb

private theorem cheap {r T d : ℝ} (hc : (z.curve γ T).Valid)
    (hp : (z.port d σ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r ≤ (z.port d σ T).line j r :=
  (z.cap_zero γ hc hr hb).trans_le (hp.line_nonneg j hr)

theorem eventually_exterior {d : ℝ} (hd : z.off < d) :
    ∀ᶠ T in atTop, ∀ r, 0 < r → (z.curve γ T).cap r ≤ (z.port d σ T).line j r := by
  filter_upwards [z.eventually_curve γ, z.eventually_port hd.le σ,
    z.eventually_step (sub_pos.mpr hd)
      (z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo)]
    with T hc hp h r hr
  rcases le_total r z.B.lo with hb|hb
  · exact z.cheap γ σ j hc hp hr hb
  · refine ((z.curve γ T).cap_le_line r j.castSucc).trans ?_
    rw [← sub_nonpos, z.line_gap]
    exact sub_nonpos.mpr ((add_le_add le_rfl (z.div_bound hb _)).trans h)

abbrev sent (T : ℝ) : ℝ → ℝ := (z.port z.off σ T).depth (z.curve γ T) lower j

abbrev target : ℝ → ℝ :=
  (bandAt z.B j.val).lid 0 (z.top j.castSucc) (γ j.castSucc - σ j)

private theorem ae_sent_eq :
    ∀ᵐ r ∂logHaar, ∀ᶠ T in atTop, z.sent γ σ lower j T r = z.target γ σ j r := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  unfold sent target
  rcases he with he|⟨k,hk⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ] with T hc hp
    rw [Port.depth_zero _ _ _ hc hr (z.cheap γ σ j hc hp hr he.le),
      Band.lid_of_notMem]
    exact fun hj => he.not_ge ((lo_base ..).trans hj.1)
  · filter_upwards [z.eventually_curve γ, z.eventually_cap γ hk, z.eventually_other γ σ hk]
      with T hc he ho
    by_cases e : j.castSucc = k
    · subst k
      have hb := hk.mem
      rw [region_cast] at hb
      rw [Band.lid_of_mem _ _ _ _ hb]
      show max 0 (_ - (z.port z.off σ T).line j r) = _
      rw [Port.channel_eq_cap _ _ _ _
          (fun k h => ho k (Fin.castSucc_injective _ |>.ne h)),
        he, z.line_gap, sub_self, zero_mul, sub_zero]
    · rw [Port.depth_zero _ _ _ hc hr (ho j e), Band.lid_of_notMem]
      intro hj
      exact e (region_unique (by rw [region_cast]; exact hj) hk.mem)

private theorem eventually_tail :
    ∀ᶠ T in atTop, ∀ r, z.B.lo ≤ r → 2 * (bandAt z.B j.val).hi ≤ r →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line j r := by
  filter_upwards [eventually_ge_atTop 0,
    z.eventually_step (show (0:ℝ) < 1/2 by norm_num)
      (z.top j.succ + |γ j.succ - σ j| / z.B.lo)]
    with T hT h r hb hr
  refine ((z.curve γ T).cap_le_line r j.succ).trans ?_
  rw [curve_line, port_line]
  have h' : z.top j.succ + γ j.succ / r - σ j / r ≤
      (lead z.B j.val r - lead z.B j.succ.val r) * (z.h*T) := by
    rw [add_sub_assoc, ← sub_div]
    refine ((add_le_add le_rfl (z.div_bound hb _)).trans h).trans ?_
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg z.pos.le hT)
    rw [Fin.val_succ, ← neg_sub, lead_succ]
    have : (bandAt z.B j.val).hi / r ≤ 1 / 2 :=
      (div_le_iff₀ (z.B.pos.trans_le hb)).mpr (by linarith)
    linarith
  linarith

private theorem eventually_bounded :
    ∃ f : ℝ → ℝ, Window 0 f ∧ ∀ᶠ T in atTop,
      Radial 0 (z.sent γ σ lower j T) ∧
      ∀ r, 0 < r → z.sent γ σ lower j T r ≤ f r := by
  let K := z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo
  let s := Icc z.B.lo (2 * (bandAt z.B j.val).hi)
  have hs : IsBand s := isBand_Icc z.B.pos _
  refine ⟨_, hs.window_rise 0 K, ?_⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ, z.eventually_tail γ σ j]
    with T hc hp ht
  refine ⟨hp.radial_depth _ _ hc, fun r hr => ?_⟩
  by_cases h : r ∈ s
  · rw [rise_of_mem _ _ h]
    refine (Port.depth_le _ _ _ hc hr).trans <| max_le_max_left _ <|
      (sub_le_sub_right ((z.curve γ T).cap_le_line r j.castSucc) _).trans ?_
    rw [line_gap, sub_self, zero_mul, sub_zero]
    exact add_le_add le_rfl (z.div_bound h.1 _)
  · rw [rise_of_notMem _ _ h]
    refine le_of_eq (Port.depth_zero _ _ _ hc hr ?_)
    rcases le_total r z.B.lo with hb|hb
    · exact z.cheap γ σ j hc hp hr hb
    · exact ht r hb (le_of_not_ge (fun hr => h ⟨hb,hr⟩))

theorem eventually_window : ∀ᶠ T in atTop, Window 0 (z.sent γ σ lower j T) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  filter_upwards [h] with T hT
  exact hf.of_le hT.1.measurable (fun _ hr => hT.1.le hr) hT.2

theorem tends_sent :
    Tendsto (fun T => ∫ r, |z.sent γ σ lower j T r - z.target γ σ j r| ∂logHaar)
      atTop (𝓝 0) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  have ht : Window 0 (z.target γ σ j) := Band.window_lid ..
  rw [← integral_zero ℝ ℝ (μ := logHaar)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => max (f r) (z.target γ σ j r)) ?_ ?_ ?_ ?_
  · filter_upwards [h] with T hT
    exact (hT.1.measurable.sub ht.measurable).norm.aestronglyMeasurable
  · filter_upwards [h] with T hT
    filter_upwards [logHaar_ae_pos] with r hr
    rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (ht.le hr)).trans ((hT.2 r hr).trans (le_max_left ..)),
      (sub_le_self _ (hT.1.le hr)).trans (le_max_right ..)⟩
  · simpa only [sub_zero] using (hf.sup ht).logIntegrable
  · filter_upwards [z.ae_sent_eq γ σ lower j] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr] with T hT
    rw [hT, sub_self, abs_zero]

end OAI.NumberTheory.Beal.Sensor.Trajectory

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Reduction.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Sensor.Trajectory

open MeasureTheory Set Profile Filter Topology

variable {N : ℕ} (z : Trajectory N) (γ : Fin (N+1) → ℝ)

def reduction (T r : ℝ) : ℝ :=
  (z.curve 0 T).resid r - (z.curve γ T).resid r

theorem reduction_eq (T r : ℝ) :
    z.reduction γ T r = (z.curve γ T).cap r - (z.curve 0 T).cap r := by
  rw [reduction, Curve.resid, Curve.resid, full, full]
  abel

theorem measurable_reduction (T : ℝ) : Measurable (z.reduction γ T) :=
  (Curve.measurable_resid _).sub (Curve.measurable_resid _)

theorem line_shift (T r : ℝ) (j : Fin (N+1)) :
    (z.curve γ T).line j r - (z.curve 0 T).line j r = γ j / r := by
  rw [curve_line, curve_line, Pi.zero_apply, zero_div]
  abel

private theorem lid_shift {K : ℝ} (hK : ∀ j, |γ j| ≤ K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |(z.curve γ T).lid r - (z.curve 0 T).lid r| ≤ K / r := by
  have h (j : Fin (N+1)) :
      |(z.curve γ T).line j r - (z.curve 0 T).line j r| ≤ K / r := by
    rw [line_shift, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hK j) hr.le
  rw [abs_sub_le_iff]
  constructor
  · rw [(z.curve 0 T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).1)
  · rw [(z.curve γ T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).2)

private theorem reduction_le {K : ℝ} (hK : ∀ j, |γ j| ≤ K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |z.reduction γ T r| ≤ K / r := by
  rw [reduction_eq, Curve.cap, Curve.cap, full, full]
  refine (abs_min_sub_min_le_max ..).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact z.lid_shift γ hK T hr

theorem integrable_reduction {T : ℝ}
    (h₀ : (z.curve 0 T).Valid) (h : (z.curve γ T).Valid) :
    Integrable (z.reduction γ T) logHaar := by
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
  exact h₀.radial_resid.logIntegrable_sub h.radial_resid _
    (fun _ => z.reduction_le γ hj T)

private def limiting (r : ℝ) : ℝ :=
  ∑ j, (region z.B j).indicator (fun r => γ j * r⁻¹) r

private theorem ae_limit :
    ∀ᵐ r ∂logHaar, Tendsto (fun T => z.reduction γ T r) atTop (𝓝 (z.limiting γ r)) := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  refine tendsto_const_nhds.congr' ?_
  rcases he with he|⟨j,hj⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    rw [reduction_eq, z.cap_zero γ h hr he.le, z.cap_zero 0 h₀ hr he.le, sub_zero]
    exact Finset.sum_eq_zero (fun _ _ => indicator_of_notMem
      (fun hk => he.not_ge (region_subset _ _ hk)) _)
  · filter_upwards [z.eventually_cap γ hj, z.eventually_cap 0 hj] with T h h₀
    rw [reduction_eq, h, h₀, line_shift,
      limiting, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [indicator_of_mem hj.mem, div_eq_mul_inv]
    · intro k _ hk
      exact indicator_of_notMem (fun hm => hk (region_unique hm hj.mem)) _

private theorem integral_limiting :
    ∫ r, z.limiting γ r ∂logHaar = (∑ j, prob z.B j * γ j) / z.B.lo := by
  unfold limiting
  rw [integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator (measurableSet_region ..), integral_const_mul, integral_region_inv]
    ring
  · intro j _
    exact (integrable_indicator_iff (measurableSet_region ..)).mpr
      ((integrableOn_region_inv ..).const_mul _)

theorem tends_reduction :
    Tendsto (fun T => ∫ r, z.reduction γ T r ∂logHaar) atTop
      (𝓝 ((∑ j, prob z.B j * γ j) / z.B.lo)) := by
  rw [← integral_limiting]
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
  refine tendsto_integral_filter_of_dominated_convergence
    ((Ici z.B.lo).indicator (fun r => |γ j| * r⁻¹))
    (Eventually.of_forall fun T => (z.measurable_reduction γ T).aestronglyMeasurable)
    ?_ ?_ (z.ae_limit γ)
  · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    filter_upwards [logHaar_ae_pos] with r hr
    by_cases hb : r ∈ Ici z.B.lo
    · rw [indicator_of_mem hb, Real.norm_eq_abs, ← div_eq_mul_inv]
      exact z.reduction_le γ hj T hr
    · have hlt : r < z.B.lo := lt_of_not_ge hb
      rw [indicator_of_notMem hb, reduction_eq, z.cap_zero γ h hr hlt.le,
        z.cap_zero 0 h₀ hr hlt.le, sub_zero, norm_zero]
  · exact (integrable_indicator_iff measurableSet_Ici).mpr
      ((logHaar_integrableOn_Ici_inv z.B.pos).const_mul _)

end OAI.NumberTheory.Beal.Sensor.Trajectory

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Seed.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Asymptotic Filter Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [Bose]

variable {b : L.I → ℝ} (hb : ∃ g > 0, ∀ i, L.b i = g * b i)

include hb

private theorem loss (h : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => Seed.loss v.resPrime h (b i) (s / L.b i)) L.u (𝓝 0) := by
  obtain ⟨g, hg, hbg⟩ := hb
  have beq i : L.b i / g = b i := by rw [hbg, mul_div_cancel_left₀ _ hg.ne']
  have bt : Tendsto b L.u atTop := (L.tendsto_b.atTop_div_const hg).congr beq
  refine Bose.tends_seed_loss _ _ bt (div_pos hs hg) (.of_forall fun i => ?_)
  exact le_of_eq (by
    rw [← beq]
    have hp := L.b_pos i
    field_simp)

variable [L.WindowLaws]

theorem win_seed (I : Sector)
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (σ : F →+* L.B)
    (h : ℝ) {s : ℝ} (hs : 0 < s) :
    let P := L.win I .id 0 (fun r => max 0 (h - s / r))
    P.len ≤
      (P.read (fun j x => L.red j (σ (Seed.value F x))) :
        Read L.series (fun j => Env.atom I (Seed (b j.1)))).cost := by
  let d i := Seed.loss v.resPrime h (b i) (s / L.b i)
  have h0 : Asymptotic.pack L.u (LocalModel.U L.B) (fun i => const _ (d i)) = 0 := by
    rw [pack_const, mk_eq_zero.mpr (L.loss hb h hs), map_zero]
  dsimp only
  rw [win_hinge hs, up_zero,
    ← Read.pack_read (A := fun i _ => Env.atom I (Seed (b i)))
      (f := fun i k x => (L.lab i).red k (σ (Seed.value F x)))
      _ (.of_forall fun _ => .of_forall fun _ => Env.typed_atom),
    ← add_zero (Read.cost _), ← h0,
    Probe.len_pack, Read.cost_pack, ← pack_add]
  refine monotone_pack fun i => ?_
  simpa only [Probe.cap_zero] using
    (L.lab i).bose.ask_seed I h (b i) σ (div_pos hs (L.b_pos i))

end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Bounded.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith Asymptotic Filter

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  (v : FinPlace K) (κ : ℝ) (δ : D → ℝ)

private theorem tap_le_id {Y : Type} {a t : ℝ} (h : a ≤ t) {L : ScaledModel v κ} (f : X → Y) :
    (Read.tap (up a) (fun _ => f) : Read L.series (fun _ => A)) ≤
      Read.tap (up t) (fun _ => id) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ht := (World.sees_tap.mp hx).2
  exact World.sees_tap.mpr ⟨hx.assigns, (ht.map (fun _ => f)).cool (by simp [h])⟩

private theorem eventually_list (b : TapList X) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, b.read L.series A ≤ Read.tap (up t) (fun _ => id) := by
  induction b using TapList.induct with
  | zero => simp
  | ask f a =>
    filter_upwards [eventually_ge_atTop a] with t ht L
    rw [TapList.read_ask]
    exact tap_le_id _ _ ht f
  | add _ _ hs hr =>
    filter_upwards [hs, hr] with t h₁ h₂ L
    rw [TapList.read_add]
    exact sup_le (h₁ L) (h₂ L)

variable [Profiles]

private theorem eventually_slot (i : D) (j : Fin N) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, P.slot L δ i j ≤ Read.tap (up t) (fun _ => id) := by
  obtain ⟨a, ha⟩ :=
    ((P.band i j).window_lid 0 (P.top i j) (δ i + (P.win i).slope v κ)).bdd
  filter_upwards [eventually_ge_atTop a] with t ht L
  unfold slot
  refine ((P.win i).read_le_tap_top L ?_).trans (tap_le_id _ _ ht _)
  intro r hr
  specialize ha r ((P.band i j).pos.trans_le hr.1)
  rw [Band.lid_of_mem _ _ _ _ hr] at ha
  exact (le_max_right ..).trans ha

variable [Fintype D] [Costs]

theorem read_bounded (s : J) :
    ∃ M, ∀ L : ScaledModel v κ, (P.read L δ s).cost ≤ const L.U M := by
  obtain ⟨t, ht, hb, hw⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_list (A := A) v κ (P.tap s)).and
      (eventually_all.mpr fun i => eventually_all.mpr (P.eventually_slot v κ δ i)))).exists
  refine ⟨A.drift (up t), fun L => ?_⟩
  rw [← mk_const, ← Read.cost_tap_drift ht]
  apply Read.cost_mono
  refine sup_le (hb L) (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · exact hw i j L
  · exact bot_le

variable [Fintype J] {v κ}

theorem cost_eq (L : ScaledModel v κ) :
    const L.U (P.cost L δ) = ∑ s, (P.read L δ s).cost := by
  rw [cost, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨M, h⟩ := P.read_bounded v κ δ s
  exact const_st_of_nonneg (Read.cost_nonneg _) (h L)

theorem bounded : P.Bounded := by
  intro v κ δ
  choose M hM using P.read_bounded v κ δ
  refine ⟨∑ s, M s, fun L => (const_le (u := L.U)).mp ?_⟩
  rw [const_abs, cost_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Read.cost_nonneg _), map_sum]
  exact Finset.sum_le_sum fun s _ => hM s L

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end
end

/- OAI/NumberTheory/Beal/Sensor/FormulaLimit.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}

namespace Schedule

variable {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)

def path (i : D) (a : P.Piece i) : Trajectory N where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else N
  large := by split; exact (P.start_gt i).le; exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by simp

omit [NumberField K] in
theorem path_curve (T : ℝ) (g : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) :
    P.curve S.h T g i a = (S.path i a).curve g T := by
  unfold Mux.curve Trajectory.curve
  congr 1
  funext j
  dsimp only [level, path]
  split; rfl; rw [add_zero]

omit [NumberField K] in
theorem off_core (i : D) : (S.path i (P.core i)).off = P.start i := by
  simp [path, core]

theorem sent_core (T : ℝ) (lower : Bool) (i : D) (j : Fin N) :
    S.depth T lower i j =
      (S.path i (P.core i)).sent (S.γ i) (S.η i) lower j T := by
  rw [Trajectory.sent, off_core, depth, curve, path_curve]
  rfl

theorem target_core (i : D) (j : Fin N) :
    S.target i j =
      (S.path i (P.core i)).target (S.γ i) (S.η i) j := by
  have he : S.γ i j.castSucc - S.η i j = S.δ i + (P.win i).slope v κ := by
    unfold γ η
    ring
  rw [Trajectory.target, he, target]
  simp [path, band, core]

theorem eventually_ok [Finite D] : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin (N+1) → ℝ) :
      ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid := by
    simp_rw [S.path_curve]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => Trajectory.eventually_curve ..
  have hport : ∀ᶠ T in atTop, ∀ i, (S.port T i).Valid :=
    eventually_all.mpr fun i =>
      Trajectory.eventually_port _ (S.off_core i).le (S.η i)
  have hw : ∀ᶠ T in atTop, ∀ l i j, Window 0 (S.depth T l i j) := by
    simp_rw [sent_core]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
    have ho : (S.path i a).off < P.start i := by
      have hne : a.val ≠ (P.win i).cut.J := fun h => ha (Subtype.ext h)
      simpa [path, hne] using P.start_gt i
    simp_rw [curve, S.path_curve]
    exact Trajectory.eventually_exterior _ (S.γ i) (S.η i) j ho
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos S.δ S.β,
    hcurve S.γ, hcurve 0, hport, hw, he]
    with T ht hs hc hn hp hw he
  exact ⟨ht, hs, hc, hn, hp, hw, fun i j _ => he i j _⟩

theorem tends_slotErr (lower : Bool) (i : D) (j : Fin N) :
    Tendsto (fun T => S.slotErr T lower i j) atTop (𝓝 0) := by
  unfold slotErr
  simp_rw [sent_core, target_core]
  simpa only [mul_zero] using
    (Trajectory.tends_sent ..).const_mul (P.win i).cut.J.mass

private theorem tends_sum_zero {ι : Type} [Fintype ι] (f : ℝ → ι → ℝ)
    (h : ∀ j, Tendsto (fun T => f T j) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j, f T j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)

theorem tends_error [Fintype D] [Fintype J] (lower : Bool) :
    Tendsto (fun T => S.error T lower) atTop (𝓝 0) :=
  tends_sum_zero _ fun _ => tends_sum_zero _ fun _ => tends_sum_zero _ (S.tends_slotErr lower _)

variable [Fintype D]

def adjustment (T : ℝ) : ℝ :=
  ∑ i, ∑ a : P.Piece i, a.val.mass *
    ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar

theorem tends_adjustment :
    Tendsto S.adjustment atTop (𝓝 (P.correction v κ S.β)) := by
  unfold adjustment correction
  refine tendsto_finsetSum _ fun i _ => ?_
  have hg : (∑ j, prob (P.base i) j * S.β i j) + (P.win i).slope v κ =
      ∑ j, prob (P.base i) j * S.γ i j := by
    simp only [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
  have hm : (P.win i).cut.I.mass = ∑ a : P.Piece i, a.val.mass := by
    rw [(P.win i).cut.partition_parts.mass]
    exact (Finset.sum_attach _ _).symm
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, hm, hg, Finset.sum_mul]
  exact tendsto_finsetSum _ fun a _ =>
    ((S.path i a).tends_reduction (S.γ i)).const_mul a.val.mass

variable {S} [Bose] {T : ℝ} {L : ScaledModel v κ}

omit [Fintype D] in
theorem OK.zoom_reduction (ho : S.OK T) (L : ScaledModel v κ) (i : D) (a : P.Piece i) :
    Tendsto (fun k =>
      (∫ r, (P.curve S.h T 0 i a).resid r ∂((L.lab k).μ a.val (L.b k))) -
      (∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))))
      L.u (𝓝 (a.val.mass * ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar)) := by
  have hi : Integrable ((S.path i a).reduction (S.γ i) T) logHaar := by
    apply Trajectory.integrable_reduction
    · rw [← path_curve]
      exact ho.nominal i a
    · rw [← path_curve]
      exact ho.curve i a
  refine (Bose.tends_μ L.lab a.val L.tendsto_b hi).congr (fun k => ?_)
  rw [← integral_sub (integral_ready _ _ _ (ho.nominal i a).radial_resid)
    (integral_ready _ _ _ (ho.curve i a).radial_resid)]
  simp_rw [Schedule.curve, S.path_curve]
  rfl

variable [Fintype J]

theorem Run.adjustment_eq (R : S.Run T L) :
    P.baseline S.h T L R.b - R.backing = const L.u (S.adjustment T) := by
  unfold baseline backing baseCost
  rw [← mk_sub, mk_eq_const]
  simp only [raiseBy, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact tendsto_finsetSum _ (fun _ _ =>
    tendsto_finsetSum _ (fun _ _ => R.ok.zoom_reduction ..))

theorem Run.final_bound [Finite X] [Nonempty X]
    (R : S.Run T L) (h : R.Bracket) {ε : ℝ}
    (he : ∀ lower, S.error T lower ≤ ε / 2)
    (ha : |S.adjustment T - P.correction v κ S.β| ≤ ε / 2) :
    |R.raw - P.baseline S.h T L R.b - const L.u (R.protocol - P.correction v κ S.β)| ≤
      const L.u ε := by
  rw [sub_eq_iff_eq_add.mp R.adjustment_eq]
  calc
    _ = |(R.raw - R.backing - const L.u R.protocol) +
          -const L.u (S.adjustment T - P.correction v κ S.β)| := by
        simp only [map_sub]
        congr 1
        abel
    _ ≤ const L.u (ε / 2) + const L.u (ε / 2) := by
      apply (abs_add_le ..).trans
      apply add_le_add
      · exact abs_le.mpr
          ⟨(neg_le_neg (const_le.mpr (he _))).trans h.1, h.2.trans (const_le.mpr (he _))⟩
      · rwa [abs_neg, ← const_abs, const_le]
    _ = _ := by rw [← map_add, add_halves]

end Schedule

theorem formula_limit [Bose]
    [Fintype D] [Fintype J] [Finite X] [Nonempty X]
    (H : ∀ {v κ} {S : Schedule P v κ} {T L} (R : S.Run T L), R.Bracket) :
    P.Formula := by
  intro v κ h hh δ β ε hε
  let S : Schedule P v κ := ⟨h,hh,δ,β⟩
  have he : ∀ᶠ T in atTop, ∀ lower, S.error T lower ≤ ε / 2 :=
    eventually_all.mpr fun l => (S.tends_error l).eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [S.eventually_ok, he,
    Metric.tendsto_nhds.mp S.tends_adjustment _ (half_pos hε)]
    with T hok he ha live L b hb F _ _ _ e σ heσ z hz
  rw [Real.dist_eq] at ha
  let R : S.Run T L :=
    { ok := hok, live, b, scale := hb, F, e, σ, emb := heσ, z, av := hz }
  exact R.final_bound (H R) he ha.le

end OAI.NumberTheory.Beal.WindowPrice.Mux

end
end

/- OAI/NumberTheory/Beal/Sensor/Readings.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

abbrev Random (k : L.ι) := P.Noise → Seed (R.b k.1)

abbrev Data (k : L.ι) := (J → X) × R.Random k

abbrev onPage (_R : S.Run T L) (_ : L.ι) := A

abbrev atom (u : P.Noise) (k : L.ι) : Env (Seed (R.b k.1)) :=
  Env.atom u.2.2.val _

abbrev pageEnv [Fintype J] (k : L.ι) : Env (J → X) :=
  Env.pi fun _ => R.onPage k

abbrev seedEnv [Fintype D] (k : L.ι) : Env (R.Random k) :=
  Env.pi fun u => R.atom u k

abbrev env [Fintype D] [Fintype J] (k : L.ι) : Env (R.Data k) :=
  (R.pageEnv k).prod (R.seedEnv k)

abbrev focus (P : Mux K A J D N) (i : D) (a : P.Piece i) : Cut :=
  ⟨(P.win i).cut.I, a, (P.win i).cut.partition_parts.le a.property⟩

def gauge (_R : S.Run T L) (i : D) (k : L.I) : L.B :=
  (L.lab k).lab.scl (P.floorScore S.h T i / L.b k)

def phase (i : D) (t : P.Term i) (k : L.I) : L.B :=
  R.z k i t / R.gauge i k

def sigCoeff (i : D) (j : Fin N) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j.castSucc, none) k.1)

def sig (i : D) (k : L.ι) (x : X) : L.R k :=
  if R.live then L.glob k ((P.win i).x x) else 0

def noiseCoeff (i : D) (j : Fin (N+1)) (a : P.Piece i) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j, some a) k.1) * L.glob k (P.win i).d

def noise (k : L.ι) (x : Seed (R.b k.1)) : L.R k :=
  L.red k (R.σ (Seed.value R.F x))

def sigMix (i : D) (k : L.ι) (x : J → X) : L.R k :=
  ∑ j, R.sigCoeff i j k * R.sig i k (x (P.page i j))

def noiseMix (i : D) (a : P.Piece i) (k : L.ι) (x : R.Random k) : L.R k :=
  ∑ j, R.noiseCoeff i j a k * R.noise k (x ⟨i,j,a⟩)

def mix (i : D) (k : L.ι) (x : R.Data k) : L.R k :=
  R.sigMix i k x.1 + ∑ a, R.noiseMix i a k x.2

variable [Finite X] [Nonempty X] [Fintype D] [Fintype J]

def bare (s : J) : Read L.series R.onPage :=
  (if R.live then P.tap s else 0).read L.series A

def pageRead (f : D → Fin N → ℝ → ℝ) (s : J) : Read L.series R.onPage :=
  R.bare s ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then (L.view (P.win i).cut .id 0 (f i j)).read (R.sig i)
      else ⊥))

def pageBase : Read L.series R.pageEnv :=
  Read.pi fun s => (R.bare s).raise (S.raiseBy T s)

def pages (lower : Bool) : Read L.series R.pageEnv :=
  Read.pi fun s => (R.pageRead (S.depth T lower) s).raise (S.raiseBy T s)

def ear (_R : S.Run T L) (u : P.Noise) (f : ℝ → ℝ) :=
  listen (P.level S.h T u) ((S.curve T u.1 u.2.2).slope u.2.1) f

def noiseRead (u : P.Noise) (f : ℝ → ℝ) : Read L.series (R.atom u) :=
  (L.win u.2.2.val .id 0 (R.ear u f)).read R.noise

def noiseBase : Read L.series R.seedEnv :=
  Read.pi fun u => (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u))

def noises (f : P.Noise → ℝ → ℝ) : Read L.series R.seedEnv :=
  Read.pi fun u => (R.noiseRead u (f u)).raise (P.level S.h T u)

def extraMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).comp u.2.1

def winMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).full

def base : Read L.series R.env :=
  R.pageBase.prod R.noiseBase

def send (i : D) (f : P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  Finset.univ.sup (fun a => (L.view (focus P i a) .id 0 (f a)).read (R.mix i))

def transcript (f : ∀ i, P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  R.base ⊔ Finset.univ.sup fun i => R.send i (f i)

def full (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).full

def cap (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).cap

def padded : Read L.series R.env :=
  R.transcript R.full ⊔ (R.noises R.extraMode).right R.pageEnv

def side : Read L.series R.pageEnv :=
  Finset.univ.sup (fun i => Finset.univ.sup fun a =>
    (L.view (focus P i a) .id 0 (R.full i a)).read (R.sigMix i))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Phase.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable (i : D) (t : P.Term i) (k : L.I)

theorem gauge_ne : R.gauge i k ≠ 0 :=
  (L.lab k).lab.scl_ne_zero _

theorem av_gauge :
    (L.lab k).av (R.gauge i k) = Real.exp (-(P.floorScore S.h T i / L.b k)) :=
  (L.lab k).lab.av_scl _

def gap (_R : S.Run T L) (i : D) (t : P.Term i) :=
  P.score S.h T S.δ S.β i t - P.floorScore S.h T i

theorem gap_pos : 0 < R.gap i t := sub_pos.mpr (R.ok.score_gt _ _)

theorem av_phase :
    (L.lab k).av (R.phase i t k) = Real.exp (-(R.gap i t / L.b k)) := by
  rw [phase, map_div₀, R.av, R.av_gauge, ← Real.exp_sub, gap, sub_div, neg_sub']

theorem phase_O : R.phase i t k ∈ (L.lab k).O := by
  apply (L.lab k).mem_O_of_lt
  rw [av_phase, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos (R.gap_pos i t) (L.b_pos k)

theorem val_phase :
    L.Val (fun j => L.red j (R.phase i t j.1)) (R.gap i t) := by
  refine ⟨R.phase i t, .of_forall fun k => ⟨R.phase_O i t k, ?_⟩, .of_forall fun _ => rfl, ?_⟩
  · exact ne_zero_of_map ((R.av_phase i t k).trans_ne (Real.exp_pos _).ne')
  · refine tendsto_const_nhds.congr (fun k => ?_)
    rw [av_phase, Real.log_exp, neg_neg, mul_div_cancel₀ _ (L.b_pos k).ne']

theorem val_sigCoeff (j : Fin N) :
    L.Val (R.sigCoeff i j) ((S.port T i).slope j) := by
  have e : (S.port T i).slope j = R.gap i (j.castSucc, none) := by
    simp [port, η, gap, score, add_sub_assoc]
  rw [e]
  exact R.val_phase ..

theorem val_noiseCoeff (j : Fin (N+1)) (a : P.Piece i) :
    L.Val (R.noiseCoeff i j a) ((S.curve T i a).slope j) := by
  have e : (S.curve T i a).slope j =
      R.gap i (j, some a) + (P.win i).slope v κ := by
    simp [curve, Mux.curve, γ, gap, score, add_assoc]
  rw [e]
  exact (R.val_phase ..).mul (L.val_glob (P.win i).ne)

theorem sig_typed : ∀ᶠ j in L.U, A.Typed (P.win i).cut.I (R.sig i j) := by
  refine .of_forall fun j x y h => ?_
  rw [sig, sig, (P.win i).typed h]

theorem noise_typed (u : P.Noise) :
    ∀ᶠ j in L.U, (R.atom u j).Typed u.2.2.val (R.noise j) :=
  .of_forall fun _ => Env.typed_atom

theorem sigMix_typed [Fintype J] :
    ∀ᶠ j in L.U, (R.pageEnv j).Typed (P.win i).cut.I (R.sigMix i j) := by
  filter_upwards [R.sig_typed i] with j h
  intro x y e
  exact Finset.sum_congr rfl fun n _ => congrArg (_ * ·) (h (e _))

theorem mix_typed [Fintype J] [Fintype D] :
    ∀ᶠ j in L.U, (R.env j).Typed (P.win i).cut.I (R.mix i j) := by
  filter_upwards [R.sigMix_typed i] with j h
  intro x y e
  rw [mix, mix, h e.1]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold noiseMix
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [e.2 ⟨i,n,a⟩ (focus P i a).le]

include R

theorem raise_nonneg (s : J) : 0 ≤ S.raiseBy T s :=
  (mul_pos (P.off_pos _) (mul_pos S.pos R.ok.t_pos)).le

omit [NumberField K] R in
theorem at_slot (j : Fin N) :
    S.raiseBy T (P.page i j) = (S.port T i).level j := by
  rw [raiseBy, P.page_off]
  rfl

theorem level_nonneg (u : P.Noise) : 0 ≤ P.level S.h T u :=
  (R.ok.curve u.1 u.2.2).level u.2.1

theorem radial_full (a : P.Piece i) : Radial 0 (R.full i a) :=
  (R.ok.curve i a).radial_full

theorem radial_cap (a : P.Piece i) : Radial 0 (R.cap i a) :=
  (R.ok.curve i a).radial_cap

theorem radial_extra (u : P.Noise) : Radial 0 (R.extraMode u) :=
  (R.ok.curve u.1 u.2.2).radial_comp u.2.1

theorem radial_win (u : P.Noise) : Radial 0 (R.winMode u) :=
  R.radial_full u.1 u.2.2

theorem radial_ear (u : P.Noise) {f : ℝ → ℝ} (hf : Radial 0 f) :
    Radial 0 (R.ear u f) :=
  radial_listen (R.level_nonneg u) ((R.ok.curve u.1 u.2.2).slope _) hf

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/BaseReading.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open Cone ProbeCalculus

variable {X : Type} [Finite X] (M : PriceModel)

def body : TapList X →+ Body M X where
  toFun b := Body.view M b.view
  map_zero' := by simp
  map_add' _ _ := by rw [view_add, Body.view_sup]

theorem body_ask {Y : Type} (f : X → Y) (h : ℝ) :
    body M (ask f h) = Body.tap M (up h) f := by
  rw [body, AddMonoidHom.coe_mk, ZeroHom.coe_mk, view_ask]
  rfl

theorem body_pull {Y : Type} [Finite Y] (b : TapList X) (f : Y → X) :
    body M (b.pull f) = (body M b).comap f := by
  induction b using induct <;> simp_all [body_ask]

variable [Nonempty X] {ι : Type} {u : Ultrafilter ι} (L : Series u) (A : Env X)

theorem realizes (b : TapList X) :
    (b.read L A).Realizes (fun k => body (L.lab k) b) := by
  induction b using induct with
  | zero => simpa only [read_zero, map_zero] using Read.realizes_bot (L := L) (A := fun _ => A)
  | ask => simp only [read_ask, body_ask]; exact Read.realizes_tap ..
  | add _ _ ih kh => simp only [read_add, map_add]; exact ih.sup kh

theorem read_raise (b : TapList X) {t : ℝ} (ht : 0 ≤ t) :
    (b.raise t).read L A = (b.read L A).raise t := by
  rw [raise, read_add, read_ask, ← Read.raise_bot ht]
  induction b using induct with
  | zero => simp
  | ask => rw [shift_ask, read_ask, read_ask, Read.raise_tap _ _ ht, up_add]
  | add _ _ ih kh =>
    rw [map_add, read_add, read_add, Read.raise_sup _ _ ht, ← ih, ← kh, sup_sup_sup_comm,
      sup_idem]

end OAI.NumberTheory.Beal.WindowPrice.TapList

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

section Realize

variable {ι : Type} {u : Ultrafilter ι} {C : Series u}

private theorem realize_pi {α : Type} [Fintype α] {X : α → ι → Type}
    [∀ j k, Finite (X j k)] [∀ j k, Nonempty (X j k)]
    {A : ∀ j k, Env (X j k)}
    {p : ∀ j, Read C (A j)}
    {b : ∀ j k, Body (C.lab k) (X j k)}
    (h : ∀ j, (p j).Realizes (b j)) :
    (Read.pi p).Realizes (fun k => ∑ j, (b j k).comap (fun x => x j)) := by
  exact Read.realizes_finset_sup (A := fun k => Env.pi (fun j => A j k))
    (R := fun j => (p j).comap (fun _ x => x j))
    (b := fun j k => (b j k).comap (fun x => x j))
    (fun j _ => (h j).comap (.of_forall fun _ _ _ _ hr => hr j))

private theorem realize_prod {X Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A : ∀ k, Env (X k)} {B : ∀ k, Env (Y k)}
    {p : Read C A} {q : Read C B}
    {b : ∀ k, Body (C.lab k) (X k)}
    {d : ∀ k, Body (C.lab k) (Y k)}
    (hp : p.Realizes b) (hq : q.Realizes d) :
    (p.prod q).Realizes (fun k => (b k).comap Prod.fst + (d k).comap Prod.snd) :=
  (hp.comap (.of_forall fun _ => Env.local_fst)).sup
    (hq.comap (.of_forall fun _ => Env.local_snd))

end Realize

variable [Fintype J] [Fintype D]

abbrev hardware (k : L.I) := P.rig R.e S.h T R.live (R.b k)

variable [Finite X] [Nonempty X]

theorem realizes_base :
    R.base.Realizes (fun k => Body.view (L.series.lab k) (R.hardware k.1).tap) := by
  have hp s :
      ((R.bare s).raise (S.raiseBy T s)).Realizes
        (fun k => TapList.body (L.series.lab k)
          ((if R.live then P.tap s else 0).raise (S.raiseBy T s))) := by
    rw [bare, ← TapList.read_raise _ _ _ (R.raise_nonneg s)]
    exact TapList.realizes ..
  have hn u :
      (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u)).Realizes
        (fun k => Body.tap (L.series.lab k) (up (P.level S.h T u)) id) := by
    rw [Read.raise_bot (R.level_nonneg u)]
    exact Read.realizes_tap ..
  refine ((realize_prod (realize_pi hp) (realize_pi hn)).add_tap_zero (fun _ => id)).congr ?_
  apply Eventually.of_forall
  intro k
  change _ = TapList.body _ (P.rigTap S.h T R.live (R.b k.1))
  simp only [rigTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
    Body.comap_sum, Body.comap_comap, Body.comap_tap]
  rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/NoiseCost.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype D]

def space (f : P.Noise → ℝ → ℝ) :=
  ∑ u : P.Noise, toll L u.2.2.val (R.ear u (f u))

def excess (_R : S.Run T L) :=
  ∑ i, ∑ a : P.Piece i, toll L a.val (S.curve T i a).resid

theorem space_sub [Bose] : R.space R.winMode - R.space R.extraMode = R.excess := by
  rw [space, space, ← Finset.sum_sub_distrib]
  unfold Noise
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    toll_savings (c := S.curve T i a) L a.val (R.ok.curve i a)

variable [Profiles]

theorem noises_ub {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    (R.noises f).UB R.noiseBase (R.space f) := by
  refine Read.ub_finset_sup fun u _ => ?_
  refine Read.UB.comap (.of_forall fun _ _ _ _ h => h u) ?_
  let p : Probe L.series u.2.2.val L.R := .tap 0
  have h := Probe.ub_raise_read (L.win u.2.2.val .id 0 (R.ear u (f u))) p
    (R.noise_typed u) (R.level_nonneg u)
  have hr := R.radial_ear u (hf u)
  unfold p at h
  rw [Probe.read_tap (R.noise_typed u), Read.tap_zero,
    Probe.defect_tap_right (L.tap_le_win_zero hr), Probe.cap_zero, len_win _ _ hr] at h
  exact h

variable [Bose]

omit [Fintype D] in
private theorem fill (u : P.Noise) :
    toll L u.2.2.val (R.ear u (R.winMode u)) ≤
      (R.noiseRead u (R.winMode u)).cost := by
  have hr := R.radial_ear u (R.radial_win u)
  rw [← len_win _ _ hr, noiseRead]
  rcases u with ⟨i,j,a⟩
  let c := S.curve T i a
  have hc : c.Valid := R.ok.curve i a
  have hpos := add_pos_of_pos_of_nonneg hc.Q (hc.slope j)
  rw [L.win_congr hr (Radial.hinge 0 (c.H - c.level j) hpos) (fun _ h => hc.listen_full h j)]
  exact L.win_seed R.scale _ R.σ _ hpos

theorem noise_full :
    (R.noises R.winMode).cost = R.noiseBase.cost + R.space R.winMode := by
  refine le_antisymm (R.noises_ub R.radial_win).cost ?_
  rw [noises, noiseBase, Read.pi_cost, Read.pi_cost, space, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Read.cost_raise _ (R.level_nonneg u), Read.cost_bot, zero_add,
    Read.cost_raise _ (R.level_nonneg u), add_comm]
  exact add_le_add (R.fill u) le_rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/PageCost.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open MeasureTheory

variable [Finite X] [Nonempty X] [Fintype D]

private theorem at_target (s : J) :
    R.pageRead S.target s = if R.live then P.read L S.δ s else ⊥ := by
  by_cases h : R.live
  · unfold pageRead bare sig
    simp only [h, ite_true]
    rfl
  rw [ite_eq_right h, pageRead, bare, ite_eq_right h, TapList.read_zero, bot_sup_eq]
  refine le_bot_iff.mp (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · refine Read.le_iff.mpr fun W x hx => (World.sees_read (R.sig_typed i)).mpr ⟨hx.assigns, ?_⟩
    simp only [sig, ite_eq_right h]
    exact W.has_const _ _
  · exact le_rfl

variable [Fintype J]

private theorem sum_price_le (lower : Bool) {f g : D → Fin N → ℝ → ℝ}
    (h : ∀ i j,
      (L.view (P.win i).cut .id 0 (f i j)).defect (L.view (P.win i).cut .id 0 (g i j)) ≤
        const L.U (S.slotErr T lower i j)) :
    ∑ s, (R.pageRead f s).cost ≤ ∑ s, (R.pageRead g s).cost + const L.U (S.error T lower) := by
  rw [error, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => Read.UB.cost ?_
  rw [pageRead, pageRead, map_sum]
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => ?_) _
  rw [map_sum]
  refine Read.ub_finset_sup fun j _ => ?_
  split
  · exact (Probe.read_ub (R.sig_typed i) _ _).weaken (h i j)
  · exact (Read.ub_refl _).weaken ((Probe.defect_nonneg _ _).trans (h i j))

def pageBill (_R : S.Run T L) :=
  ∑ s, const L.U (A.drift (up (S.raiseBy T s)))

variable [Costs] [Profiles]

private theorem sum_target :
    ∑ s, (R.pageRead S.target s).cost = const L.U R.protocol := by
  simp only [R.at_target, protocol]
  split
  · rw [P.cost_eq]
  · simp

theorem pages_cost (lower : Bool) :
    |(R.pages lower).cost - R.pageBill - const L.U R.protocol| ≤
      const L.U (S.error T lower) := by
  rw [pages, Read.pi_cost]
  simp only [Read.cost_raise _ (R.raise_nonneg _),
    Read.cost_tap_drift (R.raise_nonneg _), onPage, mk_const]
  rw [Finset.sum_add_distrib, pageBill, add_sub_cancel_right, ← R.sum_target,
    abs_sub_le_iff]
  have ht i j : Window 0 (S.target i j) := (P.band i j).window_lid ..
  constructor
  · exact sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j =>
      slot_defect L _ (R.ok.window lower i j) (ht i j))
  · refine sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j => ?_)
    rw [slotErr]
    simpa only [abs_sub_comm (S.target i j _)] using
      slot_defect L (P.win i).cut (ht i j) (R.ok.window lower i j)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Signals.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

section

variable {W : World L.series} {I : Sector} {p : Probe L.series I L.R}
    {x y : W.Val L.R}

theorem has_add_left (hx : W.Has p x) :
    W.Has p (x+y) ↔ W.Has p y :=
  ⟨fun h => by simpa using h.sub hx, hx.add⟩

theorem has_add_right (hy : W.Has p y) :
    W.Has p (x+y) ↔ W.Has p x := by
  rw [add_comm, has_add_left hy]

theorem has_of_sum {ι : Type} [Fintype ι] (j : ι) {f : ι → W.Val L.R}
    (hs : W.Has p (∑ i, f i))
    (hf : ∀ i ≠ j, W.Has p (f i)) :
    W.Has p (f j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  exact (has_add_right (has_sum fun i hi => hf i (Finset.mem_erase.mp hi).1)).mp hs

end

section

variable (W : World L.series)

def sIn (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sig i k (x k w (P.page i j))

def sOut (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sigCoeff i j k * R.sIn W x i j k w

def sMix (x : W.Val (fun _ => J → X)) (i : D) : W.Val L.R :=
  fun k w => R.sigMix i k (x k w)

variable {W} {x : W.Val (fun _ => J → X)}

theorem sMix_eq (i : D) :
    R.sMix W x i = ∑ j, R.sOut W x i j := by
  funext k w
  simp [sMix, sOut, sIn, sigMix]

variable [Finite X] [Nonempty X] [Fintype J]

theorem sees_pageBase :
    W.Sees R.pageBase x ↔
      ∀ s, (W.shift (-up (S.raiseBy T s))).Sees (R.bare s) (fun k w => x k w s) := by
  rw [pageBase, sees_pi]
  exact forall_congr' fun _ => sees_raise (R.raise_nonneg _)

theorem typed_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.Typed (P.win i).cut.I (R.sIn W x i j) :=
  (assigns_pi.mp hx.assigns (P.page i j)).typed (R.sig_typed i)

theorem at_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.At (up ((S.port T i).level j)) (R.sIn W x i j) := by
  have h := ((R.sees_pageBase.mp hx (P.page i j)).assigns.zero.map (R.sig i))
  rw [shift_at, sub_neg_eq_add, zero_add, at_slot] at h
  exact h

variable [Profiles]

def channel (_R : S.Run T L) (lower : Bool) (i : D) (j : Fin N) : ℝ → ℝ :=
  (S.port T i).channel (S.curve T i (P.core i)) lower j

theorem channel_iff (hx : W.Sees R.pageBase x) (lower : Bool) (i : D) (j : Fin N) :
    W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) ↔
      (W.shift (-up (S.raiseBy T (P.page i j)))).Has
        (L.view (P.win i).cut .id 0 (S.depth T lower i j)) (R.sIn W x i j) := by
  rw [at_slot]
  exact has_mul_iff ((S.port T i).radial_channel _ _ (R.ok.curve _ _))
    ((R.ok.port i).level j) (R.val_sigCoeff i j) (R.typed_sIn hx i j) (R.at_sIn hx i j)

variable [Fintype D]

theorem sees_pages (lower : Bool) :
    W.Sees (R.pages lower) x ↔ W.Sees R.pageBase x ∧
      ∀ i j, W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) := by
  rw [pages, sees_pi]
  simp only [sees_raise (R.raise_nonneg _), pageRead, sees_sup,
    sees_finset_sup, Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    have hb := R.sees_pageBase.mpr fun s => (h s).1
    refine ⟨hb, fun i j => (R.channel_iff hb _ _ _).mpr ?_⟩
    have hh := ((h (P.page i j)).2.2 i).2 j
    rw [ite_eq_left rfl, sees_read (R.sig_typed i)] at hh
    exact hh.2
  · rintro ⟨hb, hh⟩ s
    have h := R.sees_pageBase.mp hb s
    refine ⟨h, h.assigns, fun i => ⟨h.assigns, fun j => ?_⟩⟩
    split
    · subst s
      exact (sees_read (R.sig_typed i)).mpr ⟨h.assigns, (R.channel_iff hb lower i j).mp (hh i j)⟩
    · exact sees_bot.mpr h.assigns

theorem signal_upper (hx : W.Sees (R.pages false) x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i) := by
  obtain ⟨hb, hs⟩ := (R.sees_pages false).mp hx
  rw [sMix_eq]
  refine has_sum fun j _ => ?_
  by_cases ha : a = P.core i
  · subst a
    specialize hs i j
    rw [channel, Port.channel_upper] at hs
    exact hs
  · exact has_mul_auto (R.radial_cap _ _) ((R.ok.port i).level j)
      (R.val_sigCoeff i j) (R.typed_sIn hb i j) (R.at_sIn hb i j)
      (fun r hr => listen_eq_zero.mpr (R.ok.exterior i j ha r hr))

theorem signal_lower (hb : W.Sees R.pageBase x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i)) :
    W.Sees (R.pages true) x := by
  refine (R.sees_pages true).mpr ⟨hb, fun i j => ?_⟩
  specialize hs i (P.core i)
  rw [sMix_eq] at hs
  have hc := R.ok.curve i (P.core i)
  have hrad := (S.port T i).radial_channel true j hc

  refine has_of_sum j (hs.mono ?_) ?_
  · exact L.view_mono hrad hc.radial_cap (fun _ => (S.port T i).channel_le true j hc)
  · exact fun k hne => has_mul_auto hrad ((R.ok.port i).level k)
      (R.val_sigCoeff i k) (R.typed_sIn hb i k) (R.at_sIn hb i k)
      (fun _ => (R.ok.port i).listen_other j hne)

end

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Lift.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open NumberField

private def Codes (L : ScaledModel v κ) (k : L.ι) (x : L.B) (y : L.R k) : Prop :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y

private theorem Codes.add {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x + x') (y + y') :=
  ⟨add_mem h.1 h'.1, ((L.lab k.1).red_add h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩

private theorem Codes.mul {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x * x') (y * y') :=
  ⟨mul_mem h.1 h'.1, ((L.lab k.1).red_mul h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩

private theorem codes_zero {k : L.ι} : Codes L k 0 0 :=
  ⟨zero_mem _, (L.lab k.1).red_zero _⟩

private theorem codes_sum {k : L.ι} {ι : Type} {x : ι → L.B} {y : ι → L.R k}
    {s : Finset ι} (h : ∀ j, Codes L k (x j) (y j)) :
    Codes L k (∑ j ∈ s, x j) (∑ j ∈ s, y j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (codes_zero (k := k))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih

private theorem codes_glob (k : L.ι) (x : 𝓞 K) :
    Codes L k (R.σ (R.e x)) (L.glob k x) := by
  rw [← RingHom.comp_apply, R.emb]
  exact ⟨L.emb_mem x _ _, L.red_emb ..⟩

private theorem eventually_seed :
    ∀ᶠ k in L.U, ∀ x : Seed (R.b k.1),
      Codes L k (R.σ (Seed.value R.F x)) (R.noise k x) := by
  rw [L.eventually_iff]
  apply Eventually.of_forall
  intro m
  dsimp only
  refine eventually_all.mpr fun x => ?_
  have h := (L.lab m).mem_O_of_isIntegral ((Seed.value_integral R.F x).map R.σ.toIntAlgHom)
  exact ((L.lab m).eventually_mem_S h).mono fun _ hk => ⟨hk, rfl⟩

private theorem eventually_phase (i : D) :
    ∀ᶠ k in L.U, ∀ t, Codes L k (R.phase i t k.1) (L.red k (R.phase i t k.1)) := by
  rw [L.eventually_iff]
  exact .of_forall fun m => eventually_all.mpr fun t =>
    ((L.lab m).eventually_mem_S (R.phase_O i t m)).mono fun _ hk => ⟨hk, rfl⟩

variable [Fintype J] [Fintype D]

def sensed (i : D) (m : L.I) : P.Assign (R.b m) → L.B :=
  (R.hardware m).signal R.σ (R.z m) i

def lifted (i : D) (k : L.ι) : R.Data k → L.B :=
  (R.hardware k.1).signal R.σ (fun j t => R.phase j t k.1) i

theorem sensed_integral (i : D) (m : L.I) (x : P.Assign (R.b m)) :
    (L.lab m).av (R.sensed i m x) ≤ 1 := by
  refine ((R.hardware m).av_signal_lt (L.lab m).toPriceAt R.σ (R.z m) i zero_lt_one
    (fun t => ?_) x).le
  rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos ((P.floorScore_pos S.pos R.ok.t_pos i).trans (R.ok.score_gt i t)) (L.b_pos m)

theorem scaled (i : D) (k : L.ι) (x : R.Data k) :
    R.gauge i k.1 * R.lifted i k x = R.sensed i k.1 x := by
  rw [lifted, PowerPrice.Rig.signal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, phase, mul_div_cancel₀ _ (R.gauge_ne i k.1)]

theorem typed_lifted (i : D) (k : L.ι) :
    (R.env k).Typed (P.win i).cut.I (R.lifted i k) :=
  (R.hardware k.1).signal_typed (P.rig_typed _ _ _ _ _) _ _ _

theorem lift (i : D) :
    ∀ᶠ k in L.U, ∀ x,
      R.lifted i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (R.lifted i k x) = R.mix i k x := by
  filter_upwards [R.eventually_seed, R.eventually_phase i] with k hs hp x
  change Codes L k _ _
  rw [lifted, PowerPrice.Rig.signal]
  unfold Term
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rw [Finset.sum_add_distrib, mix]
  refine Codes.add ?_ ?_
  · rw [Fin.sum_univ_castSucc]
    have hz : (R.hardware k.1).coeff i (Fin.last _, none) x = 0 := by
      simp [hardware, rig, coefficient, carrier]
    rw [hz, map_zero, mul_zero, add_zero]
    refine codes_sum fun j => Codes.mul (hp _) ?_
    change Codes L k (R.σ (R.e (P.carrier _ _ _ _))) _
    rw [carrier, sig]
    split
    · rw [Fin.lastCases_castSucc]
      exact R.codes_glob ..
    · change Codes L k (R.σ (R.e 0)) _
      rw [map_zero, map_zero]
      exact codes_zero
  · rw [Finset.sum_comm]
    refine codes_sum fun a => codes_sum fun j => ?_
    change Codes L k (_ * R.σ (R.e (P.win i).d * _)) _
    rw [map_mul, ← mul_assoc]
    exact ((hp _).mul (R.codes_glob ..)).mul (hs _)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Noises.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

variable (W : World L.series)

def nIn (x : W.Val R.Random) (u : P.Noise) : W.Val L.R :=
  fun k w => R.noise k (x k w u)

def nOut (x : W.Val R.Random) (i : D) (a : P.Piece i) (j : Fin (N+1)) : W.Val L.R :=
  fun k w => R.noiseCoeff i j a k * R.nIn W x ⟨i,j,a⟩ k w

def nBlock (x : W.Val R.Random) (i : D) (a : P.Piece i) : W.Val L.R :=
  fun k w => R.noiseMix i a k (x k w)

def nMix (x : W.Val R.Random) (i : D) : W.Val L.R :=
  ∑ a, R.nBlock W x i a

variable {W} {x : W.Val R.Random}

theorem nBlock_eq (i : D) (a : P.Piece i) :
    R.nBlock W x i a = ∑ j, R.nOut W x i a j := by
  funext k w
  simp [nBlock, noiseMix, nOut, nIn]

variable [Fintype D]

theorem sees_noiseBase :
    W.Sees R.noiseBase x ↔
      ∀ u, (W.shift (-up (P.level S.h T u))).Assigns (R.atom u) (fun k w => x k w u) := by
  rw [noiseBase, sees_pi]
  exact forall_congr' fun _ => (sees_raise (R.level_nonneg _)).trans sees_bot

theorem typed_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.Typed u.2.2.val (R.nIn W x u) :=
  (assigns_pi.mp hx.assigns u).typed (R.noise_typed u)

theorem at_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.At (up (P.level S.h T u)) (R.nIn W x u) := by
  have h := ((R.sees_noiseBase.mp hx u).zero.map R.noise)
  rw [shift_at, sub_neg_eq_add, zero_add] at h
  exact h

theorem apart_block (hx : W.Sees R.noiseBase x) (i : D)
    (a b : P.Piece i) (hne : b ≠ a) (f : ℝ → ℝ) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nBlock W x i b) := by
  have ha : a.val.Apart b.val :=
    (P.win i).cut.partition_parts.apart a.property b.property
      (fun h => hne (Subtype.ext h.symm))
  rw [nBlock_eq]
  refine has_sum fun j _ => has_auto_apart ?_ ?_ (focus P i b).le ha
  · exact (R.typed_nIn hx ⟨i,j,b⟩).map (fun k z => R.noiseCoeff i j b k * z)
  · rw [up_zero]
    exact hx.assigns.zero.map (fun k y => R.noiseCoeff i j b k * R.noise k (y ⟨i,j,b⟩))

variable [Profiles]

theorem auto_cap (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.nMix W x i) := by
  refine has_sum fun b _ => ?_
  by_cases h : b = a
  · subst b
    rw [nBlock_eq]
    exact has_sum fun j _ =>
      has_mul_auto (R.radial_cap _ _) (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
        ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le)
        (R.at_nIn hx ⟨i,j,a⟩) (fun r _ => (S.curve T i a).listen_cap r j)
  · exact R.apart_block hx _ _ _ h _

theorem ear_iff (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) (j : Fin (N+1))
    {f : ℝ → ℝ} (hf : Radial 0 f) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nOut W x i a j) ↔
      (W.shift (-up (P.level S.h T ⟨i,j,a⟩))).Has
        (L.win a.val .id 0 (R.ear ⟨i,j,a⟩ f)) (R.nIn W x ⟨i,j,a⟩) :=
  (has_mul_iff (c := focus P i a) hf (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
    ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le) (R.at_nIn hx ⟨i,j,a⟩)).trans
      (has_piece_iff (shift_typed.mpr (R.typed_nIn hx ⟨i,j,a⟩)))

theorem sees_noises {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    W.Sees (R.noises f) x ↔ W.Sees R.noiseBase x ∧
      ∀ i a j, W.Has (L.view (focus P i a) .id 0 (f ⟨i,j,a⟩)) (R.nOut W x i a j) := by
  rw [noises, sees_pi]
  simp only [sees_raise (R.level_nonneg _), noiseRead, sees_read (R.noise_typed _)]
  constructor
  · intro h
    have hb := R.sees_noiseBase.mpr fun u => (h u).1
    exact ⟨hb, fun i a j => (R.ear_iff hb _ _ _ (hf _)).mpr (h ⟨i,j,a⟩).2⟩
  · rintro ⟨hb, h⟩ ⟨i,j,a⟩
    exact ⟨R.sees_noiseBase.mp hb _, (R.ear_iff hb i a j (hf _)).mp (h i a j)⟩

theorem noise_recover (hx : W.Sees (R.noises R.extraMode) x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.full i a)) (R.nMix W x i)) :
    W.Sees (R.noises R.winMode) x := by
  obtain ⟨hb, h⟩ := (R.sees_noises R.radial_extra).mp hx
  refine (R.sees_noises R.radial_win).mpr ⟨hb, fun i a j => ?_⟩
  have hc := R.ok.curve i a
  have hBlock := has_of_sum a (hs i a) (fun _ hne => R.apart_block hb _ _ _ hne _)
  let c := S.curve T i a

  have e : R.winMode ⟨i,j,a⟩ = fun r => max (c.pay j r) (c.comp j r) :=
    funext fun _ => (c.max_pay_comp ..).symm
  rw [e, ← L.view_sup (hc.radial_pay j) (hc.radial_comp j), has_sup]
  refine ⟨?_, h i a j⟩

  rw [nBlock_eq] at hBlock
  refine has_of_sum j (hBlock.mono (L.view_mono (hc.radial_pay j) hc.radial_full
    (fun r _ => c.pay_le_full j r))) ?_
  exact fun k hne => (h i a k).mono
    (L.view_mono (hc.radial_pay j) (hc.radial_comp k) (fun r _ => c.pay_le_comp hne.symm r))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Send.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable [Profiles]

theorem send_full (i : D) :
    R.send i (R.full i) =
      (L.win (P.win i).cut.I .id 0 (R.full i (P.core i))).read (R.mix i) := by
  refine Read.ext fun W x hx => ?_
  simp only [send, World.sees_finset_sup, World.sees_read (R.mix_typed i), hx,
    Finset.mem_univ, true_and, forall_true_left]
  exact (has_full_iff (P.win i).cut.partition_parts ⟨P.core i⟩ (R.radial_full i (P.core i))).symm

def signalBody (i : D) (k : L.ι) : Body (L.series.lab k) (R.Data k) :=
  (Leg.power (L.series.lab k) (R.sensed i k.1)).atSite (up (height S.h T))

variable [Bose]

theorem realizes_send (i : D) :
    (R.send i (R.full i)).Realizes (R.signalBody i) := by
  have hl : ∀ᶠ k in L.U, R.mix i k = fun x => L.red k (R.lifted i k x) :=
    (R.lift i).mono fun _ hk => funext fun x => (hk x).2.symm
  rw [send_full, Probe.read_congr (R.mix_typed i) hl]
  have hu := Eventually.of_forall (f := L.u.toFilter) (R.av_gauge i)
  have hx := (R.lift i).mono fun k hk => And.intro (R.typed_lifted i k) (fun x => (hk x).1)
  refine (L.realizes_hinge (t := height S.h T)
    (P.floorScore_pos S.pos R.ok.t_pos i) hu hx).congr ?_
  exact .of_forall fun k => by simp only [R.scaled i k, signalBody]

theorem cost_full :
    (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw := by
  have h := R.realizes_base.sup (Read.realizes_finset_sup
    (d := Finset.univ) (fun i _ => R.realizes_send i))
  rw [transcript, h.cost, raw, Mux.raw, outer_mk]
  congr 1
  funext k
  rw [← add_assoc, add_comm (Body.tap ..), PowerPrice.Rig.absorb_tap]
  exact ((R.hardware k.1).cost_eq_power _ _ _ (fun i => R.sensed_integral i k.1)).symm

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Combine.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]

variable {W : World L.series} {z : W.Val R.Data}

theorem sees_transcript (f : ∀ i, P.Piece i → ℝ → ℝ) :
    W.Sees (R.transcript f) z ↔
      W.Sees R.pageBase (fun k w => (z k w).1) ∧
      W.Sees R.noiseBase (fun k w => (z k w).2) ∧
      ∀ i a, W.Has (L.view (focus P i a) .id 0 (f i a))
        (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
  have he i :
      (fun k w => R.mix i k (z k w)) =
      (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
    funext k w
    simp [mix, nMix, nBlock, sMix]
  rw [transcript, sees_sup, ← and_assoc, ← sees_prod]
  refine and_congr_right (a := W.Sees R.base z) fun h => ?_
  simp only [send, sees_finset_sup, sees_read (R.mix_typed _), he, h.assigns,
    Finset.mem_univ, forall_true_left, true_and]

variable [Profiles]

theorem cap_upper :
    R.transcript R.cap ≤ (R.pages false).prod R.noiseBase := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hx, hy⟩ := sees_prod.mp hz
  exact (R.sees_transcript _).mpr ⟨((R.sees_pages _).mp hx).1, hy,
    fun i a => (R.signal_upper hx i a).add (R.auto_cap hy i a)⟩

theorem pages_lower :
    (R.pages true).left R.seedEnv ≤ R.transcript R.full := by
  refine Read.le_iff.mpr fun W z hz => sees_left.mpr ⟨hz.assigns, ?_⟩
  obtain ⟨hb, hy, h⟩ := (R.sees_transcript _).mp hz
  refine R.signal_lower hb fun i a => ?_
  exact (has_add_right (R.auto_cap hy i a)).mp
    ((h i a).mono (L.view_mono (R.radial_cap i a) (R.radial_full i a)
      (fun r _ => (S.curve T i a).cap_le_full r)))

theorem recover :
    (R.noises R.winMode).right R.pageEnv ≤ R.padded ⊔ R.side.left R.seedEnv := by
  refine Read.le_iff.mpr fun W z hz => sees_right.mpr ⟨hz.assigns, ?_⟩
  rw [padded, sees_sup, sees_sup, R.sees_transcript, sees_right, sees_left] at hz
  have hs := hz.2.2
  have ha := hs.assigns
  simp only [side, sees_finset_sup, sees_read (R.sigMix_typed _), ha, true_and,
    Finset.mem_univ, forall_true_left] at hs
  exact R.noise_recover hz.1.2.2 (fun i a => (has_add_left (hs i a)).mp (hz.1.1.2.2 i a))

theorem padded_lower :
    (R.pages true).cost + (R.noises R.winMode).cost ≤ R.padded.cost :=
  Read.cost_decouple' (R.pages_lower.trans le_sup_left) R.side R.recover

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Account.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]

omit [Finite X] [Nonempty X] in
theorem outer_backing [Costs] :
    outer L.u (LocalModel.U L.B) R.backing = R.pageBill + R.noiseBase.cost + R.excess := by
  rw [backing, outer_mk, mk_add, mk_add,
    pageBill, noiseBase, Read.pi_cost, excess]
  rw [mk_const, map_sum, mk_sum, mk_sum]
  simp only [Read.raise_bot (R.level_nonneg _),
    Read.cost_tap_drift (R.level_nonneg _), mk_sum]
  rfl

variable [Profiles]

theorem padding :
    R.padded.cost ≤ (R.transcript R.full).cost + R.space R.extraMode := by
  have hb : R.noiseBase.right R.pageEnv ≤ R.transcript R.full :=
    (le_trans (b := R.base) le_sup_right le_sup_left)
  exact ((((R.noises_ub R.radial_extra).comap (.of_forall fun _ => Env.local_snd)).sup_left
    (R.transcript R.full)).mono le_rfl (sup_le le_rfl hb)).cost

variable [Bose]

theorem residual_ub :
    (R.transcript R.full).UB (R.transcript R.cap) R.excess := by
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ => ?_) _
  exact (Probe.read_ub (R.mix_typed i) _ _).weaken
    (toll_resid L (focus P i a) (R.ok.curve i a)).le

theorem cost_upper :
    (R.transcript R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  rw [← Read.prod_cost]
  exact R.residual_ub.cost.trans (add_le_add (Read.cost_mono R.cap_upper) le_rfl)

theorem cost_lower :
    (R.pages true).cost + R.noiseBase.cost + R.excess ≤ (R.transcript R.full).cost := by
  have h := R.padded_lower.trans R.padding
  rw [noise_full, ← add_assoc] at h
  rw [← space_sub, ← add_sub_assoc, sub_le_iff_le_add]
  exact h

omit [Profiles] [Bose] in
private theorem subBacking {G : Type} [AddCommGroup G] (p b e a z : G) :
    p + b + e - (a + b + e) - z = p - a - z := by abel

theorem bracket_of_cost [Costs]
    (h : (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw) : R.Bracket := by
  constructor
  · rw [← outer_le (v := LocalModel.U L.B), map_neg, map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans ?_ (sub_le_sub (sub_le_sub R.cost_lower le_rfl) le_rfl)
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost true)).1
  · rw [← outer_le (v := LocalModel.U L.B), map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans (sub_le_sub (sub_le_sub R.cost_upper le_rfl) le_rfl) ?_
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost false)).2

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Main.lean -/
section
namespace OAI.NumberTheory.Beal.WindowPrice

theorem sensorFormula [Cone.Costs] [Bose] [Profiles] : SensorFormula := by
  intro K _ _ X _ _ A J D _ _ N P
  refine ⟨Mux.formula_limit ?_, P.bounded⟩
  exact fun R => R.bracket_of_cost R.cost_full

end OAI.NumberTheory.Beal.WindowPrice

end

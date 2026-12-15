import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Rate
-- Copyright (c) 2018 Chris Hughes. All rights reserved.
-- Authors: Chris Hughes, Abhimanyu Pallavi Sudhir
-- Copyright (c) 2022 Mario Carneiro, Heather Macbeth. All rights reserved.
-- Authors: Mario Carneiro, Heather Macbeth, Yaël Dillies
section
section
namespace OAI.NumberTheory.Beal
open Filter
open scoped Topology
noncomputable section
structure Rate where
  base : ℕ
  one_lt_base : 1 < base
  log_big : 10^30 ≤ Real.log base
  r : ℤ → ℝ
  r_eq (k) : r k = (base : ℝ) ^ k
  n : ℕ → ℕ
  n_eq (k) : n k = base ^ k
namespace Rate
variable (s : Rate)
theorem base_pos : 0 < s.base := lt_trans Nat.zero_lt_one s.one_lt_base
theorem one_lt_cast_base : (1 : ℝ) < s.base := by exact_mod_cast s.one_lt_base
theorem cast_base_pos : (0 : ℝ) < s.base := Nat.cast_pos.2 s.base_pos
theorem r_pos (k) : 0 < s.r k := by rw [r_eq]; exact zpow_pos s.cast_base_pos k
theorem r_pos' (k) : s.r k ≠ 0 := (s.r_pos k).ne'
instance (k) : NeZero (s.r k) := ⟨s.r_pos' k⟩
theorem r_strictMono : StrictMono s.r := by
  intro i j h
  rw [r_eq, r_eq]
  exact zpow_right_strictMono₀ s.one_lt_cast_base h
@[simp] theorem r_zero : s.r 0 = 1 := by rw [r_eq, zpow_zero]
theorem r_one : s.r 1 = s.base := by rw [r_eq, zpow_one]
theorem r_add (i j) : s.r (i+j) = s.r i * s.r j := by
  simp only [r_eq, zpow_add₀ s.cast_base_pos.ne']
theorem r_neg (i) : s.r (-i) = (s.r i)⁻¹ := by simp only [r_eq, zpow_neg]
theorem r_sub (i j) : s.r (i-j) = s.r i / s.r j := by
  rw [sub_eq_add_neg, r_add, r_neg, div_eq_mul_inv]
theorem r_mul (i j) : s.r (i*j) = s.r i ^ j := by simp only [r_eq, zpow_mul]
theorem r_pow (i) (k : ℕ) : (s.r i) ^ k = s.r (i*k) := by rw [r_mul, zpow_natCast]
theorem log_r (k) : Real.log (s.r k) = k * Real.log (s.r 1) := by
  rw [r_one, r_eq, Real.log_zpow]
theorem log_big' : 10^30 ≤ Real.log (s.r 1) := s.r_one ▸ s.log_big
theorem big : 10^30 < s.r 1 :=
  s.log_big'.trans_lt <|
    (Real.log_le_sub_one_of_pos (s.r_pos 1)).trans_lt (sub_lt_self _ zero_lt_one)
theorem n_pos (k) : 0 < s.n k := by rw [n_eq]; exact pow_pos s.base_pos k
instance (k) : NeZero (s.n k) := ⟨(s.n_pos k).ne'⟩
theorem n_strictMono : StrictMono s.n := by
  intro i j h
  rw [n_eq, n_eq]
  exact Nat.pow_lt_pow_right s.one_lt_base h
@[simp] theorem n_zero : s.n 0 = 1 := by rw [n_eq, pow_zero]
theorem n_one : s.n 1 = s.base := by rw [n_eq, pow_one]
theorem n_add (i j) : s.n (i+j) = s.n i * s.n j := by simp only [n_eq, pow_add]
theorem n_mul (i j) : s.n (i*j) = s.n i ^ j := by simp only [n_eq, pow_mul]
@[simp] theorem cast_n (k) : (s.n k : ℝ) = s.r k := by
  rw [n_eq, r_eq, Nat.cast_pow, zpow_natCast]
theorem injective_base : Function.Injective base := by
  rintro ⟨b, _, _, r, hr, n, hn⟩ ⟨b', _, _, r', hr', n', hn'⟩ h
  change b = b' at h
  subst b'
  obtain rfl : r = r' := funext fun i => (hr i).trans (hr' i).symm
  obtain rfl : n = n' := funext fun i => (hn i).trans (hn' i).symm
  rfl
instance : LinearOrder Rate := LinearOrder.lift' base injective_base
theorem exists_lt_base (k : ℕ) : ∃ s : Rate, k < s.base := by
  have h : Tendsto (fun b : ℕ => Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hk,h1,h2⟩ := ((eventually_gt_atTop k).and
    ((eventually_gt_atTop 1).and (h.eventually (eventually_ge_atTop (10^30))))).exists
  exact ⟨⟨b, h1, h2, _, fun _ => rfl, _, fun _ => rfl⟩, hk⟩
instance : Nonempty Rate := by obtain ⟨s,_⟩ := exists_lt_base 0; exact ⟨s⟩
instance : NoMaxOrder Rate := ⟨fun s => exists_lt_base s.base⟩
theorem tendsto_base : Tendsto base atTop atTop :=
  tendsto_atTop.mpr fun k => by
    obtain ⟨s,h⟩ := exists_lt_base k
    exact (eventually_ge_atTop s).mono fun _ ht => le_trans h.le ht
theorem tendsto_n {k : ℕ} (h : 0 < k) :
    Tendsto (fun s : Rate => s.n k) atTop atTop :=
  tendsto_atTop_mono (fun s => (s.n_one.ge).trans (s.n_strictMono.monotone h))
    tendsto_base
theorem tendsto_atTop {k : ℤ} (h : 0 < k) :
    Tendsto (fun s : Rate => s.r k) atTop atTop := by
  have h₁ : 1 ≤ k := Int.add_one_le_iff.mpr h
  exact tendsto_atTop_mono (fun s => s.r_one.ge.trans (s.r_strictMono.monotone h₁))
    (tendsto_natCast_atTop_atTop.comp tendsto_base)
theorem tendsto_zero {k : ℤ} (h : k < 0) :
    Tendsto (fun s : Rate => s.r k) atTop (𝓝 0) := by
  have t := tendsto_inv_atTop_zero.comp (Rate.tendsto_atTop (neg_pos.mpr h))
  simpa only [Function.comp_def, Rate.r_neg, inv_inv] using t
theorem big_r (x : ℝ) : ∀ᶠ s : Rate in atTop, x ≤ s.r 1 :=
  (Rate.tendsto_atTop zero_lt_one).eventually (eventually_ge_atTop x)
theorem big_n (x : ℕ) : ∀ᶠ s : Rate in atTop, x ≤ s.n 1 :=
  (tendsto_n Nat.zero_lt_one).eventually (eventually_ge_atTop x)
theorem small {x : ℝ} (h : 0 < x) : ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x :=
  (Rate.tendsto_zero (neg_neg_of_pos zero_lt_one)).eventually (ge_mem_nhds h)
theorem both {x : ℝ} (h : 0 < x) :
    ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x ∧ x ≤ s.r 1 :=
  (small h).and (big_r x)
end Rate
end
end OAI.NumberTheory.Beal
namespace OAI.NumberTheory.Beal.Rate
end OAI.NumberTheory.Beal.Rate
end
end

-- OAI.NumberTheory.Beal.Rate.Ladder
section
namespace OAI.NumberTheory.Beal.Rate.Ladder
open Real
def cap : ℤ := 100000000000000000000
def res : ℤ := 1000000
theorem cap_pos : 0 < cap := by decide
section
noncomputable section
variable (s : Rate)
def step : ℝ := log (s.r 1) / res
theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'
theorem one_le_step : 1 ≤ step s := (by norm_num : (1 : ℝ) ≤ 10^24).trans (step_big s)
theorem seam : 2 * ((cap:ℝ) * step s) ≤ exp (step s) := by
  have h0 : 0 ≤ step s := zero_le_one.trans (one_le_step s)
  have hB : 4 * (cap:ℝ) ≤ step s :=
    (show 4 * (cap:ℝ) ≤ 10^24 by norm_num [cap]).trans (step_big s)
  linarith [mul_le_mul_of_nonneg_right hB h0,
    Real.quadratic_le_exp_of_nonneg h0]
def f (i : ℤ) : ℝ :=
  if _ : cap < i then exp (f (i-cap))
  else if _ : i < -cap then - exp (f (-i-cap))
  else i * step s
termination_by i.natAbs
decreasing_by
  all_goals have := cap_pos; omega
theorem f_core {i} (hl : -cap ≤ i) (hh : i ≤ cap) :
    f s i = i * step s := by
  rw [f, dite_eq_right hh.not_gt, dite_eq_right hl.not_gt]
theorem f_tail {i} (hi : cap < i) :
    f s i = exp (f s (i-cap)) := by rw [f, dite_eq_left hi]
theorem f_low {i} (hi : i < -cap) :
    f s i = -exp (f s (-i-cap)) := by
  have hh : ¬ cap < i := by have := cap_pos; omega
  rw [f, dite_eq_right hh, dite_eq_left hi]
@[simp] theorem f_zero : f s 0 = 0 := by
  rw [f_core s (by decide) (by decide), Int.cast_zero, zero_mul]
theorem f_one : f s 1 = step s := by
  rw [f_core s (by decide) (by decide), Int.cast_one, one_mul]
@[simp] theorem f_neg (i) : f s (-i) = -f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h, f_low s (neg_lt_neg h), neg_neg]
  rcases lt_or_ge i (-cap) with h'|h'
  · rw [f_low s h', f_tail s (by omega : cap < -i), neg_neg]
  rw [f_core s h' h, f_core s (neg_le_neg h) (by omega), Int.cast_neg, neg_mul]
theorem f_add_cap {i} (hi : 0 < i) :
    f s (i+cap) = exp (f s i) := by
  rw [f_tail s (by omega : cap < i+cap), add_sub_cancel_right]
theorem f_nonneg {i} (hi : 0 ≤ i) : 0 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    positivity
  rw [f_core s ((by decide : -cap ≤ 0).trans hi) h]
  exact mul_nonneg (by exact_mod_cast hi) (zero_le_one.trans (one_le_step s))
theorem one_le_f {i} (hi : 0 < i) : 1 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    exact one_le_exp (f_nonneg s (sub_nonneg.mpr h.le))
  rw [f_core s ((by decide : -cap ≤ 0).trans hi.le) h]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  exact one_le_mul_of_one_le_of_one_le hi' (one_le_step s)
theorem gap_aux (i : ℤ) (hi : 0 ≤ i) :
    1 + f s i ≤ f s (i+1) ∧ (cap ≤ i → 2 * f s i ≤ f s (i+1)) := by
  have hc := cap_pos
  rcases lt_or_ge i cap with h|h
  · refine ⟨?_, fun hn => (h.not_ge hn).elim⟩
    rw [f_core s (i := i) (by omega) h.le,
      f_core s (i := i+1) (by omega) (by omega), Int.cast_add, Int.cast_one, add_mul, one_mul]
    rw [add_comm]
    gcongr
    exact one_le_step s
  suffices hh : 2 * f s i ≤ f s (i+1) from
    ⟨(by rw [two_mul] at hh
         exact (add_le_add (one_le_f s (hc.trans_le h)) le_rfl).trans hh), fun _ => hh⟩
  rcases h.eq_or_lt with rfl|h
  · rw [add_comm, f_add_cap s zero_lt_one, f_one, f_core s (by decide) le_rfl]
    exact seam s
  have ih := (gap_aux (i-cap) (by omega)).1
  rw [f_tail s h, f_tail s (by omega : cap < i+1), show i+1-cap=i-cap+1 by omega]
  calc
    _ ≤ exp 1 * _ := mul_le_mul_of_nonneg_right
      (by simpa only [one_add_one_eq_two] using add_one_le_exp 1) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr ih
termination_by i.toNat
decreasing_by have := cap_pos; omega
theorem gap (i) : 1 + f s i ≤ f s (i+1) := by
  rcases lt_or_ge i 0 with h|h
  · have t := (gap_aux s (-(i+1)) (by omega)).1
    rw [f_neg, show -(i+1)+1 = -i by omega, f_neg] at t
    linarith
  exact (gap_aux s i h).1
theorem f_strictMono : StrictMono (f s) := by
  apply strictMono_int_of_lt_succ
  intro i
  exact (lt_add_of_pos_left _ zero_lt_one).trans_le (gap s i)
end
end
section
def plusCore (i j : ℤ) : ℤ :=
  if cap < i+j then cap+1
  else if i+j < -cap then -cap
  else i+j
def plusTail (i j : ℤ) : ℤ :=
  if i == -j then 0
  else if 0 < j then i+1 else i
def plus (i j : ℤ) : ℤ :=
  if i.natAbs ≤ cap.toNat && j.natAbs ≤ cap.toNat then plusCore i j
  else if i.natAbs < j.natAbs then plusTail j i
  else plusTail i j
def half (i : ℤ) : ℤ :=
  if cap < i then i
  else if i < -cap then i+1
  else (i+1) / 2
end
noncomputable section
variable (s : Rate)
theorem plusCore_bound {i j : ℤ} (hi : i.natAbs ≤ cap.toNat) (hj : j.natAbs ≤ cap.toNat) :
    f s i + f s j ≤ f s (plusCore i j) := by
  have hc := cap_pos
  unfold plusCore
  split
  · refine (add_le_add ((f_strictMono s).monotone (show i ≤ cap by omega))
      ((f_strictMono s).monotone (show j ≤ cap by omega))).trans ?_
    rw [← two_mul]
    exact (gap_aux s cap hc.le).2 le_rfl
  · rw [f_core s (i := i) (by omega) (by omega),
        f_core s (i := j) (by omega) (by omega), ← add_mul, ← Int.cast_add]
    split
    · next h =>
        rw [f_core s le_rfl (by omega : -cap ≤ cap)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le)
          (zero_le_one.trans (one_le_step s))
    · rw [f_core s (i := i+j) (by omega) (by omega)]
theorem plusTail_bound {i j : ℤ} (hi : cap.toNat < i.natAbs) (hj : j.natAbs ≤ i.natAbs) :
    f s i + f s j ≤ f s (plusTail i j) := by
  unfold plusTail
  simp only [beq_iff_eq]
  split
  · next h => rw [h, f_neg, neg_add_cancel, f_zero]
  have hc := cap_pos
  split
  · rcases lt_or_ge i 0 with h|h
    · have h1 : f s j ≤ f s (-(i+1)) :=
        (f_strictMono s).monotone (by omega)
      have h2 := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
      rw [show -(i+1)+1 = -i by omega, f_neg, f_neg] at h2
      rw [f_neg] at h1
      linarith only [h1, h2]
    · have h1 : f s j ≤ f s i := (f_strictMono s).monotone (by omega)
      refine (add_le_add le_rfl h1).trans ?_
      rw [← two_mul]
      exact (gap_aux s i h).2 (by omega)
  · have : f s j ≤ f s 0 := (f_strictMono s).monotone (by omega)
    exact add_le_of_nonpos_right (by simpa using this)
theorem plus_bound (i j : ℤ) :
    f s i + f s j ≤ f s (plus i j) := by
  unfold plus
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h => exact plusCore_bound s h.1 h.2
  split
  · rw [add_comm]
    exact plusTail_bound s (by omega) (by omega)
  exact plusTail_bound s (by omega) (by omega)
theorem half_bound (i : ℤ) :
    f s i ≤ 2 * f s (half i) := by
  have hc := cap_pos
  unfold half
  split
  · rw [two_mul]
    exact le_add_of_nonneg_right (f_nonneg s (by omega))
  split
  · have h := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
    rw [show -(i+1)+1 = -i by omega, f_neg, f_neg, mul_neg] at h
    exact neg_le_neg_iff.mp h
  rw [f_core s (i := i) (by omega) (by omega),
      f_core s (i := (i+1)/2) (by omega) (by omega), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_step s))
  exact_mod_cast (show i ≤ 2 * ((i+1)/2) by omega)
end
section
noncomputable section
variable (s : Rate)
def L (i : ℤ) := exp (f s i)
theorem L_pos (i) : 0 < L s i := exp_pos _
theorem L_strictMono : StrictMono (L s) := exp_strictMono.comp (f_strictMono s)
theorem L_zero : L s 0 = 1 := by rw [L, f_zero, exp_zero]
theorem L_neg (i) : L s (-i) = (L s i)⁻¹ := by rw [L, f_neg, exp_neg]; rfl
theorem L_gap {i j} (h : i < j) : 2 * L s i ≤ L s j := by
  have e : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp 1
  refine (mul_le_mul_of_nonneg_right e (L_pos ..).le).trans ?_
  rw [L, L, ← exp_add]
  exact exp_le_exp.mpr ((gap s i).trans ((f_strictMono s).monotone (by omega)))
theorem L_mul (i j) : L s i * L s j ≤ L s (plus i j) := by
  unfold L
  rw [← exp_add]
  exact exp_le_exp.mpr (plus_bound ..)
theorem L_mul_lower (i j) : L s (-(plus (-i) (-j))) ≤ L s i * L s j := by
  have h := plus_bound s (-i) (-j)
  rw [f_neg, f_neg, ← neg_add] at h
  unfold L
  rw [← exp_add, f_neg]
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)
theorem L_sqrt (i) : √(L s i) ≤ L s (half i) := by
  refine (sqrt_le_iff).mpr ⟨(L_pos ..).le, ?_⟩
  unfold L
  rw [sq, ← exp_add, ← two_mul]
  exact exp_le_exp.mpr (half_bound ..)
theorem L_sqrt_lower (i) : L s (-half (-i)) ≤ √(L s i) := by
  refine le_sqrt_of_sq_le ?_
  have h := half_bound s (-i)
  unfold L
  rw [sq, ← exp_add, ← two_mul, f_neg, mul_neg]
  rw [f_neg] at h
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)
theorem L_one_big : 10^30 ≤ L s 1 := by
  rw [L, f_one]
  refine le_trans ?_ (seam s)
  have hc : 0 ≤ (cap : ℝ) := by exact_mod_cast cap_pos.le
  calc
    _ ≤ 2 * ((cap : ℝ) * 10^24) := by norm_num [cap]
    _ ≤ _ := by gcongr; exact step_big s
theorem L_rate (k : ℤ) (hk : (k*res).natAbs ≤ cap.toNat) :
    s.r k = L s (k*res) := by
  have := cap_pos
  apply log_injOn_pos (s.r_pos k) (L_pos ..)
  change Real.log (s.r k) = Real.log (L s (k*res))
  rw [L, log_exp, f_core s (i := k*res) (by omega) (by omega), s.log_r, step,
    Int.cast_mul, mul_assoc]
  rw [mul_div_cancel₀ _ (by norm_num [res] : (res:ℝ) ≠ 0)]
theorem L_exp {i} (hi : 0 < i) : exp (L s i) = L s (i+cap) := by
  unfold L
  rw [f_add_cap s hi]
theorem L_log {i} (hi : cap < i) : log (L s i) = L s (i-cap) := by
  unfold L
  rw [log_exp, f_tail s hi]
theorem L_log_neg (i) : log (L s (-i)) = - log (L s i) := by rw [L_neg, log_inv]
theorem L_log_big {i} (hi : 0 < i) : 1 ≤ log (L s i) := by
  rw [L, log_exp]
  exact one_le_f s hi
theorem L_log_core {i} (hi : i ≤ cap) : log (L s i) ≤ L s 1 := by
  rw [L, log_exp, L, f_one]
  refine ((f_strictMono s).monotone hi).trans ?_
  rw [f_core s (by decide) le_rfl]
  refine le_trans ?_ (seam s)
  rw [two_mul]
  have hs := one_le_step s
  have hc := cap_pos
  exact le_add_of_nonneg_right (by positivity)
end
end
end OAI.NumberTheory.Beal.Rate.Ladder
end

-- OAI.NumberTheory.Beal.Rate.Upper
section
namespace OAI.NumberTheory.Beal.Rate.Ladder
open Real
section
inductive U where
  | pos (i : ℤ)
  | zero
  | neg (i : ℤ)
  | any
  deriving BEq, Repr, Inhabited
namespace U
def B (s : Rate) (x : ℝ) : U → Prop
  | pos i => x ≤ L s i
  | zero => x ≤ 0
  | neg i => x ≤ -L s i
  | any => True
variable {s : Rate} {x y : ℝ}
theorem B.mono {u : U} (hy : u.B s y) (h : x ≤ y) : u.B s x := by
  cases u
  · exact h.trans hy
  · exact h.trans hy
  · exact h.trans hy
  · trivial
def le : U → U → Bool
  | any, any => true
  | any, _ => false
  | pos i, pos j => decide (i ≤ j)
  | pos _, any => true
  | pos _, _ => false
  | zero, neg _ => false
  | zero, _ => true
  | neg i, neg j => decide (j ≤ i)
  | neg _, _ => true
def max (u v : U) := if u.le v then v else u
def min (u v : U) := if u.le v then u else v
theorem B.weaken {u v : U} (h : u.B s x) (hl : u.le v = true) : v.B s x := by
  cases u <;> cases v <;> simp [le, B] at *
  · exact h.trans ((L_strictMono s).monotone hl)
  · exact h.trans (L_pos ..).le
  · exact h
  · exact h.trans ((neg_nonpos.mpr (L_pos ..).le).trans (L_pos ..).le)
  · exact h.trans (neg_nonpos.mpr (L_pos ..).le)
  · exact h.trans (neg_le_neg ((L_strictMono s).monotone hl))
variable {u v : U}
theorem B.min_same (hu : u.B s x) (hv : v.B s x) : (u.min v).B s x := by
  unfold min; split <;> assumption
theorem B.max_left (hu : u.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hu.weaken ‹_›
  · exact hu
theorem B.max_right (hv : v.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hv
  next h =>
    apply hv.weaken
    cases u <;> cases v <;> simp [le] at h ⊢ <;> exact h.le
def addMixed (i j : ℤ) : U :=
  if i < j then neg (j - 1) else if j < i then pos i else zero
theorem addMixed_B (s : Rate) (i j : ℤ) : B s (L s i + -L s j) (addMixed i j) := by
  unfold addMixed
  split
  · next h =>
      have h₁ := (L_strictMono s).monotone (show i ≤ j-1 by omega)
      have h₂ := L_gap s (show j-1 < j by omega)
      simp only [B]
      linarith
  split
  · exact add_le_of_nonpos_right (neg_nonpos.mpr (L_pos ..).le)
  · rw [show i = j by omega, add_neg_cancel]
    exact le_refl _
def add : U → U → U
  | any, _ => any
  | zero, y => y
  | pos _, any => any
  | pos i, zero => pos i
  | pos i, pos j => pos (Max.max i j + 1)
  | pos i, neg j => addMixed i j
  | neg _, any => any
  | neg i, zero => neg i
  | neg i, pos j => addMixed j i
  | neg i, neg j => neg (Max.max i j)
theorem B.add (hx : u.B s x) (hy : v.B s y) : (u.add v).B s (x+y) := by
  cases u
  case any => simp [U.add, B]
  case zero =>
    simpa only [U.add] using (hy.mono (show x+y ≤ y from add_le_of_nonpos_left hx))
  case pos i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      simp only [U.add, B] at *
      have h := L_gap s (show Max.max i j < Max.max i j + 1 by omega)
      rw [two_mul] at h
      exact (add_le_add (hx.trans ((L_strictMono s).monotone (le_max_left ..)))
        (hy.trans ((L_strictMono s).monotone (le_max_right ..)))).trans h
    case neg j => exact (addMixed_B s i j).mono (add_le_add hx hy)
  case neg i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      rw [add_comm]
      exact (addMixed_B s j i).mono (add_le_add hy hx)
    case neg j =>
      simp only [U.add, B] at *
      rcases le_total i j with h|h
      · rw [max_eq_right h]
        exact (add_le_of_nonpos_left (hx.trans (neg_nonpos.mpr (L_pos ..).le))).trans hy
      · rw [max_eq_left h]
        exact (add_le_of_nonpos_right (hy.trans (neg_nonpos.mpr (L_pos ..).le))).trans hx
def mulNN (lx ux uy : U) : U :=
  if ux.le zero then zero
  else match uy with
    | any => any
    | pos j => match ux with
      | pos i => pos (plus i j)
      | _ => any
    | zero => zero
    | neg j => match lx with
      | neg i => neg (-plus (-i) (-j))
      | _ => zero
theorem mulNN_B {lx ux uy : U} (hx : 0 ≤ x)
    (l : lx.B s (-x)) (u : ux.B s x) (v : uy.B s y) :
    (mulNN lx ux uy).B s (x*y) := by
  unfold mulNN
  split
  · next h =>
      rw [le_antisymm (u.weaken h) hx, zero_mul]
      exact le_refl _
  cases uy
  case any => trivial
  case pos j =>
    cases ux
    case pos i =>
      exact ((mul_le_mul_of_nonneg_left v hx).trans
        (mul_le_mul_of_nonneg_right u (L_pos ..).le)).trans (L_mul ..)
    all_goals trivial
  case zero => exact mul_nonpos_of_nonneg_of_nonpos hx v
  case neg j =>
    have h : x*y ≤ x * -L s j := mul_le_mul_of_nonneg_left v hx
    have hj := L_pos s j
    cases lx
    case neg i =>
      have hi : L s i ≤ x := neg_le_neg_iff.mp l
      rw [mul_neg] at h
      exact h.trans (neg_le_neg ((L_mul_lower s i j).trans
        (mul_le_mul_of_nonneg_right hi hj.le)))
    all_goals exact h.trans (mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr hj.le))
def mul (lx ux ly uy : U) : U :=
  if lx.le zero then mulNN lx ux uy
  else if ux.le zero then mulNN ux lx ly
  else (mulNN lx ux uy).max (mulNN ux lx ly)
theorem mul_B {lx ux ly uy : U}
    (h1 : lx.B s (-x)) (h2 : ux.B s x) (h3 : ly.B s (-y)) (h4 : uy.B s y) :
    (mul lx ux ly uy).B s (x*y) := by
  have hm (hx : x ≤ 0) : (mulNN ux lx ly).B s (x*y) := by
    rw [← neg_mul_neg]
    exact mulNN_B (neg_nonneg.mpr hx) (by rwa [neg_neg]) h1 h3
  unfold mul
  split
  · next h => exact mulNN_B (neg_nonpos.mp (h1.weaken h)) h1 h2 h4
  split
  · next h => exact hm (h2.weaken h)
  rcases le_total 0 x with hx|hx
  · exact (mulNN_B hx h1 h2 h4).max_left
  · exact (hm hx).max_right
def inv (l u : U) : U :=
  match l with
  | neg i => pos (-i)
  | pos i =>
    match u with
    | neg _ => neg (-i)
    | zero => zero
    | _ => any
  | _ => if u.le zero then zero else any
theorem inv_B {l u : U} (h : l.B s (-x)) (h' : u.B s x) :
    (inv l u).B s x⁻¹ := by
  cases l
  case neg i =>
    have hi : L s i ≤ x := neg_le_neg_iff.mp h
    simp only [inv, B, L_neg]
    exact inv_anti₀ (L_pos ..) hi
  case pos i =>
    cases u
    case neg j =>
      have hp : 0 < -x := neg_pos.mpr (
        (show x ≤ -L s j from h').trans_lt (neg_neg_of_pos (L_pos ..)))
      simp only [inv, B, L_neg]
      have ht : (L s i)⁻¹ ≤ (-x)⁻¹ := inv_anti₀ hp h
      simpa only [inv_neg, neg_neg] using neg_le_neg ht
    case zero => exact inv_nonpos.mpr h'
    all_goals trivial
  all_goals
    simp only [inv]
    split
    · next h => exact inv_nonpos.mpr (h'.weaken h)
    · trivial
def nonpos (u v : U) : Bool := (u.add v).le zero
theorem B.nonpos (hx : u.B s x) (hy : v.B s (-y)) (h : nonpos u v) : x ≤ y :=
  sub_nonpos.mp ((hx.add hy).weaken h)
def negative (u : U) : Bool :=
  match u with
  | neg _ => true
  | _ => false
theorem B.negative (hx : u.B s x) (h : u.negative) : x < 0 := by
  cases u <;> simp [U.negative] at h
  exact lt_of_le_of_lt hx (neg_neg_of_pos (L_pos ..))
def sqrtU : U → U
  | any => any
  | pos i => pos (half i)
  | _ => zero
def sqrtL : U → U
  | neg i => neg (-half (-i))
  | _ => zero
theorem B.sqrtU (hx : u.B s x) : u.sqrtU.B s (√x) := by
  cases u
  case any => trivial
  case pos i => exact (sqrt_le_sqrt hx).trans (L_sqrt ..)
  case zero => exact (sqrt_eq_zero_of_nonpos hx).le
  case neg i =>
    simp only [B] at hx
    exact (sqrt_eq_zero_of_nonpos (hx.trans (neg_nonpos.mpr (L_pos ..).le))).le
theorem B.sqrtL (hx : u.B s (-x)) : u.sqrtL.B s (-√x) := by
  cases u
  case neg i =>
    exact neg_le_neg ((L_sqrt_lower ..).trans (sqrt_le_sqrt (neg_le_neg_iff.mp hx)))
  all_goals exact neg_nonpos.mpr (sqrt_nonneg _)
def expU : U → U
  | any => any
  | pos i => pos (if 0 < i then i+cap else 1)
  | zero => pos 0
  | neg i => pos (if 0 < i then -(i+cap) else 0)
def expL (u : U) : U :=
  match u.expU with
  | pos i => neg (-i)
  | _ => zero
theorem B.expU (hx : u.B s x) : u.expU.B s (exp x) := by
  cases u
  case any => trivial
  case pos i =>
    simp only [U.expU, B]
    split
    · next h => rw [← L_exp s h]; exact exp_le_exp.mpr hx
    next h =>
      have hi : L s i ≤ 1 := (L_zero s) ▸ (L_strictMono s).monotone (le_of_not_gt h)
      rw [← le_log_iff_exp_le (L_pos ..)]
      exact le_trans hx (hi.trans (L_log_big s zero_lt_one))
  case zero =>
    simp only [U.expU, B, L_zero]
    exact exp_le_one_iff.mpr hx
  case neg i =>
    simp only [U.expU, B] at *
    split
    · next h =>
        rw [L_neg, ← L_exp s h, ← exp_neg]
        exact exp_le_exp.mpr hx
    rw [L_zero]
    exact exp_le_one_iff.mpr (hx.trans (neg_nonpos.mpr (L_pos ..).le))
theorem B.expL (hx : u.B s (-x)) : u.expL.B s (-exp x) := by
  have h := hx.expU
  unfold U.expL
  generalize u.expU = v at *
  cases v
  case pos i =>
    have he := inv_anti₀ (exp_pos _) (show exp (-x) ≤ L s i from h)
    rw [exp_neg, inv_inv] at he
    simpa only [B, L_neg] using neg_le_neg he
  all_goals exact neg_nonpos.mpr (exp_pos _).le
def logPos (i : ℤ) : U :=
  if cap < i then pos (i-cap)
  else if cap < -i then neg (-i-cap)
  else if i < 0 then neg 0
  else if 0 < i then pos 1
  else zero
theorem logPos_B (s : Rate) (i : ℤ) : (logPos i).B s (log (L s i)) := by
  unfold logPos
  split
  · next h => exact (L_log s h).le
  split
  · next h =>
      simp only [B, ← L_log s h, L_log_neg, neg_neg, le_refl]
  split
  · next h =>
      have ht := L_log_big s (neg_pos.mpr h)
      rw [L_log_neg] at ht
      simpa only [B, L_zero, neg_neg] using neg_le_neg ht
  split
  · exact L_log_core s (by omega)
  rw [show i = 0 by omega, L_zero, log_one]
  exact le_refl _
def logU (l u : U) : U :=
  match u with
  | any => any
  | pos i => if l.negative then logPos i else (logPos i).max zero
  | _ => zero
def logL (l u : U) : U :=
  match l with
  | neg i => logPos (-i)
  | _ => if u.le zero then zero else any
theorem logU_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logU l u).B s (log x) := by
  cases u
  case any => trivial
  case zero => rw [le_antisymm hu h0, log_zero]; exact le_refl _
  case neg i => exact (not_le.mpr (hu.negative rfl) h0).elim
  case pos i =>
    simp only [logU]
    split
    · next h =>
        have hx : 0 < x := neg_neg_iff_pos.mp (hl.negative h)
        exact (logPos_B s i).mono (log_le_log hx hu)
    rcases h0.eq_or_lt with h0|h0
    · apply B.max_right
      rw [← h0, log_zero]
      exact le_refl _
    exact ((logPos_B s i).mono (log_le_log h0 hu)).max_left
theorem logL_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logL l u).B s (-log x) := by
  unfold logL
  cases l
  case neg i =>
    have h := neg_le_neg (log_le_log (L_pos ..) (neg_le_neg_iff.mp hl))
    rw [← L_log_neg] at h
    exact (logPos_B s (-i)).mono h
  all_goals
    dsimp only
    split
    · next h =>
        rw [le_antisymm (hu.weaken h) h0, log_zero, neg_zero]
        exact le_refl _
    trivial
end U
end
end OAI.NumberTheory.Beal.Rate.Ladder
end

-- OAI.NumberTheory.Beal.Rate.Pair
section
section
namespace OAI.NumberTheory.Beal.Rate.Ladder
open Real
structure Box where
  l : U
  u : U
  deriving BEq, Repr, Inhabited
namespace Box
def any : Box := ⟨.any, .any⟩
def rung (i : ℤ) : Box := ⟨.neg i, .pos i⟩
def zero : Box := ⟨.zero, .zero⟩
def one : Box := rung 0
def nn : Box := ⟨.zero, .any⟩
def inter (a b : Box) : Box := ⟨a.l.min b.l, a.u.min b.u⟩
def above (a : Box) : Box := ⟨a.l, .any⟩
def below (a : Box) : Box := ⟨.any, a.u⟩
def le (a b : Box) : Bool := a.u.nonpos b.l
def lt (a b : Box) : Bool := (a.u.add b.l).negative
def neg (a : Box) : Box := ⟨a.u, a.l⟩
def add (a b : Box) : Box := ⟨a.l.add b.l, a.u.add b.u⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box :=
  ⟨U.mul a.l a.u b.u b.l, U.mul a.l a.u b.l b.u⟩
def inv (a : Box) : Box :=
  ⟨U.inv a.u a.l, U.inv a.l a.u⟩
def div (a b : Box) : Box := mul a (inv b)
def max (a b : Box) : Box := ⟨a.l.min b.l, a.u.max b.u⟩
def min (a b : Box) : Box := ⟨a.l.max b.l, a.u.min b.u⟩
def abs (a : Box) : Box := (a.max a.neg).inter nn
def sq (a : Box) : Box := (a.mul a).inter nn
def exp (a : Box) : Box := ⟨a.l.expL, a.u.expU⟩
def logNN (a : Box) : Box := ⟨U.logL a.l a.u, U.logU a.l a.u⟩
def log (a : Box) : Box := logNN a.abs
def sqrt (a : Box) : Box := ⟨a.l.sqrtL, a.u.sqrtU⟩
end Box
def Fits (s : Rate) (x : ℝ) (a : Box) : Prop :=
  a.l.B s (-x) ∧ a.u.B s x
namespace Fits
variable (s : Rate)
theorem any (x) : Fits s x .any := ⟨trivial, trivial⟩
theorem zero : Fits s 0 .zero := ⟨(neg_zero (G := ℝ)).le, le_rfl⟩
theorem rung (i) : Fits s (L s i) (.rung i) := ⟨le_rfl, le_rfl⟩
theorem one : Fits s 1 .one := by rw [← L_zero s]; exact rung ..
theorem nn (x) (h : 0 ≤ x) : Fits s x .nn := ⟨neg_nonpos.mpr h, trivial⟩
variable {s}
theorem inter {x a b} (ha : Fits s x a) (hb : Fits s x b) :
    Fits s x (a.inter b) :=
  ⟨ha.1.min_same hb.1, ha.2.min_same hb.2⟩
theorem above {x y a} (hx : Fits s x a) (h : x ≤ y) :
    Fits s y a.above :=
  ⟨hx.1.mono (neg_le_neg h), trivial⟩
theorem below {x y a} (hy : Fits s y a) (h : x ≤ y) :
    Fits s x a.below :=
  ⟨trivial, hy.2.mono h⟩
theorem le {x y a b} (hx : Fits s x a) (hy : Fits s y b)
    (h : a.le b) : x ≤ y := hx.2.nonpos hy.1 h
theorem lt {x y a b} (hx : Fits s x a) (hy : Fits s y b)
    (h : a.lt b) : x < y :=
  sub_neg.mp ((hx.2.add hy.1).negative h)
theorem neg {x a} (hx : Fits s x a) :
    Fits s (-x) a.neg :=
  ⟨by rw [neg_neg]; exact hx.2, hx.1⟩
theorem add {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x+y) (a.add b) :=
  ⟨by rw [neg_add]; exact hx.1.add hy.1, hx.2.add hy.2⟩
theorem sub {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
theorem mul {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x*y) (a.mul b) :=
  ⟨by rw [← mul_neg]; exact U.mul_B hx.1 hx.2 hy.neg.1 hy.neg.2,
   U.mul_B hx.1 hx.2 hy.1 hy.2⟩
theorem inv {x a} (hx : Fits s x a) :
    Fits s x⁻¹ a.inv :=
  ⟨by rw [← inv_neg]; exact U.inv_B hx.neg.1 hx.neg.2,
   U.inv_B hx.1 hx.2⟩
theorem div {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (x/y) (a.div b) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv
theorem max {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (max x y) (a.max b) := by
  refine ⟨(hx.1.mono (neg_le_neg (le_max_left x y))).min_same
    (hy.1.mono (neg_le_neg (le_max_right ..))), ?_⟩
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact hy.2.max_right
  · rw [max_eq_left h]
    exact hx.2.max_left
theorem min {x y a b} (hx : Fits s x a) (hy : Fits s y b) :
    Fits s (min x y) (a.min b) := by
  have h := (hx.neg.max hy.neg).neg
  rw [neg_sup, neg_neg, neg_neg] at h
  exact h
theorem abs {x a} (hx : Fits s x a) :
    Fits s |x| a.abs :=
  (hx.max hx.neg).inter (nn _ _ (abs_nonneg x))
theorem sq {x a} (hx : Fits s x a) :
    Fits s (x^2) a.sq :=
  inter (by rw [pow_two]; exact hx.mul hx) (nn _ _ (sq_nonneg x))
theorem exp {x a} (hx : Fits s x a) :
    Fits s (exp x) a.exp :=
  ⟨hx.1.expL, hx.2.expU⟩
theorem logNN {x a} (hx : Fits s x a) (h : 0 ≤ x) :
    Fits s (log x) a.logNN :=
  ⟨U.logL_B h hx.1 hx.2, U.logU_B h hx.1 hx.2⟩
theorem log {x a} (hx : Fits s x a) :
    Fits s (log x) a.log := by
  rw [← log_abs]
  exact hx.abs.logNN (abs_nonneg _)
theorem sqrt {x a} (hx : Fits s x a) :
    Fits s (√x) a.sqrt :=
  ⟨hx.1.sqrtL, hx.2.sqrtU⟩
theorem neg_back {x a} (hx : Fits s (-x) a) :
    Fits s x a.neg := by
  simpa only [neg_neg] using hx.neg
theorem abs_back {x a} (hx : Fits s |x| a) :
    Fits s x ⟨a.u, a.u⟩ :=
  ⟨hx.2.mono (neg_le_abs _), hx.2.mono (le_abs_self _)⟩
theorem exp_back {x a} (hx : Fits s (Real.exp x) a) :
    Fits s x a.log := by
  simpa only [log_exp] using hx.log
theorem inv_back {x a} (hx : Fits s x⁻¹ a) :
    Fits s x a.inv := by
  simpa only [inv_inv] using hx.inv
theorem log_back {x a} (hx : Fits s (Real.log x) a) :
    Fits s x ⟨a.exp.u, a.exp.u⟩ := by
  have h : |x| ≤ Real.exp (Real.log x) := by
    by_cases hx0 : x = 0
    · simpa only [hx0, abs_zero] using (exp_pos (Real.log 0)).le
    rw [Real.exp_log_eq_abs hx0]
  exact ⟨hx.exp.2.mono ((neg_le_abs x).trans h),
    hx.exp.2.mono ((le_abs_self x).trans h)⟩
theorem pow_zero (s : Rate) (x : ℝ) : Fits s (x ^ 0) .one := by
  simpa using (one s)
theorem pow_one {x a} (hx : Fits s x a) : Fits s (x ^ 1) a := by
  simpa using hx
theorem pow_double {x k a} (h : Fits s (x ^ (k : ℕ)) a) :
    Fits s (x ^ (k*2)) a.sq := by
  rw [pow_mul]; exact h.sq
theorem pow_odd {x k a b} (hx : Fits s x a) (h : Fits s (x ^ (k : ℕ)) b) :
    Fits s (x ^ (k*2+1)) (b.sq.mul a) := by
  rw [pow_succ]; exact h.pow_double.mul hx
theorem zpowNat {x k a} (h : Fits s (x ^ (k : ℕ)) a) :
    Fits s (x ^ (k : ℤ)) a := by
  simpa using h
theorem zpowNeg {x k a} (h : Fits s (x ^ (k : ℕ)) a) :
    Fits s (x ^ (-(k : ℤ))) a.inv := by
  rw [zpow_neg]; exact h.zpowNat.inv
end Fits
namespace Box
def floor (a : Box) : Box :=
  let l := ((a.sub .one).max .zero).l
  ⟨l, (a.max .zero).u⟩
def ceil (a : Box) : Box :=
  ⟨(a.max .zero).l, ((a.add .one).max .zero).u⟩
def tiny : Box := ⟨.neg 0, .pos 1⟩
def lit (n : ℕ) : Box :=
  if n == 0 then .zero
  else if n == 1 then .one
  else if n ≤ 1000000000000000000000000000000 then tiny
  else ⟨.neg 0, .any⟩
end Box
namespace Fits
noncomputable def cast (n : ℕ) : ℝ := n
variable {s : Rate}
theorem floor {x a} (hx : Fits s x a) :
    Fits s (⌊x⌋₊ : ℝ) a.floor := by
  have hi : (⌊x⌋₊ : ℝ) ≤ Max.max x 0 :=
    (Nat.cast_le.mpr (Nat.floor_mono (le_max_left ..))).trans
      (Nat.floor_le (le_max_right ..))
  have lo : Max.max (x-1) 0 ≤ (⌊x⌋₊ : ℝ) :=
    max_le (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one x).le) (Nat.cast_nonneg _)
  exact ⟨((hx.sub (one _)).max (zero _)).1.mono (neg_le_neg lo),
    (hx.max (zero _)).2.mono hi⟩
theorem ceil {x a} (hx : Fits s x a) :
    Fits s (⌈x⌉₊ : ℝ) a.ceil := by
  have hi : (⌈x⌉₊ : ℝ) ≤ Max.max (x+1) 0 := by
    rcases le_total 0 x with h | h
    · exact (Nat.ceil_lt_add_one h).le.trans (le_max_left ..)
    rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
    exact le_max_right ..
  have lo : Max.max x 0 ≤ (⌈x⌉₊ : ℝ) :=
    max_le (Nat.le_ceil x) (Nat.cast_nonneg _)
  exact ⟨(hx.max (zero _)).1.mono (neg_le_neg lo),
    ((hx.add (one _)).max (zero _)).2.mono hi⟩
theorem natNN (s : Rate) (k : ℕ) : Fits s k .nn :=
  nn _ _ (Nat.cast_nonneg _)
theorem lit (s : Rate) (n : ℕ) : Fits s n (Box.lit n) := by
  unfold Box.lit
  simp only [beq_iff_eq]
  split
  · next h => rw [h, Nat.cast_zero]; exact zero _
  next h0 =>
  split
  · next h => rw [h, Nat.cast_one]; exact one _
  have hlo : U.B s (-(n : ℝ)) (.neg 0) := by
    simpa only [U.B, L_zero, neg_le_neg_iff] using
      (show 1 ≤ (n : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  split
  · next h =>
      have : (n : ℝ) ≤ 10^30 := by
        exact_mod_cast (show n ≤ 10^30 from h)
      exact ⟨hlo, this.trans (L_one_big s)⟩
  exact ⟨hlo, trivial⟩
variable {x y : ℕ} {a b : Box}
theorem natAdd (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x+y) (a.add b) := by rw [Nat.cast_add]; exact hx.add hy
theorem natSucc (hx : Fits s x a) :
    Fits s ↑x.succ (a.add .one) := by rw [Nat.cast_succ]; exact hx.add (one _)
theorem natSub (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x-y) ((a.sub b).max .zero) := by
  have h : ((x-y : ℕ) : ℝ) = Max.max ((x : ℝ) - y) 0 := by
    rcases le_total y x with h|h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [h]; exact (hx.sub hy).max (zero _)
theorem natMul (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x*y) (a.mul b) := by rw [Nat.cast_mul]; exact hx.mul hy
theorem natMin (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(Min.min x y) (a.min b) := by rw [Nat.cast_min]; exact hx.min hy
theorem natMax (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(Max.max x y) (a.max b) := by rw [Nat.cast_max]; exact hx.max hy
theorem natDiv (hx : Fits s x a) (hy : Fits s y b) :
    Fits s ↑(x/y) (a.div b).floor := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact (hx.div hy).floor
theorem natPow {x k : ℕ} {a} (h : Fits s ((x:ℝ)^k) a) :
    Fits s ↑(x^k) a := by rw [Nat.cast_pow]; exact h
end Fits
end OAI.NumberTheory.Beal.Rate.Ladder
namespace OAI.NumberTheory.Beal.Rate
theorem r_mono {s t : Rate} (hst : s ≤ t) {k : ℤ} (hk : 0 ≤ k) :
    s.r k ≤ t.r k := by
  rw [r_eq, r_eq]
  exact zpow_le_zpow_left₀ hk (Nat.cast_nonneg _) (Nat.cast_le.mpr hst)
theorem r_anti {s t : Rate} (hst : s ≤ t) {k : ℤ} (hk : k ≤ 0) :
    t.r k ≤ s.r k := by
  simpa only [← Rate.r_neg, neg_neg] using
    inv_anti₀ (s.r_pos _) (Rate.r_mono hst (neg_nonneg.mpr hk))
end OAI.NumberTheory.Beal.Rate
namespace OAI.NumberTheory.Beal.Rate.Ladder
open Real
namespace Box
def home (k : ℤ) := rung (k * res)
def homeOK (k : ℤ) : Bool := decide ((k * res).natAbs ≤ cap.toNat)
def foreign (k : ℤ) : Box :=
  if 0 < k then ⟨.neg 0, .any⟩ else if k < 0 then ⟨.zero, .pos 0⟩ else .one
end Box
namespace Fits
theorem home (s : Rate) (k : ℤ) (h : Box.homeOK k) :
    Fits s (s.r k) (.home k) := by
  simp only [Box.homeOK, decide_eq_true_eq] at h
  rw [L_rate s k h]
  exact rung ..
theorem foreign (s t : Rate) (k : ℤ) :
    Fits s (t.r k) (.foreign k) := by
  unfold Box.foreign
  split
  · next h =>
      refine ⟨?_, trivial⟩
      simpa only [U.B, neg_le_neg_iff, L_zero, t.r_zero] using
        t.r_strictMono.monotone h.le
  split
  · next h =>
      refine ⟨neg_nonpos.mpr (t.r_pos k).le, ?_⟩
      simpa only [U.B, L_zero, t.r_zero] using t.r_strictMono.monotone h.le
  rw [show k=0 by omega, Rate.r_zero]
  exact one _
end Fits
def Box.smaller (k : ℤ) : Box :=
  (foreign k).inter (if k < 0 then (home k).above else (home k).below)
def Box.larger (k : ℤ) : Box :=
  (foreign k).inter (if k < 0 then (home k).below else (home k).above)
namespace Fits
theorem smaller (s t : Rate) (k : ℤ) (h : Box.homeOK k) (ht : t ≤ s) :
    Fits s (t.r k) (.smaller k) := by
  refine (foreign ..).inter ?_
  split
  · exact (home s k h).above (Rate.r_anti ht (by omega))
  · exact (home s k h).below (Rate.r_mono ht (by omega))
theorem larger (s t : Rate) (k : ℤ) (h : Box.homeOK k) (ht : s ≤ t) :
    Fits s (t.r k) (.larger k) := by
  refine (foreign ..).inter ?_
  split
  · exact (home s k h).below (Rate.r_anti ht (by omega))
  · exact (home s k h).above (Rate.r_mono ht (by omega))
end Fits
namespace Fits
theorem viaN {s t : Rate} {k : ℕ} {a} (h : Fits s (t.r k) a) :
    Fits s (t.n k) a := by
  rw [Rate.cast_n]
  exact h
theorem viaBase {s t : Rate} {a} (h : Fits s (t.r 1) a) :
    Fits s t.base a := by
  rw [← t.r_one]
  exact h
end Fits
namespace Helper
theorem nToLe (x y : ℕ) (h : x ≤ y) : (x:ℝ) ≤ y := Nat.cast_le.mpr h
theorem nToEq (x y : ℕ) (h : x = y) : (x:ℝ) = y := congrArg _ h
theorem nOfLe (x y : ℕ) (h : (x:ℝ) ≤ y) : x ≤ y := Nat.cast_le.mp h
theorem nOfLt (x y : ℕ) (h : (x:ℝ) < y) : x < y := Nat.cast_lt.mp h
theorem nOfEq (x y : ℕ) (h : (x:ℝ) = y) : x = y := Nat.cast_inj.mp h
theorem toLe (x y : ℝ) (h : x < y) : x ≤ y := h.le
theorem eqToLe (x y : ℝ) (h : x = y) : x ≤ y := h.le
theorem eqToGe (x y : ℝ) (h : x = y) : y ≤ x := h.ge
theorem eqOfLe (x y : ℝ) : x ≤ y → y ≤ x → x = y := le_antisymm
end Helper
end OAI.NumberTheory.Beal.Rate.Ladder
end
end

-- OAI.NumberTheory.Beal.Numerics.Raw
section
section
namespace OAI.NumberTheory.Beal.Numerics
structure Q where
  n : Int
  d : Nat
  deriving Inhabited, Repr, BEq
namespace Q
def den (a : Q) : Nat := a.d.max 1
noncomputable def val (a : Q) : ℝ := a.n / (a.den : ℝ)
theorem den_pos (a : Q) : 0 < a.den :=
  Nat.succ_le_iff.mp (le_max_right ..)
theorem pos (a : Q) : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos
theorem val_mk (n : Int) (d : Nat) (h : 0 < d) :
    val ⟨n, d⟩ = n / (d : ℝ) := by
  simp [val, den, Nat.max_eq_left (show 1 ≤ d from h)]
def int (n : Int) : Q := ⟨n, 1⟩
def nat (n : Nat) : Q := int n
def zero : Q := nat 0
def one : Q := nat 1
@[simp] theorem val_int (n : Int) : (int n).val = n := by simp [int, val, den]
@[simp] theorem val_nat (n : Nat) : (nat n).val = n := by simp [nat]
@[simp] theorem val_zero : zero.val = 0 := by simp [zero]
@[simp] theorem val_one : one.val = 1 := by simp [one]
variable (a b : Q)
def ble : Bool := a.n * b.den ≤ b.n * a.den
@[simp] theorem ble_spec : a.ble b = true ↔ a.val ≤ b.val := by
  rw [val, val, div_le_div_iff₀ a.pos b.pos, ble, decide_eq_true_eq]
  norm_cast
def min : Q := if a.ble b then a else b
def max : Q := if a.ble b then b else a
@[simp] theorem val_min : (a.min b).val = Min.min a.val b.val := by
  simp only [min, ble_spec]; split <;> simp <;> linarith
@[simp] theorem val_max : (a.max b).val = Max.max a.val b.val := by
  simp only [max, ble_spec]; split <;> simp <;> linarith
def neg : Q := ⟨-a.n, a.den⟩
def add : Q := ⟨a.n*b.den + b.n*a.den, a.den*b.den⟩
def mul : Q := ⟨a.n*b.n, a.den*b.den⟩
@[simp] theorem val_neg : a.neg.val = -a.val := by
  rw [neg, val_mk _ _ a.den_pos, val, Int.cast_neg, neg_div]
@[simp] theorem val_add : (a.add b).val = a.val + b.val := by
  rw [add, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_add_div _ _ a.pos.ne' b.pos.ne']
  push_cast
  ring
@[simp] theorem val_mul : (a.mul b).val = a.val * b.val := by
  rw [mul, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_mul_div_comm]
  push_cast
  rfl
def inv : Q :=
  if a.n = 0 then zero
  else ⟨if 0 ≤ a.n then a.den else -(a.den : Int), a.n.natAbs⟩
@[simp] theorem val_inv : a.inv.val = a.val⁻¹ := by
  rw [show a.val = a.n / (a.den : ℝ) from rfl, inv, inv_div]
  split
  next h => simp [h]
  next h =>
    rw [val_mk _ _ (Int.natAbs_pos.mpr h), show (a.n.natAbs : ℝ) = |(a.n : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    split
    next hn =>
      push_cast
      rw [abs_of_nonneg (by exact_mod_cast hn)]
    next hn =>
      push_cast
      rw [abs_of_nonpos (by exact_mod_cast (not_le.mp hn).le), neg_div_neg_eq]
def pow (k : Nat) : Q :=
  let c : Int := (a.n.natAbs ^ k : Nat)
  ⟨if a.n < 0 && k % 2 == 1 then -c else c, a.den ^ k⟩
@[simp] theorem val_pow (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp only [pow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [val_mk _ _ (pow_pos a.den_pos k), val, div_pow, Nat.cast_pow (α:=ℝ)]
  congr 1
  by_cases h : a.n < 0
  · have hn : (a.n : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [h, true_and, ← Nat.odd_iff]
    split
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, hk.neg_pow, neg_neg]
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, (Nat.not_odd_iff_even.mp hk).neg_pow]
  · have hn : 0 ≤ (a.n : ℝ) := by exact_mod_cast not_lt.mp h
    rw [ite_eq_right (fun hh => h hh.1)]
    push_cast
    rw [abs_of_nonneg hn]
end Q
end OAI.NumberTheory.Beal.Numerics
end
end

-- OAI.NumberTheory.Beal.Numerics.Interval
section
section
namespace OAI.NumberTheory.Beal.Numerics
structure I where
  l : Q
  u : Q
  deriving Inhabited, Repr
def P (x : ℝ) (a : I) : Prop := a.l.val ≤ x ∧ x ≤ a.u.val
def Q.lt (a b : Q) : Bool := ! b.ble a
@[simp] theorem Q.lt_spec (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  simp only [lt, Bool.not_eq_true', ← Bool.not_eq_true, Q.ble_spec, not_le]
namespace I
variable (a b : I)
def exact (q : Q) : I := ⟨q,q⟩
def neg : I := ⟨a.u.neg, a.l.neg⟩
def min : I := ⟨a.l.min b.l, a.u.min b.u⟩
def max : I := ⟨a.l.max b.l, a.u.max b.u⟩
def abs : I := (exact Q.zero).max (a.max a.neg)
def add : I := ⟨a.l.add b.l, a.u.add b.u⟩
def sub : I := a.add b.neg
def scale (q : Q) : I :=
  if Q.zero.ble q then ⟨a.l.mul q, a.u.mul q⟩
  else ⟨a.u.mul q, a.l.mul q⟩
def hull : I := ⟨a.l.min b.l, a.u.max b.u⟩
def mul : I := (a.scale b.l).hull (a.scale b.u)
def away : Bool := Q.zero.lt a.l || a.u.lt Q.zero
def inv : I := ⟨a.u.inv, a.l.inv⟩
def div : I := a.mul b.inv
def pow (n : Nat) : I :=
  let c := if n % 2 == 1 then a else a.abs
  ⟨c.l.pow n, c.u.pow n⟩
end I
variable {x y : ℝ} {a b : I}
theorem P.neg (hx : P x a) : P (-x) a.neg := by
  simpa [P,I.neg] using And.intro hx.2 hx.1
theorem P.add (hx : P x a) (hy : P y b) : P (x+y) (a.add b) := by
  simp only [P,I.add,Q.val_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
theorem P.sub (hx : P x a) (hy : P y b) : P (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
theorem P.min (hx : P x a) (hy : P y b) : P (min x y) (a.min b) := by
  simp only [P,I.min,Q.val_min]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩
theorem P.max (hx : P x a) (hy : P y b) : P (max x y) (a.max b) := by
  simp only [P,I.max,Q.val_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩
theorem P.zero : P 0 (I.exact Q.zero) := by simp [P,I.exact]
theorem P.abs (hx : P x a) : P |x| a.abs := by
  rw [← max_eq_right (abs_nonneg x), abs_eq_max_neg]
  exact P.zero.max (hx.max hx.neg)
theorem P.pow (hx : P x a) (n : Nat) : P (x^n) (a.pow n) := by
  simp only [I.pow, beq_iff_eq, ← Nat.odd_iff, P, Q.val_pow]
  split
  next h => exact ⟨h.pow_le_pow.mpr hx.1, h.pow_le_pow.mpr hx.2⟩
  next h =>
    rw [← (Nat.not_odd_iff_even.mp h).pow_abs x]
    have hl : 0 ≤ a.abs.l.val := by simp [I.abs,I.max,I.exact]
    exact ⟨pow_le_pow_left₀ hl hx.abs.1 _, pow_le_pow_left₀ (abs_nonneg x) hx.abs.2 _⟩
private theorem P.scale (hx : P x a) (q : Q) : P (x*q.val) (a.scale q) := by
  simp only [I.scale,Q.ble_spec,Q.val_zero]
  split
  next h =>
    simp only [P,Q.val_mul]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 h, mul_le_mul_of_nonneg_right hx.2 h⟩
  next h =>
    simp only [P,Q.val_mul]
    have h' := (not_le.mp h).le
    exact ⟨mul_le_mul_of_nonpos_right hx.2 h', mul_le_mul_of_nonpos_right hx.1 h'⟩
theorem P.mul (hx : P x a) (hy : P y b) : P (x*y) (a.mul b) := by
  simp only [P,I.mul,I.hull,Q.val_min,Q.val_max]
  have hl := hx.scale b.l
  have hu := hx.scale b.u
  rcases le_total 0 x with h|h
  · exact ⟨(min_le_left ..).trans (hl.1.trans (mul_le_mul_of_nonneg_left hy.1 h)),
      (mul_le_mul_of_nonneg_left hy.2 h).trans (hu.2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans (hu.1.trans (mul_le_mul_of_nonpos_left hy.2 h)),
      (mul_le_mul_of_nonpos_left hy.1 h).trans (hl.2.trans (le_max_left ..))⟩
theorem P.inv (hx : P x a) (h : a.away = true) : P x⁻¹ a.inv := by
  simp only [P,I.inv,Q.val_inv]
  simp only [I.away,Bool.or_eq_true,Q.lt_spec,Q.val_zero] at h
  rcases h with h|h
  · exact ⟨inv_anti₀ (h.trans_le hx.1) hx.2, inv_anti₀ h hx.1⟩
  · have hx' := hx.2.trans_lt h
    exact ⟨(inv_le_inv_of_neg h hx').mpr hx.2,
      (inv_le_inv_of_neg hx' (hx.1.trans_lt hx')).mpr hx.1⟩
theorem P.div (hx : P x a) (hy : P y b) (h : b.away = true) : P (x/y) (a.div b) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)
theorem P.one : P 1 (I.exact Q.one) := by simp [P,I.exact]
theorem P.natCast (n : Nat) : P n (I.exact (Q.nat n)) := by simp [P,I.exact]
theorem P.intCast (n : Int) : P n (I.exact (Q.int n)) := by simp [P,I.exact]
def Q.sci (n : Nat) (s : Bool) (e : Nat) : Q :=
  if s then ⟨n, 10^e⟩ else Q.nat (n*10^e)
theorem P.sci (n : Nat) (s : Bool) (e : Nat) :
    P (OfScientific.ofScientific n s e) (I.exact (Q.sci n s e)) := by
  rw [NNRatCast.ofScientific_eq_ite]
  simp only [P,I.exact,Q.sci]
  split
  · rw [Q.val_mk _ _ (by positivity), NNRat.cast_divNat]
    simp
  · simp
theorem P.le (hx : P x a) (hy : P y b) (h : a.u.ble b.l = true) : x ≤ y :=
  hx.2.trans (((Q.ble_spec ..).mp h).trans hy.1)
theorem P.lt (hx : P x a) (hy : P y b) (h : a.u.lt b.l = true) : x < y :=
  hx.2.trans_lt (((Q.lt_spec ..).mp h).trans_le hy.1)
end OAI.NumberTheory.Beal.Numerics
end
end

-- OAI.NumberTheory.Beal.Numerics.Exp
section
section
namespace OAI.NumberTheory.Beal.Numerics
open Real
namespace Q
def step (d n : Nat) : Nat := Nat.div (Nat.mul n n) d
def sqs (d n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => step d (sqs d n k)
theorem step_le {d n : Nat} (hd : 0 < d) :
    (step d n : ℝ) / d ≤ ((n : ℝ) / d)^2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have : (step d n : ℝ) * d ≤ (n : ℝ) * n := by
    exact_mod_cast Nat.div_mul_le_self (n*n) d
  field_simp
  simpa only [sq] using this
theorem sqs_le {d n : Nat} {x : ℝ} (hd : 0 < d)
    (h : (n : ℝ) / d ≤ exp x) (k : Nat) :
    (sqs d n k : ℝ) / d ≤ exp (x * 2^k) := by
  induction k with
  | zero => simpa [sqs]
  | succ k ih =>
    rw [sqs, pow_succ, ← mul_assoc, mul_two, exp_add, ← sq]
    exact (step_le hd).trans (pow_le_pow_left₀ (by positivity) ih _)
def floorScaled (a : Q) (d : Nat) : Nat := a.n.toNat * d / a.den
theorem floorScaled_le (a : Q) {d : Nat} (hd : 0 < d) :
    (a.floorScaled d : ℝ) / d ≤ Max.max a.val 0 := by
  by_cases hn : 0 ≤ a.n
  · apply le_max_of_le_left
    rw [val, div_le_div_iff₀ (by positivity) a.pos]
    have h : (a.floorScaled d : ℝ) * a.den ≤ (a.n.toNat : ℝ) * d := by
      exact_mod_cast Nat.div_mul_le_self (a.n.toNat * d) a.den
    rwa [← Int.cast_natCast (R:=ℝ) a.n.toNat, Int.toNat_of_nonneg hn] at h
  · simp [floorScaled, Int.toNat_of_nonpos (not_le.mp hn).le]
def tangent (a : Q) (k : Nat) : Q :=
  (a.mul (nat (2^k)).inv).add one
def expLower (a : Q) (k prec : Nat) : Q :=
  let d := prec+1
  ⟨sqs d ((a.tangent k).floorScaled d) k, d⟩
theorem expLower_le (a : Q) (k prec : Nat) :
    (a.expLower k prec).val ≤ exp a.val := by
  have hd := Nat.succ_pos prec
  rw [expLower, val_mk _ _ hd, Int.cast_natCast]
  have hl : ((a.tangent k).floorScaled (prec+1) : ℝ) / (prec+1 : Nat) ≤
      exp (a.val / 2^k) := by
    refine (floorScaled_le _ hd).trans (max_le ?_ (exp_pos _).le)
    simpa [tangent,div_eq_mul_inv] using add_one_le_exp (a.val / 2^k)
  simpa only [div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] using sqs_le hd hl k
end Q
variable {a : I} {x : ℝ}
def I.exp (a : I) (k p : Nat) : I :=
  ⟨a.l.expLower k p, (a.u.neg.expLower k p).inv⟩
def I.expOK (a : I) (k p : Nat) : Bool :=
  Q.zero.lt (a.u.neg.expLower k p)
theorem P.exp (hx : P x a) (k p : Nat) (h : a.expOK k p = true) :
    P (Real.exp x) (a.exp k p) := by
  simp only [P,I.exp,Q.val_inv]
  refine ⟨(Q.expLower_le ..).trans (exp_le_exp.mpr hx.1), ?_⟩
  simp only [I.expOK,Q.lt_spec,Q.val_zero] at h
  have hh := inv_anti₀ h (Q.expLower_le ..)
  rw [Q.val_neg, exp_neg, inv_inv] at hh
  exact (exp_le_exp.mpr hx.2).trans hh
def I.logOK (a : I) (k p : Nat) (b : I) : Bool :=
  Q.zero.lt a.l &&
  Q.one.ble ((b.l.neg.expLower k p).mul a.l) &&
  a.u.ble (b.u.expLower k p)
theorem P.log (hx : P x a) (k p : Nat) (b : I) (h : a.logOK k p b = true) :
    P (Real.log x) b := by
  simp only [I.logOK,Bool.and_eq_true,Q.lt_spec,Q.ble_spec,Q.val_zero,Q.val_one,Q.val_mul] at h
  rcases h with ⟨⟨ha,h₁⟩,h₂⟩
  have hp := ha.trans_le hx.1
  rw [P, le_log_iff_exp_le hp, log_le_iff_le_exp hp]
  refine ⟨?_, hx.2.trans (h₂.trans (Q.expLower_le ..))⟩
  have hh := h₁.trans (mul_le_mul (Q.expLower_le ..) hx.1 ha.le (exp_pos _).le)
  rw [Q.val_neg, exp_neg, ← div_eq_inv_mul, one_le_div (exp_pos _)] at hh
  exact hh
def I.sqrtOK (a b : I) : Bool :=
  (b.l.pow 2).ble (Q.zero.max a.l) &&
  Q.zero.ble b.u && a.u.ble (b.u.pow 2)
theorem P.sqrt (hx : P x a) (b : I) (h : a.sqrtOK b = true) :
    P (Real.sqrt x) b := by
  simp only [I.sqrtOK,Bool.and_eq_true,Q.ble_spec,Q.val_pow,Q.val_max,Q.val_zero] at h
  rcases h with ⟨⟨hl,h₀⟩,hu⟩
  refine ⟨?_, (Real.sqrt_le_iff).mpr ⟨h₀,hx.2.trans hu⟩⟩
  rcases le_max_iff.mp hl with h|h
  · exact le_trans (by nlinarith only [h] : b.l.val ≤ 0) (sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (h.trans hx.1)
theorem P.rpow (hx : P x a) (y : ℝ) (b : I)
    (h : Q.zero.lt a.l = true) (hh : P (Real.exp (Real.log x * y)) b) :
    P (x ^ y) b := by
  simp only [Q.lt_spec,Q.val_zero] at h
  rwa [Real.rpow_def_of_pos (h.trans_le hx.1)]
end OAI.NumberTheory.Beal.Numerics
end
end

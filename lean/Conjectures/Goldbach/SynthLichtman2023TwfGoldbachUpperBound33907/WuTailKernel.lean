import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailStep

/- SPDX-License-Identifier: Apache-2.0
   The first two cutoffs are asymmetric. The maximum in the denominator
   avoids a separate case for the inactive second cutoff. -/

open Set
noncomputable section
namespace WuChen.Tail

def upper (D b v : ℝ) : ℝ := D / max (D / (v + 1)) (D - b * v)

def rung (D c b r v : ℝ) : ℝ :=
  max 0 (Real.log ((upper D b v - 1 + r) / (D / c - 1 + r)))

def seed (D a b r v : ℝ) : ℝ := (rung D a b r v + rung D b b r v) / 2

variable {D a b c r v w : ℝ}

theorem upper_den_pos (hD : 0 < D) (b : ℝ) (hv : 2 ≤ v) :
    0 < max (D / (v + 1)) (D - b * v) :=
  (div_pos hD (show 0 < v + 1 by linarith)).trans_le (le_max_left _ _)

theorem upper_gt_one (hD : 0 < D) (hb : 0 < b) (hv : 2 ≤ v) : 1 < upper D b v := by
  rw [upper, one_lt_div (upper_den_pos hD _ hv)]
  refine max_lt_iff.mpr ⟨(div_lt_iff₀ (show 0 < v + 1 by linarith)).mpr ?_, ?_⟩
  · nlinarith
  · nlinarith

theorem upper_le (hD : 0 < D) (b : ℝ) (hv : 2 ≤ v) : upper D b v ≤ v + 1 := by
  rw [upper, div_le_iff₀ (upper_den_pos hD _ hv), mul_comm]
  exact (div_le_iff₀ (show 0 < v + 1 by linarith)).mp (le_max_left _ _)

theorem upper_le_cap (hD : 0 < D) (h : 0 < D - b * v) :
    upper D b v ≤ D / (D - b * v) :=
  div_le_div_of_nonneg_left hD.le h (le_max_right _ _)

theorem upper_mono (hD : 0 < D) (hb : 0 < b) : MonotoneOn (upper D b) (Ici 2) := by
  intro x hx y hy hxy
  refine div_le_div_of_nonneg_left hD.le (upper_den_pos hD _ hy) (max_le_max ?_ ?_)
  · exact div_le_div_of_nonneg_left hD.le (by linarith [show 2 ≤ x from hx]) (by linarith)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left hxy hb.le) D

theorem upper_cont (hD : 0 < D) (b : ℝ) : ContinuousOn (upper D b) (Ici 2) := by
  have hd : ContinuousOn (fun _ : ℝ => D) (Ici 2) := continuousOn_const
  have hx : ContinuousOn (fun x : ℝ => x + 1) (Ici 2) := by fun_prop
  have hc : ContinuousOn (fun x : ℝ => D / (x + 1)) (Ici 2) :=
    hd.div hx fun x hx' => show x + 1 ≠ 0 by linarith [show 2 ≤ x from hx']
  have hb : ContinuousOn (fun x : ℝ => D - b * x) (Ici 2) := by fun_prop
  exact hd.div (hc.sup hb) fun _ hx' => (upper_den_pos hD b hx').ne'

theorem rung_regular (hc : 0 < c) (hb : 0 < b) (hcD : 2 * c ≤ D) (hr : 0 ≤ r) :
    Regular 2 (rung D c b r) := by
  have hD : 0 < D := by linarith
  have hd : 0 < D / c - 1 + r := by linarith [(le_div_iff₀ hc).mpr hcD]
  have hz : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici 2) := continuousOn_const
  refine ⟨hz.sup ?_, fun _ _ => le_max_left _ _⟩
  have hu : ContinuousOn (fun x => upper D b x - 1 + r) (Ici 2) :=
    ((upper_cont hD b).sub continuousOn_const).add continuousOn_const
  refine (hu.div_const (D / c - 1 + r)).log ?_
  intro x hx
  exact (div_pos (show 0 < upper D b x - 1 + r by linarith [upper_gt_one hD hb hx]) hd).ne'

theorem rung_mono (hc : 0 < c) (hb : 0 < b) (hcD : 2 * c ≤ D) (hr : 0 ≤ r) :
    MonotoneOn (rung D c b r) (Ici 2) := by
  intro x hx y hy hxy
  have hD : 0 < D := by linarith
  have hd : 0 < D / c - 1 + r := by linarith [(le_div_iff₀ hc).mpr hcD]
  have hu : 0 < upper D b x - 1 + r := by linarith [upper_gt_one hD hb hx]
  exact max_le_max le_rfl (Real.log_le_log (div_pos hu hd)
    (div_le_div_of_nonneg_right (by linarith [upper_mono hD hb hx hy hxy]) hd.le))

theorem rung_le (hc : 0 < c) (hb : 0 < b) (hcD : 2 * c ≤ D) (hr : 0 ≤ r)
    (hv : 2 ≤ v) : rung D c b r v ≤ v - 1 := by
  have hD : 0 < D := by linarith
  have hc' : 2 ≤ D / c := (le_div_iff₀ hc).mpr hcD
  have hd : 0 < D / c - 1 + r := by linarith
  have hu : 0 < upper D b v - 1 + r := by linarith [upper_gt_one hD hb hv]
  apply max_le (by linarith)
  apply (Real.log_le_sub_one_of_pos (div_pos hu hd)).trans
  rw [sub_le_sub_iff_right]
  rw [div_le_iff₀ hd]
  nlinarith [upper_le hD b hv]

theorem seed_regular (ha : 0 < a) (hb : 0 < b) (haD : 2 * a ≤ D) (hbD : 2 * b ≤ D)
    (hr : 0 ≤ r) : Regular 2 (seed D a b r) := by
  have h1 := rung_regular ha hb haD hr
  have h2 := rung_regular hb hb hbD hr
  exact ⟨(h1.cont.add h2.cont).div_const _,
    fun x hx => div_nonneg (add_nonneg (h1.nn x hx) (h2.nn x hx)) (by norm_num)⟩

theorem seed_mono (ha : 0 < a) (hb : 0 < b) (haD : 2 * a ≤ D) (hbD : 2 * b ≤ D)
    (hr : 0 ≤ r) : MonotoneOn (seed D a b r) (Ici 2) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right (add_le_add (rung_mono ha hb haD hr hx hy hxy)
    (rung_mono hb hb hbD hr hx hy hxy)) (by norm_num)

theorem seed_le (ha : 0 < a) (hb : 0 < b) (haD : 2 * a ≤ D) (hbD : 2 * b ≤ D)
    (hr : 0 ≤ r) (v : ℝ) (hv : 2 ≤ v) : seed D a b r v ≤ v - 1 := by
  unfold seed
  linarith [rung_le ha hb haD hr hv, rung_le hb hb hbD hr hv]

def kernel (r : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | j + 1 => if 2 ≤ j then step (2 + (↑(j % 2) : ℝ)) r (kernel r f j) else f

variable {f : ℝ → ℝ} {j : ℕ}

theorem kernel_two (r : ℝ) (f : ℝ → ℝ) : kernel r f 2 = f := by
  rw [kernel, ite_eq_right (by norm_num : ¬ 2 ≤ 1)]

theorem kernel_succ (r : ℝ) (f : ℝ → ℝ) (hj : 2 ≤ j) :
    kernel r f (j + 1) = step (2 + (↑(j % 2) : ℝ)) r (kernel r f j) := by
  rw [kernel, ite_eq_left hj]

theorem kernel_regular (hr : 0 ≤ r) (hf : Regular 2 f) (j : ℕ) :
    Regular (2 + (↑(j % 2) : ℝ)) (kernel r f j) := by
  induction j with
  | zero => simpa only [Nat.zero_mod, Nat.cast_zero, add_zero, kernel] using hf
  | succ j ih =>
    rw [kernel]
    split
    · refine step_regular (by simp) hr ih ?_
      have hh : (↑(j % 2) : ℝ) ≤ 1 := by exact_mod_cast (by omega : j % 2 ≤ 1)
      linarith [Nat.cast_nonneg (α := ℝ) ((j + 1) % 2)]
    · have hx : (2 : ℝ) ≤ 2 + ↑((j + 1) % 2) := by simp
      exact ⟨hf.cont.mono (Ici_subset_Ici.mpr hx), fun w hw => hf.nn w (hx.trans hw)⟩

theorem kernel_mono (hr : 0 ≤ r) (hf : Regular 2 f) (h : MonotoneOn f (Ici 2)) (j : ℕ) :
    MonotoneOn (kernel r f j) (Ici (2 + (↑(j % 2) : ℝ))) := by
  cases j with
  | zero => simpa only [Nat.zero_mod, Nat.cast_zero, add_zero, kernel] using h
  | succ j =>
    rw [kernel]
    split
    · intro x hx y _ hxy
      refine step_mono (by simp) hr (kernel_regular hr hf j) ?_ hxy
      have hh : (↑(j % 2) : ℝ) ≤ 1 := by exact_mod_cast (by omega : j % 2 ≤ 1)
      have hx' : (2 : ℝ) ≤ x := (by simp : (2 : ℝ) ≤ 2 + ↑((j + 1) % 2)).trans hx
      linarith
    · exact h.mono (Ici_subset_Ici.mpr (by simp))

theorem kernel_odd (r : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    kernel r f (2 * n + 3) = odd r f n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, show 3 = 2 + 1 by rfl,
        kernel_succ r f (j := 2) (by omega), kernel_two, odd]
    norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 3 = 2 * n + 3 + 1 + 1 by omega,
      kernel_succ r f (j := 2 * n + 3 + 1) (by omega),
      kernel_succ r f (j := 2 * n + 3) (by omega), ih, odd,
      show (2 * n + 3 + 1) % 2 = 0 by omega, show (2 * n + 3) % 2 = 1 by omega]
    norm_num

theorem kernel_even (r : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    kernel r f (2 * n + 4) = step 3 r (odd r f n) := by
  rw [show 2 * n + 4 = 2 * n + 3 + 1 by omega, kernel_succ r f (j := 2 * n + 3) (by omega),
    kernel_odd, show (2 * n + 3) % 2 = 1 by omega]
  norm_num

end WuChen.Tail

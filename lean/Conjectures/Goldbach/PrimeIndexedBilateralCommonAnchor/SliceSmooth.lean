import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceMass

open MeasureTheory Finset

namespace BilateralAnchor.Cost

variable {ι : Type*} {lo hi : ι → ℕ}

theorem sliceConv_left (h : sliceBands lo hi) (L : List ι) {x : ℝ} (hx : x ≤ 0) :
    sliceConv lo hi L x = 0 := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    cases L with
    | nil => exact ite_eq_right (fun he => he.1.not_ge (hx.trans (Nat.cast_nonneg _)))
    | cons j L =>
      rw [sliceConv]
      have hle : (lo i : ℝ) ≤ hi i := Nat.cast_le.mpr (h i).2.1
      refine (intervalIntegral.integral_congr_Ioo_of_le hle
        (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
      intro u hu
      dsimp only
      rw [ih (sub_nonpos.mpr (hx.trans ((Nat.cast_nonneg _).trans hu.1.le))), zero_div]

private theorem slice_div_diff (v u r : ℝ) (hu : 1 ≤ u) (hr : 0 ≤ r) :
    ‖v/(u+r) - v/u‖ ≤ ‖v‖ * r := by
  have hpos : 0 < u := by linarith
  have hden : 1 ≤ u * (u+r) := one_le_mul_of_one_le_of_one_le hu (by linarith)
  rw [show v/(u+r) - v/u = -(v*r)/(u*(u+r)) by field_simp; ring,
    norm_div, norm_neg, norm_mul, Real.norm_eq_abs r, abs_of_nonneg hr,
    Real.norm_eq_abs (u*(u+r)), abs_of_nonneg (zero_le_one.trans hden)]
  exact div_le_self (by positivity) hden

private theorem slice_translate_bound {F : ℝ → ℝ} {a b r C : ℝ} (hab : a ≤ b)
    (hr : 0 ≤ r) (hf : IntervalIntegrable F volume a b)
    (hf' : IntervalIntegrable F volume (a+r) (b+r))
    (hf'' : IntervalIntegrable F volume a (a+r))
    (hb : ∀ u, a ≤ u → ‖F u‖ ≤ C) :
    ‖(∫ u in a..b, F u) - ∫ u in a..b, F (u+r)‖ ≤ C*r + C*r := by
  rw [intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm hf hf' hf'']
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hx : a ≤ a+r := by linarith
    simpa only [add_sub_cancel_left, abs_of_nonneg hr] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=a+r)
        (f:=F) (C:=C) (fun u hu => hb u (by rw [Set.uIoc_of_le hx] at hu; exact hu.1.le)))
  · have hx : b ≤ b+r := by linarith
    simpa only [add_sub_cancel_left, abs_of_nonneg hr] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=b) (b:=b+r)
        (f:=F) (C:=C) (fun u hu => hb u (by
          rw [Set.uIoc_of_le hx] at hu
          exact hab.trans hu.1.le)))

private theorem sliceConv_add (h : sliceBands lo hi) (i j : ι) (L : List ι)
    (x r : ℝ) (hr : 0 ≤ r) :
    ‖sliceConv lo hi (i::j::L) (x+r) - sliceConv lo hi (i::j::L) x‖ ≤
      2002 * (2000:ℝ)^(j::L).length * r := by
  let a : ℝ := lo i
  let b : ℝ := hi i
  let C := (2000:ℝ)^(j::L).length
  let F (u : ℝ) := sliceConv lo hi (j::L) (x+r-u) / u
  let G (u : ℝ) := sliceConv lo hi (j::L) (x-u) / u
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (h i).1
  have hb : b ≤ 2000 := by unfold b; exact_mod_cast (h i).2.2
  have hab : a ≤ b := Nat.cast_le.mpr (h i).2.1
  have hf : IntervalIntegrable F volume a b := sliceConv_int h _ _ _ _ ha hab
  have hf' : IntervalIntegrable F volume (a+r) (b+r) :=
    sliceConv_int h _ _ _ _ (by linarith) (by linarith)
  have hf'' : IntervalIntegrable F volume a (a+r) :=
    sliceConv_int h _ _ _ _ ha (by linarith)
  have hg : IntervalIntegrable G volume a b := sliceConv_int h _ _ _ _ ha hab
  have hF (u : ℝ) (hu : a ≤ u) : ‖F u‖ ≤ C := by
    unfold F
    rw [norm_div, Real.norm_eq_abs u, abs_of_nonneg (by linarith : 0 ≤ u)]
    exact (div_le_self (norm_nonneg _) (ha.trans hu)).trans (sliceConv_bound h _ _)
  have hsub : ‖(∫ u in a..b, F (u+r)) - ∫ u in a..b, G u‖ ≤ C*r*2000 := by
    have hf0 : IntervalIntegrable (fun u => F (u+r)) volume a b := by
      simpa only [add_sub_cancel_right] using hf'.comp_add_right r
    rw [← intervalIntegral.integral_sub hf0 hg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*r) ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by unfold C; positivity))
    · intro u hu
      rw [Set.uIoc_of_le hab] at hu
      unfold F G
      rw [show x+r-(u+r) = x-u by ring]
      exact (slice_div_diff _ _ _ (ha.trans hu.1.le) hr).trans
        (mul_le_mul_of_nonneg_right (sliceConv_bound h _ _) hr)
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith
  change ‖(∫ u in a..b, F u) - ∫ u in a..b, G u‖ ≤ 2002 * C * r
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ u in a..b, F (u+r)) _).trans ?_
  exact (add_le_add (slice_translate_bound hab hr hf hf' hf'' hF) hsub).trans_eq (by ring)

/-- All convolutions with at least two coordinates are globally Lipschitz. -/
theorem sliceConv_lipschitz (h : sliceBands lo hi) (i j : ι) (L : List ι) (x y : ℝ) :
    |sliceConv lo hi (i::j::L) x - sliceConv lo hi (i::j::L) y| ≤
      2002 * (2000:ℝ)^(j::L).length * |x-y| := by
  rcases le_total y x with he | he
  · simpa only [Real.norm_eq_abs, add_sub_cancel, add_sub_cancel_left,
      abs_of_nonneg (sub_nonneg.mpr he)] using
      sliceConv_add h i j L y (x-y) (sub_nonneg.mpr he)
  · rw [abs_sub_comm, abs_sub_comm x]
    simpa only [Real.norm_eq_abs, add_sub_cancel, add_sub_cancel_left,
      abs_of_nonneg (sub_nonneg.mpr he)] using
      sliceConv_add h i j L x (y-x) (sub_nonneg.mpr he)

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

variable {a b c : ℕ}

/-- Continue the last interval past 1000 so a single prime contributes on
both sides of N. The density up to and including 1000 is unchanged. -/
def sliceWide : Slots a b c → ℕ :=
  Sum.elim (fun _ => 137) (Sum.elim (fun _ => 274) (fun _ => 2000))

theorem sliceBands_wide (a b c : ℕ) :
    sliceBands (sliceLo : Slots a b c → ℕ) sliceWide := by
  rintro (i | (i | i)) <;> simp [sliceLo, sliceWide]

theorem sliceConv_wide (L : List (Slots a b c)) {x : ℝ} (hx : x ≤ 1000) :
    sliceConv sliceLo sliceWide L x = sliceConv sliceLo sliceHi L x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    cases L with
    | nil =>
      rw [sliceConv, sliceConv]
      rcases i with i | i | i
      · rfl
      · rfl
      · have h : x ≤ 2000 := by linarith
        norm_num [sliceHi, sliceWide, hx, h]
    | cons j L =>
      have h := sliceBands_wide a b c
      have ha : (1:ℝ) ≤ sliceLo i := by exact_mod_cast (h i).1
      have hb : (sliceLo i:ℝ) ≤ sliceHi i := Nat.cast_le.mpr ((sliceBands_slots a b c) i).2.1
      have hc : (sliceHi i:ℝ) ≤ sliceWide i := by
        rcases i with i | i | i <;> norm_num [sliceHi, sliceWide]
      let F (u : ℝ) := sliceConv sliceLo sliceWide (j::L) (x-u) / u
      have he : (∫ u in (sliceHi i:ℝ)..(sliceWide i:ℝ), F u) = 0 := by
        refine (intervalIntegral.integral_congr_Ioo_of_le hc
          (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
        intro u hu
        have ht : x ≤ u := by
          rcases i with i | i | i <;> norm_num [sliceHi, sliceWide] at hu
          linarith [hu.1,hu.2]
        exact (congrArg (· / u) (sliceConv_left h (j::L) (sub_nonpos.mpr ht))).trans (zero_div _)
      rw [sliceConv, sliceConv, ← intervalIntegral.integral_add_adjacent_intervals
        (sliceConv_int h (j::L) x _ _ ha hb) (sliceConv_int h (j::L) x _ _ (ha.trans hb) hc)]
      unfold F at he
      rw [he, add_zero]
      refine intervalIntegral.integral_congr_Ioo_of_le hb fun u hu => ?_
      exact congrArg (· / u) (ih (show x-u ≤ 1000 by linarith [hu.1]))

noncomputable def sliceDensity (a b c : ℕ) (z : ℝ) : ℝ :=
  1000 * sliceConv sliceLo sliceWide (univ : Finset (Slots a b c)).toList z /
    ((fac a:ℝ) * fac b * fac c)

theorem sliceDensity_eq (a b c : ℕ) : sliceDensity a b c 1000 = sliceLambda a b c := by
  rw [sliceDensity, sliceConv_wide _ le_rfl]
  rfl

theorem sliceDensity_nonneg (a b c : ℕ) (z : ℝ) : 0 ≤ sliceDensity a b c z :=
  div_nonneg (mul_nonneg (by norm_num) (sliceConv_nonneg (sliceBands_wide a b c) _ _))
    (by positivity)

theorem slice_fac_one (n : ℕ) : 1 ≤ (fac n : ℝ) := by
  induction n with
  | zero => norm_num [fac]
  | succ n ih =>
    rw [fac, Nat.cast_mul]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n) ih

private theorem slice_recip {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |1/x - 1/y| ≤ |x-y| := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  rw [show 1/x - 1/y = (y-x)/(x*y) by field_simp, abs_div,
    abs_sub_comm y, abs_of_pos (mul_pos hx' hy')]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)

private theorem sliceWide_lipschitz (L : List (Slots a b c)) (hl : L.length ≤ 10)
    {x y : ℝ} (hx : x ∈ Set.Icc (750:ℝ) 1250) (hy : y ∈ Set.Icc (750:ℝ) 1250) :
    |sliceConv sliceLo sliceWide L x - sliceConv sliceLo sliceWide L y| ≤
      2002 * (2000:ℝ)^10 * |x-y| := by
  match L with
  | [] => simp [sliceConv]
  | [i] =>
    have hlo (z : ℝ) (hz : z ∈ Set.Icc (750:ℝ) 1250) : (sliceLo i:ℝ) < z := by
      rcases i with i | i | i <;> norm_num [sliceLo] <;> linarith [hz.1]
    have he : x ≤ (sliceWide i:ℝ) ↔ y ≤ (sliceWide i:ℝ) := by
      rcases i with i | i | i <;> norm_num [sliceWide] <;>
        constructor <;> intro <;> linarith [hx.1,hx.2,hy.1,hy.2]
    simp only [sliceConv, hlo x hx, hlo y hy, true_and, he]
    split
    · exact (slice_recip (by linarith [hx.1]) (by linarith [hy.1])).trans
        (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    · rw [sub_self, abs_zero]; positivity
  | i::j::L =>
    refine (sliceConv_lipschitz (sliceBands_wide a b c) i j L x y).trans ?_
    have hm : (j::L).length ≤ 10 := (Nat.le_succ _).trans hl
    gcongr
    norm_num

noncomputable def sliceLip : ℝ := 1000 * (2002 * (2000:ℝ)^10)

theorem sliceLip_pos : 0 < sliceLip := by unfold sliceLip; positivity

theorem sliceDensity_lipschitz (h : a+b+c ≤ 10) {x y : ℝ}
    (hx : x ∈ Set.Icc (750:ℝ) 1250) (hy : y ∈ Set.Icc (750:ℝ) 1250) :
    |sliceDensity a b c x - sliceDensity a b c y| ≤ sliceLip * |x-y| := by
  have hd := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (slice_fac_one a) (slice_fac_one b)) (slice_fac_one c)
  have hl := sliceWide_lipschitz (univ : Finset (Slots a b c)).toList
    (by simpa only [length_toList, card_univ, slice_slot_card] using h) hx hy
  rw [sliceDensity, sliceDensity, ← sub_div, ← mul_sub, abs_div,
    abs_of_nonneg (zero_le_one.trans hd)]
  refine (div_le_self (abs_nonneg _) hd).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000), sliceLip, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

end BilateralAnchor.Cost

open Filter Topology

namespace BilateralAnchor.Cost

variable {a b c : ℕ} {N x y : ℝ}

/-- Normalized density in the original product variable. -/
noncomputable def sliceNorm (a b c : ℕ) (N x : ℝ) : ℝ :=
  sliceDensity a b c (1000 * Real.log x / Real.log N)

theorem sliceNorm_nonneg (a b c : ℕ) (N x : ℝ) : 0 ≤ sliceNorm a b c N x :=
  sliceDensity_nonneg _ _ _ _

theorem slice_log_pos (h : 4 * Real.log 8 ≤ Real.log N) : 0 < Real.log N :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num))) h

theorem slice_log_bound (hN : 0 < N) (h : 4 * Real.log 8 ≤ Real.log N)
    (hx : x ∈ Set.Icc (N/8) (2*N)) :
    |1000 * Real.log x / Real.log N - 1000| ≤ 1000 * Real.log 8 / Real.log N := by
  have hn := slice_log_pos h
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have he : |Real.log x - Real.log N| ≤ Real.log 8 := by
    rw [← Real.log_div hp.ne' hN.ne', abs_le, ← Real.log_inv]
    constructor
    · apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hN]
      linarith [hx.1]
    · apply Real.log_le_log (div_pos hp hN)
      rw [div_le_iff₀ hN]
      linarith [hx.2]
  rw [show 1000 * Real.log x / Real.log N - 1000 =
      1000 * (Real.log x - Real.log N) / Real.log N by field_simp,
    abs_div, abs_mul, abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hn.le

theorem slice_log_mem (hN : 0 < N) (h : 4 * Real.log 8 ≤ Real.log N)
    (hx : x ∈ Set.Icc (N/8) (2*N)) :
    1000 * Real.log x / Real.log N ∈ Set.Icc (750:ℝ) 1250 := by
  have hu : 1000 * Real.log 8 / Real.log N ≤ 250 := by
    rw [div_le_iff₀ (slice_log_pos h)]
    linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((slice_log_bound hN h hx).trans hu)
  constructor <;> linarith

/-- The error is uniform over the entire enlarged dyadic window. -/
theorem sliceNorm_bound (hj : a+b+c ≤ 10) (hN : 0 < N)
    (h : 4 * Real.log 8 ≤ Real.log N) (hx : x ∈ Set.Icc (N/8) (2*N)) :
    |sliceNorm a b c N x - sliceLambda a b c| ≤
      (sliceLip * (1000 * Real.log 8)) / Real.log N := by
  rw [sliceNorm, ← sliceDensity_eq, mul_div_assoc sliceLip]
  exact (sliceDensity_lipschitz hj (slice_log_mem hN h hx)
    (by norm_num : (1000:ℝ) ∈ Set.Icc (750:ℝ) 1250)).trans
      (mul_le_mul_of_nonneg_left (slice_log_bound hN h hx) sliceLip_pos.le)

private theorem slice_log_sub (hN : 0 < N) (hx : N/8 ≤ x) (hy : N/8 ≤ y) :
    Real.log x - Real.log y ≤ 8 * |x-y| / N := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hq : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [← Real.log_div hp.ne' hq.ne']
  calc
    _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
    _ = (x-y)/y := by rw [sub_div, div_self hq.ne']
    _ ≤ |x-y|/y := div_le_div_of_nonneg_right (le_abs_self _) hq.le
    _ ≤ |x-y|/(N/8) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hy
    _ = _ := by ring

/-- Variation on subintervals is small even before averaging. -/
theorem sliceNorm_lipschitz (hj : a+b+c ≤ 10) (hN : 0 < N)
    (h : 4 * Real.log 8 ≤ Real.log N)
    (hx : x ∈ Set.Icc (N/8) (2*N)) (hy : y ∈ Set.Icc (N/8) (2*N)) :
    |sliceNorm a b c N x - sliceNorm a b c N y| ≤
      (8000 * sliceLip / (N * Real.log N)) * |x-y| := by
  have hn := slice_log_pos h
  have hb : |Real.log x - Real.log y| ≤ 8 * |x-y| / N := by
    rw [abs_le]
    have hr := slice_log_sub hN hy.1 hx.1
    rw [abs_sub_comm y] at hr
    exact ⟨by linarith, slice_log_sub hN hx.1 hy.1⟩
  refine (sliceDensity_lipschitz hj (slice_log_mem hN h hx) (slice_log_mem hN h hy)).trans ?_
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hn,
    abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  calc
    _ ≤ sliceLip * (1000 * (8 * |x-y| / N) / Real.log N) := by
      have hs := sliceLip_pos
      gcongr
    _ = _ := by ring

theorem sliceNorm_tendsto (hj : a+b+c ≤ 10) {N x : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hx : ∀ᶠ k in atTop, x k ∈ Set.Icc (N k/8) (2*N k)) :
    Tendsto (fun k => sliceNorm a b c (N k) (x k)) atTop (𝓝 (sliceLambda a b c)) := by
  have ht := Real.tendsto_log_atTop.comp hN
  have hu := tendsto_const_nhds (x:=sliceLip * (1000 * Real.log 8)) |>.div_atTop ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (4 * Real.log 8)), hx,
    hu.eventually (gt_mem_nhds hε)] with k hk hl hm he
  rw [Real.dist_eq]
  exact (sliceNorm_bound hj hk hl hm).trans_lt he

end BilateralAnchor.Cost

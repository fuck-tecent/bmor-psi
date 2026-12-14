import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealAll
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealGrid
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsToll
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsChoices

section PsIdealCostScope

/-
Apache-2.0. Adapted from WuIdealAll.lean, Goldbach-Proofs contributors,
tazocin, revision 179912877bbcea1146409ff2eb00f3fa9d2e7521.
The Suzuki layers there credit subfish-zhou/goldbach-lean and Nous Research.
The endpoint ratios here come from the level 5/8 and the marks 17/100, 1/4,
all scaled by ξ. Both variable changes cancel that scale.
-/

noncomputable section
namespace PS
open WuChen.Ideal WuChen.Ideal.Bounds

private theorem ideal_upper :
    (∫ t in (2 : ℝ)..(D / b - 1), Real.log (t-1) / t) ≤ 781/10000 := by
  have hi := rate_integral (a := 2) (b := 91/34) (c := 1) (k := 0)
    (by norm_num) (by norm_num) (by norm_num) (by intros; norm_num)
  have he : (∫ t in (2 : ℝ)..(D / b - 1), Real.log (t-1) / t) =
      ∫ w in (0 : ℝ)..(23/91), lr w / (1-w) := by
    norm_num [rate] at hi
    norm_num [D, b]
    exact hi
  have hu := int_upper (a := 0) (b := 23/91) (v := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := lr_le_poly_tail (w := 23/159) (by norm_num) (by norm_num)
  rw [lr_eq (by norm_num) (by norm_num),
    show ((1 + 23/159) / (1 - 23/159) : ℝ) = (1-0)/(1-23/91) by norm_num] at hl
  have h := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ poly 1 + 1/100000 from add_nonneg (poly_nonneg zero_le_one) (by norm_num))
  rw [he]
  exact hu.trans ((add_le_add_left (sub_le_sub_right h (corr 1 (23/91))) (corr 1 0)).trans
    (by norm_num [poly, corr]))

private theorem ideal_lower :
    (212/1000 : ℝ) ≤ ∫ t in (D-a)..(D-b), rate b (1/D) t := by
  have hi := rate_integral (a := D-a) (b := D-b) (c := b) (k := 1/D)
    (by norm_num [b]) (by norm_num [D, a, b]) (by norm_num [D, a, b])
    (fun t ht => by unfold D b at *; linarith [ht.2])
  have he : (∫ t in (D-a)..(D-b), rate b (1/D) t) =
      ∫ w in (7/75 : ℝ)..(23/91), lr w / (57/125-w) := by
    rw [hi]
    norm_num [D, a, b]
  have hu := int_lower (a := 7/75) (b := 23/91) (v := 57/125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := poly_le_lr (w := 20/71) (by norm_num) (by norm_num)
  rw [lr_eq (by norm_num) (by norm_num),
    show ((1 + 20/71) / (1 - 20/71) : ℝ) = (57/125-7/75)/(57/125-23/91) by norm_num] at hl
  have h := mul_le_mul_of_nonneg_left hl
    (poly_nonneg (by norm_num : (0:ℝ) ≤ 57/125))
  rw [he]
  exact le_trans (by norm_num [poly, corr]) ((add_le_add_left
    (sub_le_sub_right h (corr (57/125) (23/91))) (corr (57/125) (7/75))).trans hu)

private theorem ideal_transform :
    (∫ x in b..a, minus (D-x) b / x) =
      -(4/D) * (∫ t in (D-a)..(D-b), rate b (1/D) t) := by
  rw [← intervalIntegral.integral_comp_sub_left (a := b) (b := a) (rate b (1/D)) D,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num [a,b] : b ≤ a)]
  intro x hx
  dsimp only
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num [b]) hx.1
  have hy : 0 < D - x := sub_pos.mpr (hx.2.trans_lt (by norm_num [a,D]))
  have hD : 0 < D := by norm_num [D]
  have h₂ : 2*b ≤ D-x := by linarith [hx.2, show 2*b+a ≤ D by norm_num [a,b,D]]
  have h₄ : D-x ≤ 4*b := by linarith [hx.1, show D ≤ 5*b by norm_num [b,D]]
  rw [minus_first (by norm_num [b]) h₂ h₄,
    rate, show 1 - 1/D * (D-x) = x/D by field_simp; ring]
  field_simp

theorem ideal_cost :
    plus D b + (1/2) * (∫ x in b..a, minus (D-x) b / x) ≤
      2 * (3.2 + 0.249961 - 0.339195) / ξ := by
  rw [plus_second (by norm_num [b]) (by norm_num [D,b]) (by norm_num [D,b]),
    ideal_transform]
  have hu := ideal_upper
  have hl := ideal_lower
  unfold D ξ at *
  linarith only [hu, hl]

end PS
end

end PsIdealCostScope

section PsIdealGridScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, tazocin, WuIdealGrid.lean,
179912877bbcea1146409ff2eb00f3fa9d2e7521. Use the finer subsequence of the
mesh and the smaller positive lower endpoint for fixed even shifts.
The upper estimate for the limiting integral is supplied separately.
-/

noncomputable section
namespace PS
open Finset Filter WuChen.Mesh WuChen.Ideal MeasureTheory
open scoped Topology Interval

private theorem shift_h_pos : 0 < h := by norm_num [h]

private theorem shift_hb : h < b := by norm_num [h,b]

private theorem shift_ba : b < a := by norm_num [b,a]

private theorem shift_a_one : a < 1 := by norm_num [a]

theorem grid_weight_cap {n : ℕ} {l u : ℝ} (he : Edge (ix n) l)
    (hl : h ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    ∑ i ∈ cells (ix n) l u, wt (ix n) i ≤ 1/h := by
  have hl' := shift_h_pos.trans_le hl
  have h₁ := Real.log_le_sub_one_of_pos (div_pos (hl'.trans_le hlu) hl')
  have h₂ := div_le_div₀ zero_le_one hu shift_h_pos hl
  exact (grid_weight_le he hl' hlu hu).trans (by linarith only [h₁, h₂])


private theorem int_div {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc l u)) :
    IntervalIntegrable (fun t => f t/t) volume l u := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hlu]
  exact hf.div continuousOn_id fun _ ht => (hl.trans_le ht.1).ne'

private theorem cell_error {n i : ℕ} {f : ℝ → ℝ} {y e : ℝ}
    (hl : h ≤ bot (ix n) i) (he : 0 ≤ e)
    (hc : ContinuousOn f (Set.Icc (bot (ix n) i) (top (ix n) i)))
    (ho : ∀ x ∈ Set.Icc (bot (ix n) i) (top (ix n) i), |y-f x| ≤ e) :
    |wt (ix n) i * y - ∫ x in bot (ix n) i..top (ix n) i, f x / x| ≤
      e/h * (top (ix n) i - bot (ix n) i) := by
  have hl' := shift_h_pos.trans_le hl
  have hlu := bot_lt (ix n) i
  have hw : wt (ix n) i * y = ∫ x in bot (ix n) i..top (ix n) i, y/x := by
    rw [wt, ← Real.log_div (hl'.trans hlu).ne' hl'.ne', mul_comm,
      ← integral_one_div_of_pos hl' (hl'.trans hlu), ← intervalIntegral.integral_const_mul]
    simp only [mul_one_div]
  rw [hw, ← intervalIntegral.integral_sub (int_div (f := fun _ => y) hl' hlu.le continuousOn_const)
    (int_div hl' hlu.le hc), ← Real.norm_eq_abs]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := bot (ix n) i) (b := top (ix n) i) (C := e/h) (f := fun x => y/x - f x/x)
  rw [abs_of_nonneg (sub_nonneg.mpr hlu.le)] at hi
  apply hi
  rw [Set.uIoc_of_le hlu.le]
  intro x hx
  have hx' := hl'.trans hx.1
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hx']
  exact div_le_div₀ he (ho _ ⟨hx.1.le, hx.2⟩) shift_h_pos (hl.trans hx.1.le)

private theorem grid_error {n : ℕ} {l u e C : ℝ} (hedge : Edge (ix n) l)
    (hl : h ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) (he : 0 ≤ e) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (y : ℕ → ℝ) (hc : ContinuousOn f (Set.Icc l u))
    (hb : ∀ t ∈ Set.Icc l u, |f t| ≤ C)
    (ho : ∀ i ∈ cells (ix n) l u, ∀ x ∈ Set.Icc (bot (ix n) i) (top (ix n) i), |y i - f x| ≤ e) :
    |(∑ i ∈ cells (ix n) l u, wt (ix n) i * y i) - ∫ t in l..u, f t / t| ≤
      e/h + C/h * step (ix n) := by
  have hl' := shift_h_pos.trans_le hl
  obtain ⟨v, hv, hv', hgap, ht⟩ := grid_tel hedge hl'.le hlu hu
  let F := fun x => ∫ t in l..x, f t / t
  have intra : ∀ x z : ℝ, l ≤ x → x ≤ z → z ≤ u →
      IntervalIntegrable (fun t => f t / t) volume x z :=
    fun x z hx hxz hz => int_div (hl'.trans_le hx) hxz (hc.mono (Set.Icc_subset_Icc hx hz))
  have diff (x z : ℝ) (hx : l ≤ x) (hxz : x ≤ z) (hz : z ≤ u) :
      F z - F x = ∫ t in x..z, f t / t := by
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intra l x le_rfl hx (hxz.trans hz)) (intra x z hx hxz hz)]
    ring
  have hleft : |(∑ i ∈ cells (ix n) l u, wt (ix n) i * y i) - F v| ≤ e/h := by
    have htel := ht F
    rw [show F l = 0 by simp [F], sub_zero] at htel
    rw [← htel, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ cells (ix n) l u, e/h * (top (ix n) i - bot (ix n) i) := by
        apply sum_le_sum
        intro i hi
        have h₁ := bot_ge hedge hi
        have h₂ := (mem_cells.mp hi).2.2.2
        rw [diff _ _ h₁ (bot_lt (ix n) i).le h₂]
        exact cell_error (hl.trans h₁) he (hc.mono (Set.Icc_subset_Icc h₁ h₂)) (ho i hi)
      _ = e/h * (v - l) := by
        rw [← mul_sum]
        exact congrArg (fun z => e/h*z) (ht id)
      _ ≤ _ := mul_le_of_le_one_right (div_nonneg he shift_h_pos.le) (by linarith)
  have hright : |F v - F u| ≤ C/h * step (ix n) := by
    rw [abs_sub_comm, diff v u hv hv' le_rfl, ← Real.norm_eq_abs]
    have htail := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := v) (b := u) (C := C/h) (f := fun t => f t / t)
    rw [abs_of_nonneg (sub_nonneg.mpr hv')] at htail
    apply le_trans _ (mul_le_mul_of_nonneg_left hgap (div_nonneg hC shift_h_pos.le))
    apply htail
    rw [Set.uIoc_of_le hv']
    intro t ht'
    have hlt := hv.trans ht'.1.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hl'.trans_le hlt)]
    exact div_le_div₀ hC (hb _ ⟨hlt, ht'.2⟩) shift_h_pos (hl.trans hlt)
  exact (abs_sub_le _ (F v) (F u)).trans (add_le_add hleft hright)


private theorem shift_grid_uniform {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε)
    {K : Set (X × ℝ × ℝ)} (hK : IsCompact K) (f : X → ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun p : X × ℝ × ℝ => f p.1 p.2.1 p.2.2) K) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : X, ∀ l u : ℝ, Edge (ix n) l → h ≤ l → l ≤ u → u ≤ 1 →
      (∀ t ∈ Set.Icc l u, ∀ y ∈ Set.Icc l t, (θ,t,y) ∈ K) →
      |(∑ i ∈ cells (ix n) l u, wt (ix n) i * f θ (top (ix n) i) (bot (ix n) i)) -
        (∫ t in l..u, f θ t t / t)| ≤ ε := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  let e := ε * h / 2
  have he : 0 < e := div_pos (mul_pos hε shift_h_pos) (by norm_num)
  obtain ⟨ρ, hρ, hcont⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hc) e he
  have hstep0 : Tendsto (fun n => step (ix n)) atTop (𝓝 0) := step_zero.comp ix_tendsto
  have htend : Tendsto (fun n => |C|/h * step (ix n)) atTop (𝓝 0) := by
    simpa using hstep0.const_mul (|C|/h)
  filter_upwards [hstep0.eventually_lt_const hρ, htend.eventually_lt_const (half_pos hε)]
    with n hstep htail θ l u hedge hl hlu hu hseg
  have hf : ContinuousOn (fun t => f θ t t) (Set.Icc l u) :=
    hc.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_id))
      fun t ht => hseg t ht t ⟨ht.1, le_rfl⟩
  have hbound : ∀ t ∈ Set.Icc l u, |f θ t t| ≤ |C| := by
    intro t ht
    rw [← Real.norm_eq_abs]
    exact (hC (θ,t,t) (hseg t ht t ⟨ht.1, le_rfl⟩)).trans (le_abs_self _)
  have hosc : ∀ i ∈ cells (ix n) l u, ∀ x ∈ Set.Icc (bot (ix n) i) (top (ix n) i),
      |f θ (top (ix n) i) (bot (ix n) i) - f θ x x| ≤ e := by
    intro i hi x hx
    obtain ⟨hlow, hupp⟩ := (mem_cells.mp hi).2.2
    have hbot := bot_ge hedge hi
    have h₁ := hseg (top (ix n) i) ⟨hlow.le, hupp⟩ (bot (ix n) i) ⟨hbot, (bot_lt _ _).le⟩
    have h₂ := hseg x ⟨hbot.trans hx.1, hx.2.trans hupp⟩ x ⟨hbot.trans hx.1, le_rfl⟩
    rw [← Real.dist_eq]
    apply hcont _ h₁ _ h₂
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff]
    have hg : top (ix n) i - bot (ix n) i = step (ix n) := by unfold bot; ring
    refine ⟨hρ.le, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith only [hg, hstep, hρ, hx.1, hx.2]
  apply (grid_error hedge hl hlu hu he.le (abs_nonneg C)
    (fun t => f θ t t) (fun i => f θ (top (ix n) i) (bot (ix n) i)) hf hbound hosc).trans
  have heq : e/h = ε/2 := by unfold e; field_simp [shift_h_pos.ne']
  linarith only [htail, heq]

private def strip (d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0,h,h) (1,1,1) ∩
    {p | p.2.2 ≤ p.2.1} ∩ {p | d * p.2.1 ≤ p.1}

private theorem strip_compact (d : ℝ) : IsCompact (strip d) := by
  unfold strip
  refine (isCompact_Icc.inter_right ?_).inter_right ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

private theorem strip_mem {d R t y : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hy : h ≤ y) (hyt : y ≤ t) (ht : t ≤ 1) (hd : d*t ≤ R) :
    (R,t,y) ∈ strip d :=
  ⟨⟨⟨⟨hR, hy.trans hyt, hy⟩, hR', ht, hyt.trans ht⟩, hyt⟩, hd⟩

private theorem strip_info {d : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ strip d) :
    0 < p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ d*p.2.1 ≤ p.1 :=
  ⟨shift_h_pos.trans_le hp.1.1.1.2.2, hp.1.2, hp.2⟩

theorem plus_step_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R z : ℝ, 3*h ≤ R → R ≤ 1 → h ≤ z → z ≤ 1 →
      |plus R h + (∑ i ∈ cells (ix n) h (min z (R/3)), wt (ix n) i *
        minus (R - top (ix n) i) (bot (ix n) i)) - plus R z| ≤ ε := by
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => minus (p.1 - p.2.1) p.2.2) (strip 3) := by
    refine minus_continuousOn (R := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1)
      (z := fun p => p.2.2) (by fun_prop) (by fun_prop) ?_ ?_
    · exact fun _ hp => (strip_info hp).1
    intro p hp
    obtain ⟨_, hy, hd⟩ := strip_info hp
    linarith only [hy, hd]
  filter_upwards [shift_grid_uniform hε (strip_compact 3) (fun R t y => minus (R-t) y) hc]
    with n hn R z h₁ h₂ h₃ h₄
  have hlo : h ≤ min z (R/3) := le_min h₃ (by linarith)
  have hup : min z (R/3) ≤ 1 := (min_le_left _ _).trans h₄
  rw [plus_step shift_h_pos hlo, add_sub_add_left_eq_sub]
  apply hn R h _ (PS.edge_h n) le_rfl hlo hup
  intro t ht y hy
  exact strip_mem (by linarith [shift_h_pos]) h₂ hy.1 hy.2 (ht.2.trans hup)
    (by linarith only [ht.2, min_le_right z (R/3)])

theorem minus_step_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R z : ℝ, 2*z ≤ R → R ≤ 1 → h ≤ z → z ≤ 1 →
      |minus R h + (∑ i ∈ cells (ix n) h z, wt (ix n) i *
        plus (R - top (ix n) i) (bot (ix n) i)) - minus R z| ≤ ε := by
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => plus (p.1 - p.2.1) p.2.2) (strip 2) := by
    refine plus_continuousOn (R := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1)
      (z := fun p => p.2.2) (by fun_prop) (by fun_prop) ?_ ?_
    · intro p hp
      obtain ⟨hz, hy, hd⟩ := strip_info hp
      linarith only [hz, hy, hd]
    exact fun _ hp => (strip_info hp).1
  filter_upwards [shift_grid_uniform hε (strip_compact 2) (fun R t y => plus (R-t) y) hc]
    with n hn R z h₁ h₂ h₃ h₄
  rw [minus_step shift_h_pos h₃ h₁, add_sub_add_left_eq_sub]
  apply hn R h _ (PS.edge_h n) le_rfl h₃ h₄
  intro t ht y hy
  exact strip_mem (by linarith [shift_h_pos]) h₂ hy.1 hy.2 (ht.2.trans h₄)
    (by linarith only [ht.2, h₁])

theorem main_grid_bound
    (hcost : plus D b + (1/2) * (∫ x in b..a, minus (D-x) b / x) ≤
      2 * (3.2 + 0.249961 - 0.339195) / ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, plus D b +
      (1/2) * (∑ i ∈ cells (ix n) b a, wt (ix n) i * minus (D - top (ix n) i) b) ≤
        2 * (3.2 + 0.249961 - 0.339195) / ξ + ε := by
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc (D,b,b) (D,a,a)
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => minus (D-p.2.1) b) K := by
    refine minus_continuousOn (R := fun p : ℝ × ℝ × ℝ => D - p.2.1)
      (z := fun _ => b) (by fun_prop) continuousOn_const ?_ ?_
    · exact fun _ _ => shift_h_pos.trans shift_hb
    intro p hp
    have ht : p.2.1 ≤ a := hp.2.2.1
    unfold D b
    unfold a at ht
    linarith only [ht]
  filter_upwards [shift_grid_uniform hε (show IsCompact K from isCompact_Icc)
    (fun _ t _ => minus (D-t) b) hc] with n hn
  have hsum := hn D b a (PS.edge_b n) shift_hb.le shift_ba.le shift_a_one.le (fun t ht y hy =>
    ⟨⟨le_rfl, ht.1, hy.1⟩, le_rfl, ht.2, hy.2.trans ht.2⟩)
  linarith only [hcost, (abs_le.mp hsum).2, hε]

end PS
end

end PsIdealGridScope

section PsFirstGridScope

/-!
SPDX-License-Identifier: Apache-2.0

The first split adapts the root estimate of Goldbach-Proofs contributors,
tazocin, WuIdealAccount.lean, 179912877bbcea1146409ff2eb00f3fa9d2e7521.
We use the shifted mesh, its new endpoint integral estimate, and a second
uniform grid estimate before applying the bounds on the marked branches.
-/

noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh
open WuChen.Ideal (plus minus)

private theorem first_split (n : ℕ) :
    (∑ i ∈ cells (ix n) h a, rho (top (ix n) i) * wt (ix n) i *
      minus (D-top (ix n) i) (nextZ n i)) =
    (∑ i ∈ cells (ix n) h b, wt (ix n) i * minus (D-top (ix n) i) (bot (ix n) i)) +
    (1/2) * (∑ i ∈ cells (ix n) b a, wt (ix n) i * minus (D-top (ix n) i) b) := by
  have hd : Disjoint (cells (ix n) h b) (cells (ix n) b a) :=
    disjoint_left.mpr fun _ hi hj =>
      (mem_cells.mp hj).2.2.1.not_ge (mem_cells.mp hi).2.2.2
  have hu : cells (ix n) h a = cells (ix n) h b ∪ cells (ix n) b a := by
    ext i
    rw [mem_union, mem_cells, mem_cells, mem_cells]
    have h₁ : h < b := by norm_num [h,b]
    have h₂ : b < a := by norm_num [a,b]
    grind
  rw [hu, sum_union hd, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    have ht := (mem_cells.mp hi).2.2.2
    rw [rho, ite_eq_left ht, one_mul, nextZ, min_eq_right ((bot_lt _ _).le.trans ht)]
  · intro i hi
    rw [rho, ite_eq_right (mem_cells.mp hi).2.2.1.not_ge, nextZ,
      min_eq_left (bot_ge (PS.edge_b n) hi), mul_assoc]

private theorem first_base {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, plus D h +
      (∑ i ∈ cells (ix n) h a, rho (top (ix n) i) * wt (ix n) i *
        minus (D-top (ix n) i) (nextZ n i)) ≤
      2 * (3.2 + 0.249961 - 0.339195) / ξ + ε := by
  filter_upwards [PS.plus_step_grid (half_pos he), PS.main_grid_bound PS.ideal_cost (half_pos he)]
    with n hp hm
  have hs := hp D b (by norm_num [D,h]) (by norm_num [D])
    (by norm_num [h,b]) (by norm_num [b])
  rw [min_eq_left (by norm_num [D,b] : b ≤ D/3)] at hs
  rw [first_split]
  linarith only [(abs_le.mp hs).2, hm]

theorem first_grid {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ideal true D h +
      (∑ i ∈ cells (ix n) h a, rho (top (ix n) i) * wt (ix n) i *
        (ideal false (D-top (ix n) i) h +
          ∑ j ∈ cells (ix n) h (nextZ n i), wt (ix n) j *
            ideal true (D-top (ix n) i-top (ix n) j) (bot (ix n) j))) ≤
      2 * (3.2 + 0.249961 - 0.339195) / ξ + ε := by
  have hh : 0 < h := by norm_num [h]
  have hd := mul_pos hh (half_pos he)
  filter_upwards [first_base (half_pos he), PS.minus_step_grid hd] with n hbase hstep
  have hmass := PS.grid_weight_cap (PS.edge_h n) le_rfl
    (by norm_num [h,a] : h ≤ a) (by norm_num [a])
  have herr := mul_le_mul_of_nonneg_right hmass hd.le
  rw [← mul_assoc (1/h), div_mul_cancel₀ _ hh.ne', one_mul] at herr
  calc
    _ ≤ plus D h +
        ∑ i ∈ cells (ix n) h a, (rho (top (ix n) i) * wt (ix n) i *
          minus (D-top (ix n) i) (nextZ n i) + wt (ix n) i * (h * (ε/2))) := by
      refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
      obtain ⟨ht, ht'⟩ := (mem_cells.mp hi).2.2
      have hz : nextZ n i ≤ b := min_le_left _ _
      have hlo : h ≤ nextZ n i :=
        le_min (by norm_num [h,b]) (bot_ge (PS.edge_h n) hi)
      have hroom : 2 * nextZ n i ≤ D-top (ix n) i := by
        linarith only [ht', hz, show 2*b+a ≤ D by norm_num [a,b,D]]
      have hup : D-top (ix n) i ≤ 1 := by
        linarith only [ht, hh, show D ≤ 1 by norm_num [D]]
      have hs := hstep _ _ hroom hup hlo (hz.trans (by norm_num [b]))
      have hw := (wt_pos hh (PS.edge_h n) hi).le
      have hr : 0 ≤ rho (top (ix n) i) ∧ rho (top (ix n) i) ≤ 1 := by
        unfold rho
        split <;> norm_num
      refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (abs_le.mp hs).2)
        (mul_nonneg hr.1 hw)).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hw hr.2) hd.le)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← add_assoc]
      exact (add_le_add hbase herr).trans_eq (by ring)

end PS.DP
end

end PsFirstGridScope

section PsGroupScope

/-! The root groups use open lower and closed upper endpoints. -/
noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh
open scoped Topology

variable {ε : ℝ} {n i j X : ℕ}

theorem group_bounds (hi : i ∈ cells (ix n) h a) :
    (group n i:ℝ) < 50*(16*top (ix n) i/ξ) ∧ 50*(16*top (ix n) i/ξ) ≤ (group n i:ℝ)+1 := by
  have ht : 0 < top (ix n) i := lt_trans (by norm_num [h]) (mem_cells.mp hi).2.2.1
  have hξ : 0 < ξ := by norm_num [ξ]
  have hp : 0 < 50*(16*top (ix n) i/ξ) := by positivity
  have hk : 1 ≤ ⌈50*(16*top (ix n) i/ξ)⌉₊ := Nat.ceil_pos.mpr hp
  rw [group, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
  exact ⟨sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hp.le), Nat.le_ceil _⟩

theorem group_info (hi : i ∈ cells (ix n) h a) (hj : j ∈ cells (ix n) h (nextZ n i)) :
    j ∈ cells (ix n) h a ∧ group n j ≤ group n i ∧ group n i < 200 ∧ group n j < 136 := by
  obtain ⟨hj1,hj2,hj3,hj4⟩ := mem_cells.mp hj
  have hjb : top (ix n) j ≤ b := hj4.trans (min_le_left _ _)
  have hji : top (ix n) j ≤ top (ix n) i :=
    (hj4.trans (min_le_right _ _)).trans (bot_lt _ _).le
  have hia := (mem_cells.mp hi).2.2.2
  have hja := mem_cells.mpr ⟨hj1,hj2,hj3,hji.trans hia⟩
  refine ⟨hja, ?_, ?_, ?_⟩
  · apply Nat.sub_le_sub_right
    apply Nat.ceil_mono
    have hξ : 0 < ξ := by norm_num [ξ]
    gcongr
  · have hl := (group_bounds hi).1
    unfold a at hia
    unfold ξ at hl
    exact_mod_cast (show (group n i:ℝ) < 200 by linarith only [hl, hia])
  · have hl := (group_bounds hja).1
    unfold b at hjb
    unfold ξ at hl
    exact_mod_cast (show (group n j:ℝ) < 136 by linarith only [hl, hjb])

private theorem grp_span (hi : i ∈ grp n X) :
    (X:ℝ)*(ξ/800) ≤ top (ix n) i ∧ top (ix n) i ≤ ((X:ℝ)+1)*(ξ/800) := by
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  obtain ⟨hl,hu⟩ := group_bounds hi'
  rw [he] at hl hu
  unfold ξ at *
  constructor
  · linarith only [hl]
  · linarith only [hu]

private theorem grp_weight (hX : 1 ≤ X) (hi : i ∈ grp n X) :
    (X:ℝ)*wt (ix n) i ≤ step (ix n)*(1+step (ix n)/h)/(ξ/800) := by
  have hXp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hX)
  have hh : 0 < h := by norm_num [h]
  have hc : 0 < ξ/800 := by norm_num [ξ]
  have hbot := bot_ge (PS.edge_h n) (mem_filter.mp hi).1
  have hp := hh.trans_le hbot
  have hs := step_pos (ix n)
  have hbound : (X:ℝ)*(ξ/800) ≤ (1+step (ix n)/h)*bot (ix n) i := by
    have hd := mul_le_mul_of_nonneg_left hbot (div_pos hs hh).le
    rw [div_mul_cancel₀ _ hh.ne'] at hd
    have he : top (ix n) i = bot (ix n) i + step (ix n) := by rw [bot, sub_add_cancel]
    refine (grp_span hi).1.trans ?_
    rw [he, add_mul, one_mul]
    exact add_le_add le_rfl hd
  refine (mul_le_mul_of_nonneg_left (wt_le hp) hXp.le).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hp hc]
  linarith only [mul_le_mul_of_nonneg_left hbound hs.le]

theorem group_mass (X : ℕ) (hX : 1 ≤ X) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (X:ℝ) * (∑ i ∈ grp n X, wt (ix n) i) ≤ 1 + ε := by
  let c := ξ/800
  have hc : 0 < c := by norm_num [c, ξ]
  have hh : 0 < h := by norm_num [h]
  have h0 : Tendsto (fun n => step (ix n)) atTop (𝓝 0) := step_zero.comp ix_tendsto
  have ht : Tendsto (fun n => (c+step (ix n))*(1+step (ix n)/h)/c) atTop (𝓝 1) := by
    simpa only [add_zero, zero_div, mul_one, div_self hc.ne'] using
      ((h0.const_add c).mul ((h0.div_const h).const_add 1)).div_const c
  filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right 1 he)] with n hn
  have hs := step_pos (ix n)
  have hcard : ((grp n X).card:ℝ) * step (ix n) ≤ c + step (ix n) := by
    have hc' := card_top (m := ix n) (S := grp n X) (l := (X:ℝ)*c) (u := ((X:ℝ)+1)*c)
      (by linarith only [hc]) (fun _ hi => grp_span hi)
    rwa [show ((X:ℝ)+1)*c - X*c = c by ring] at hc'
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ grp n X, step (ix n)*(1+step (ix n)/h)/c :=
      sum_le_sum (fun _ hi => grp_weight hX hi)
    _ = ((grp n X).card:ℝ) * step (ix n) * (1+step (ix n)/h)/c := by
      rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (c+step (ix n))*(1+step (ix n)/h)/c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hc.le
    _ ≤ 1 + ε := hn.le

end PS.DP
end

end PsGroupScope

section PsStartCellScope

/-! Compare the two initial mesh cells with the table in normalized coordinates. -/
noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh

variable {t : Table} {n i j : ℕ} {x y : ℝ}

private theorem room_bound (hx : x ≤ a) (hy : y ≤ b) :
    1/5 ≤ D-x-y := by
  linarith only [hx, hy, show a+b+1/5 ≤ D by norm_num [a,b,D]]

theorem price_nonneg (hx : x ≤ a) (hy : y ≤ b) : 0 ≤ price t x y := by
  have hr := room_bound hx hy
  have hR : 0 < D-x-y := by linarith
  unfold price
  dsimp only
  refine mul_nonneg (by positivity) (div_nonneg ?_ (by norm_num))
  split
  · exact le_min (pot_nonneg _ _ _ _) (pot_nonneg _ _ _ _)
  · exact pot_nonneg _ _ _ _

private theorem price_le (hx : x ≤ a) (hy : y ≤ b) {z : ℝ}
    (hz : z = x ∨ (x ≤ 3*ξ/16 ∧ z = y)) :
    price t x y ≤ 4/(D-x-y) * (pot t true ((a-z)/(D-x-y)) ((D-x-y)/y) / 100000000) := by
  have hR : 0 < D-x-y := by linarith only [room_bound hx hy]
  unfold price
  dsimp only
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  rcases hz with rfl | ⟨hc,rfl⟩
  · split
    · exact min_le_left _ _
    · exact le_rfl
  · rw [ite_eq_left hc]
    exact min_le_right _ _

private theorem normalized_price (hx : x ≤ a) (hy : y ≤ b) {z : ℝ}
    (hz : z = 16*x/ξ ∨ (16*x/ξ ≤ 3 ∧ z = 16*y/ξ)) :
    let R := 10-16*x/ξ-16*y/ξ
    rho x * price t x y ≤ 2/ξ/100000000 *
      ((if 16*x/ξ ≤ 68/25 then (32:ℝ) else 16) * pot t true ((4-z)/R) (R/(16*y/ξ)) / R) := by
  intro R
  have hξ : 0 < ξ := by norm_num [ξ]
  have hR : R = 16*(D-x-y)/ξ := by unfold R; norm_num [D,ξ]; ring
  have hcut : 16*x/ξ ≤ 68/25 ↔ x ≤ b := by
    rw [div_le_iff₀ hξ]
    norm_num [b,ξ]
    constructor <;> intro h' <;> linarith
  have hc : (if 16*x/ξ ≤ 68/25 then (32:ℝ) else 16) = 32 * rho x := by
    simp only [hcut,rho]
    split <;> norm_num
  have hρ : 0 ≤ rho x := by unfold rho; split <;> norm_num
  obtain ⟨w,hw,rfl⟩ : ∃ w, (w=x ∨ (x ≤ 3*ξ/16 ∧ w=y)) ∧ z=16*w/ξ := by
    rcases hz with hzx | ⟨h₃,hzy⟩
    · exact ⟨x, Or.inl rfl, hzx⟩
    · exact ⟨y, Or.inr ⟨by linarith only [(div_le_iff₀ hξ).mp h₃], rfl⟩, hzy⟩
  have hθ : (4-16*w/ξ)/R = (a-w)/(D-x-y) := by
    rw [hR,show 4-16*w/ξ = 16*(a-w)/ξ by norm_num [a,ξ]; ring,
      div_div_div_cancel_right₀ hξ.ne',mul_div_mul_left _ _ (by norm_num)]
  have hv : R/(16*y/ξ) = (D-x-y)/y := by
    rw [hR,div_div_div_cancel_right₀ hξ.ne',mul_div_mul_left _ _ (by norm_num)]
  rw [hc,hθ,hv,hR]
  refine (mul_le_mul_of_nonneg_left (price_le (t:=t) hx hy hw) hρ).trans_eq ?_
  have hR' : 0 < D-x-y := by linarith only [room_bound hx hy]
  field_simp
  ring

private theorem cost_of_price (hi : i ∈ cells (ix n) h a)
    (hj : j ∈ cells (ix n) h (nextZ n i)) {c : ℝ}
    (hp : rho (top (ix n) i) * price t (top (ix n) i) (top (ix n) j) ≤ c) :
    startCost n t i j ≤ c * wt (ix n) i * wt (ix n) j := by
  have hh : 0 < h := by norm_num [h]
  have hwi := wt_pos hh (PS.edge_h n) hi
  have hwj := wt_pos hh (PS.edge_h n) hj
  unfold startCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hwi.le) hwj.le)
  exact le_of_eq (by ring)

theorem start_cell (ht : Checked t) (hi : i ∈ cells (ix n) h a)
    (hj : j ∈ cells (ix n) h (nextZ n i)) (hy : 1 ≤ group n j) :
    startCost n t i j ≤ (2/ξ/100000000) *
      (rootFee t (group n i) (group n j) : ℝ) *
      ((group n i:ℝ) * wt (ix n) i) * ((group n j:ℝ) * wt (ix n) j) := by
  obtain ⟨hj',hji,hX,hY⟩ := group_info hi hj
  obtain ⟨hxl,hxu⟩ := group_bounds hi
  obtain ⟨hyl,hyu⟩ := group_bounds hj'
  obtain ⟨z,hz,hcost⟩ := root_choice ht hy hY hji hX hxl hxu hyl hyu
  have hx := (mem_cells.mp hi).2.2.2
  have hyb : top (ix n) j ≤ b := (mem_cells.mp hj).2.2.2.trans (min_le_left _ _)
  have hp := (normalized_price (t:=t) hx hyb hz).trans
    (mul_le_mul_of_nonneg_left hcost (by norm_num [ξ] : 0 ≤ 2/ξ/100000000))
  refine (cost_of_price hi hj hp).trans_eq ?_
  ring

theorem start_small (ht : Checked t) (hi : i ∈ cells (ix n) h a)
    (hj : j ∈ cells (ix n) h (nextZ n i)) (hy : group n j = 0) :
    startCost n t i j ≤ (1/10^18:ℝ) * wt (ix n) i * wt (ix n) j := by
  let x := top (ix n) i
  let y := top (ix n) j
  have hx : x ≤ a := (mem_cells.mp hi).2.2.2
  have hyb : y ≤ b := (mem_cells.mp hj).2.2.2.trans (min_le_left _ _)
  have hy0 : 0 < y := lt_trans (by norm_num [h]) (mem_cells.mp hj).2.2.1
  have hyu := (group_bounds (group_info hi hj).1).2
  rw [hy,Nat.cast_zero,zero_add] at hyu
  have hy' : y ≤ 1/800 := by
    unfold y
    unfold ξ at hyu
    linarith only [hyu]
  have hR := room_bound hx hyb
  have hR' : 0 < D-x-y := by linarith only [hR]
  have htail : 6 + ((50:ℕ):ℝ) ≤ (D-x-y)/y := by
    rw [le_div_iff₀ hy0]
    push_cast
    linarith only [hR,hy']
  have hp := pot_tail ht true ((a-x)/(D-x-y)) htail
  have hw : 4/(D-x-y) ≤ 20 := by
    rw [div_le_iff₀ hR']
    linarith only [hR]
  apply cost_of_price hi hj
  have hρ : rho x ≤ 1 := by unfold rho; split <;> norm_num
  refine (mul_le_of_le_one_left (price_nonneg (t:=t) hx hyb) hρ).trans ?_
  refine (price_le hx hyb (z:=x) (Or.inl rfl)).trans ?_
  refine (mul_le_mul hw (div_le_div_of_nonneg_right hp (by norm_num))
    (div_nonneg (pot_nonneg _ _ _ _) (by norm_num)) (by norm_num)).trans ?_
  norm_num

end PS.DP
end

end PsStartCellScope

section PsStartTotalScope

/-!
SPDX-License-Identifier: Apache-2.0

Sum the initial charges by majorizing each pair of groups by a product
of one-dimensional weights. We retain the entire square of the mesh
when bounding the contribution of the lowest group.
-/

noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh
variable {t : Table} {n i j X Y : ℕ}

private def part (n X i : ℕ) : ℝ :=
  if group n i = X then X * wt (ix n) i else 0

private def rate (t : Table) (X Y : ℕ) : ℝ :=
  2 / ξ / 100000000 * rootFee t X Y

private def cover (n : ℕ) (t : Table) (i j : ℕ) : ℝ :=
  (1/10^18:ℝ) * wt (ix n) i * wt (ix n) j +
    ∑ Y ∈ Ico 1 136, ∑ X ∈ Ico Y 200, rate t X Y * part n X i * part n Y j

private theorem wt_nonneg (hi : i ∈ cells (ix n) h a) : 0 ≤ wt (ix n) i :=
  (wt_pos (by norm_num [h]) (PS.edge_h n) hi).le

private theorem part_nonneg (hi : i ∈ cells (ix n) h a) (X : ℕ) : 0 ≤ part n X i := by
  unfold part
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (wt_nonneg hi)
  · exact le_rfl

private theorem rate_nonneg (t : Table) (X Y : ℕ) : 0 ≤ rate t X Y := by
  unfold rate ξ
  positivity

private theorem main_nonneg (t : Table) (hi : i ∈ cells (ix n) h a)
    (hj : j ∈ cells (ix n) h a) (X Y : ℕ) :
    0 ≤ rate t X Y * part n X i * part n Y j :=
  mul_nonneg (mul_nonneg (rate_nonneg _ _ _) (part_nonneg hi X)) (part_nonneg hj Y)

private theorem cover_nonneg (t : Table) (hi : i ∈ cells (ix n) h a)
    (hj : j ∈ cells (ix n) h a) : 0 ≤ cover n t i j := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (wt_nonneg hi)) (wt_nonneg hj))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => main_nonneg t hi hj _ _)

private theorem start_covered (ht : Checked t) (hi : i ∈ cells (ix n) h a)
    (hj : j ∈ cells (ix n) h (nextZ n i)) : startCost n t i j ≤ cover n t i j := by
  obtain ⟨hj',hyx,hx,hy⟩ := group_info hi hj
  unfold cover
  by_cases hy0 : group n j = 0
  · exact (start_small ht hi hj hy0).trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => main_nonneg t hi hj' _ _))
  have hy1 : 1 ≤ group n j := Nat.one_le_iff_ne_zero.mpr hy0
  refine le_add_of_nonneg_of_le (mul_nonneg
    (mul_nonneg (by norm_num) (wt_nonneg hi)) (wt_nonneg hj')) ?_
  refine le_trans ?_ (single_le_sum (f := fun Y =>
      ∑ X ∈ Ico Y 200, rate t X Y * part n X i * part n Y j)
    (fun _ _ => sum_nonneg fun _ _ => main_nonneg t hi hj' _ _) (mem_Ico.mpr ⟨hy1,hy⟩))
  refine le_trans ?_ (single_le_sum (f := fun X =>
      rate t X (group n j) * part n X i * part n (group n j) j)
    (fun _ _ => main_nonneg t hi hj' _ _) (mem_Ico.mpr ⟨hyx,hx⟩))
  simpa only [rate,part,ite_true] using start_cell ht hi hj hy1

private theorem part_sum (n X : ℕ) :
    (∑ i ∈ cells (ix n) h a, part n X i) = X * (∑ i ∈ grp n X, wt (ix n) i) := by
  unfold grp part
  rw [sum_filter,mul_sum]
  simp only [mul_ite,mul_zero]

private theorem rectangle (S : Finset ℕ) (c : ℝ) (f g : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, c * f i * g j) =
      c * (∑ i ∈ S, f i) * (∑ j ∈ S, g j) := by
  simp_rw [← mul_sum]
  rw [← sum_mul, ← mul_sum]

private theorem exchange (S A : Finset ℕ) (B : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ Y ∈ A, ∑ X ∈ B Y, f i j X Y) =
      ∑ Y ∈ A, ∑ X ∈ B Y, ∑ i ∈ S, ∑ j ∈ S, f i j X Y := by
  calc
    _ = ∑ i ∈ S, ∑ Y ∈ A, ∑ X ∈ B Y, ∑ j ∈ S, f i j X Y := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

private theorem fee_sum (ht : Checked t) (hm : ∀ X ∈ Ico 1 200,
    (∑ i ∈ cells (ix n) h a, part n X i) ≤ 1 + 1/100000) :
    (∑ Y ∈ Ico 1 136, ∑ X ∈ Ico Y 200,
      ∑ i ∈ cells (ix n) h a, ∑ j ∈ cells (ix n) h a,
        rate t X Y * part n X i * part n Y j) ≤
    (2/ξ/100000000) * 3366420 * (1 + 1/100000) * (1 + 1/100000) := by
  have htab : (∑ Y ∈ Ico 1 136, ∑ X ∈ Ico Y 200, (rootFee t X Y:ℝ)) ≤ 3366420 := by
    exact_mod_cast ht.start
  calc
    _ ≤ ∑ Y ∈ Ico 1 136, ∑ X ∈ Ico Y 200,
        rate t X Y * (1 + 1/100000) * (1 + 1/100000) := by
      refine sum_le_sum fun Y hY => sum_le_sum fun X hX => ?_
      obtain ⟨hy,hy'⟩ := mem_Ico.mp hY
      obtain ⟨hx,hx'⟩ := mem_Ico.mp hX
      rw [rectangle]
      have hpos := rate_nonneg t X Y
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hm X (mem_Ico.mpr ⟨hy.trans hx,hx'⟩)) hpos)
        (hm Y (mem_Ico.mpr ⟨hy,by omega⟩))
        (sum_nonneg fun _ hi => part_nonneg hi Y) (by positivity)
    _ = 2/ξ/100000000 * (∑ Y ∈ Ico 1 136, ∑ X ∈ Ico Y 200, (rootFee t X Y:ℝ)) *
        (1 + 1/100000) * (1 + 1/100000) := by
      unfold rate
      simp only [mul_sum, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htab (by norm_num [ξ])) (by norm_num)) (by norm_num)

theorem start_total (ht : Checked t) :
    ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ cells (ix n) h a, ∑ j ∈ cells (ix n) h (nextZ n i), startCost n t i j ≤
        2/ξ * 0.03367 := by
  have hall : ∀ᶠ n : ℕ in atTop, ∀ X ∈ Ico 1 200,
      (∑ i ∈ cells (ix n) h a, part n X i) ≤ 1 + 1/100000 := by
    refine (eventually_all_finset _).mpr fun X hX => ?_
    simp_rw [part_sum]
    exact group_mass X (mem_Ico.mp hX).1 (by norm_num)
  filter_upwards [hall] with n hm
  have hw := grid_weight_cap (PS.edge_h n) le_rfl (by norm_num [h,a] : h ≤ a)
    (by norm_num [a])
  have hsmall : (∑ i ∈ cells (ix n) h a, ∑ j ∈ cells (ix n) h a,
      (1/10^18:ℝ) * wt (ix n) i * wt (ix n) j) ≤ (1/10^18:ℝ) * (1/h) * (1/h) := by
    rw [rectangle]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hw
      (sum_nonneg fun _ hi => wt_nonneg hi) (by norm_num [h])
  calc
    _ ≤ ∑ i ∈ cells (ix n) h a, ∑ j ∈ cells (ix n) h a, cover n t i j := by
      refine sum_le_sum fun i hi => (sum_le_sum fun j hj => start_covered ht hi hj).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (fun _ hj => (group_info hi hj).1)
        (fun _ hj _ => cover_nonneg t hi hj)
    _ ≤ _ := by
      unfold cover
      simp only [sum_add_distrib]
      rw [exchange]
      exact (add_le_add hsmall (fee_sum ht hm)).trans (by norm_num [ξ,h])

end PS.DP
end

end PsStartTotalScope

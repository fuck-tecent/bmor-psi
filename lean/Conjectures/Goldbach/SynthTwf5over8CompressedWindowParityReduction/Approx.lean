import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Weights

/-! Adapted from @tazocin, Goldbach-Proofs,
SynthLichtman2023TwfGoldbachUpperBound33907/WuIdealGrid.lean
at b2a343c18a578b18e8350e71caf5dbe8dd171e4b (Apache-2.0).
The starting point may now vary down to 1/20000. -/

noncomputable section
namespace Compressed.Approx
open Finset Filter WuChen.Mesh WuChen.Ideal MeasureTheory
open scoped Topology Interval

theorem grid_weight_cap {n : ℕ} {l u : ℝ} (he : Edge n l)
    (hl : bottom ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    ∑ i ∈ cells n l u, wt n i ≤ 1/bottom := by
  have hl' := bottom_pos.trans_le hl
  have h₁ := Real.log_le_sub_one_of_pos (div_pos (hl'.trans_le hlu) hl')
  have h₂ := div_le_div₀ zero_le_one hu bottom_pos hl
  exact (grid_weight_le he hl' hlu hu).trans (by linarith only [h₁, h₂])

theorem grid_sum_shift {n : ℕ} {l u δ : ℝ} (he : Edge n l)
    (hl : bottom ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) (hδ : 0 ≤ δ)
    {f g : ℕ → ℝ} (hfg : ∀ i ∈ cells n l u, f i ≤ g i + δ) :
    ∑ i ∈ cells n l u, wt n i * f i ≤ (∑ i ∈ cells n l u, wt n i * g i) + (1/bottom) * δ := by
  calc
    _ ≤ ∑ i ∈ cells n l u, wt n i * (g i + δ) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hfg i hi) (wt_pos (bottom_pos.trans_le hl) he hi).le
    _ = (∑ i ∈ cells n l u, wt n i * g i) + (∑ i ∈ cells n l u, wt n i) * δ := by
      simp only [mul_add, sum_add_distrib, sum_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (grid_weight_cap he hl hlu hu) hδ)

private theorem int_div {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc l u)) :
    IntervalIntegrable (fun t => f t/t) volume l u := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hlu]
  exact hf.div continuousOn_id fun _ ht => (hl.trans_le ht.1).ne'

private theorem cell_error {n i : ℕ} {f : ℝ → ℝ} {y e : ℝ}
    (hl : bottom ≤ bot n i) (he : 0 ≤ e)
    (hc : ContinuousOn f (Set.Icc (bot n i) (top n i)))
    (ho : ∀ x ∈ Set.Icc (bot n i) (top n i), |y-f x| ≤ e) :
    |wt n i * y - ∫ x in bot n i..top n i, f x / x| ≤
      e/bottom * (top n i - bot n i) := by
  have hl' := bottom_pos.trans_le hl
  have hlu := bot_lt n i
  have hw : wt n i * y = ∫ x in bot n i..top n i, y/x := by
    rw [wt, ← Real.log_div (hl'.trans hlu).ne' hl'.ne', mul_comm,
      ← integral_one_div_of_pos hl' (hl'.trans hlu), ← intervalIntegral.integral_const_mul]
    simp only [mul_one_div]
  rw [hw, ← intervalIntegral.integral_sub (int_div (f := fun _ => y) hl' hlu.le continuousOn_const)
    (int_div hl' hlu.le hc), ← Real.norm_eq_abs]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := bot n i) (b := top n i) (C := e/bottom) (f := fun x => y/x - f x/x)
  rw [abs_of_nonneg (sub_nonneg.mpr hlu.le)] at hi
  apply hi
  rw [Set.uIoc_of_le hlu.le]
  intro x hx
  have hx' := hl'.trans hx.1
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hx']
  exact div_le_div₀ he (ho _ ⟨hx.1.le, hx.2⟩) bottom_pos (hl.trans hx.1.le)

private theorem grid_error {n : ℕ} {l u e C : ℝ} (hedge : Edge n l)
    (hl : bottom ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) (he : 0 ≤ e) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (y : ℕ → ℝ) (hc : ContinuousOn f (Set.Icc l u))
    (hb : ∀ t ∈ Set.Icc l u, |f t| ≤ C)
    (ho : ∀ i ∈ cells n l u, ∀ x ∈ Set.Icc (bot n i) (top n i), |y i - f x| ≤ e) :
    |(∑ i ∈ cells n l u, wt n i * y i) - ∫ t in l..u, f t / t| ≤
      e/bottom + C/bottom * step n := by
  have hl' := bottom_pos.trans_le hl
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
  have hleft : |(∑ i ∈ cells n l u, wt n i * y i) - F v| ≤ e/bottom := by
    have htel := ht F
    rw [show F l = 0 by simp [F], sub_zero] at htel
    rw [← htel, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ cells n l u, e/bottom * (top n i - bot n i) := by
        apply sum_le_sum
        intro i hi
        have h₁ := bot_ge hedge hi
        have h₂ := (mem_cells.mp hi).2.2.2
        rw [diff _ _ h₁ (bot_lt n i).le h₂]
        exact cell_error (hl.trans h₁) he (hc.mono (Set.Icc_subset_Icc h₁ h₂)) (ho i hi)
      _ = e/bottom * (v - l) := by
        rw [← mul_sum]
        exact congrArg (fun z => e/bottom*z) (ht id)
      _ ≤ _ := mul_le_of_le_one_right (div_nonneg he bottom_pos.le) (by linarith)
  have hright : |F v - F u| ≤ C/bottom * step n := by
    rw [abs_sub_comm, diff v u hv hv' le_rfl, ← Real.norm_eq_abs]
    have htail := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := v) (b := u) (C := C/bottom) (f := fun t => f t / t)
    rw [abs_of_nonneg (sub_nonneg.mpr hv')] at htail
    apply le_trans _ (mul_le_mul_of_nonneg_left hgap (div_nonneg hC bottom_pos.le))
    apply htail
    rw [Set.uIoc_of_le hv']
    intro t ht'
    have hlt := hv.trans ht'.1.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hl'.trans_le hlt)]
    exact div_le_div₀ hC (hb _ ⟨hlt, ht'.2⟩) bottom_pos (hl.trans hlt)
  exact (abs_sub_le _ (F v) (F u)).trans (add_le_add hleft hright)

theorem grid_uniform {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε)
    {K : Set (X × ℝ × ℝ)} (hK : IsCompact K) (f : X → ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun p : X × ℝ × ℝ => f p.1 p.2.1 p.2.2) K) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : X, ∀ l u : ℝ, Edge n l → bottom ≤ l → l ≤ u → u ≤ 1 →
      (∀ t ∈ Set.Icc l u, ∀ y ∈ Set.Icc l t, (θ,t,y) ∈ K) →
      |(∑ i ∈ cells n l u, wt n i * f θ (top n i) (bot n i)) -
        (∫ t in l..u, f θ t t / t)| ≤ ε := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  let e := ε * bottom / 2
  have he : 0 < e := div_pos (mul_pos hε bottom_pos) (by norm_num)
  obtain ⟨ρ, hρ, hcont⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hc) e he
  have htend : Tendsto (fun n => |C|/bottom * step n) atTop (𝓝 0) := by
    simpa using step_zero.const_mul (|C|/bottom)
  filter_upwards [step_zero.eventually_lt_const hρ, htend.eventually_lt_const (half_pos hε)]
    with n hstep htail θ l u hedge hl hlu hu hseg
  have hf : ContinuousOn (fun t => f θ t t) (Set.Icc l u) :=
    hc.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_id))
      fun t ht => hseg t ht t ⟨ht.1, le_rfl⟩
  have hbound : ∀ t ∈ Set.Icc l u, |f θ t t| ≤ |C| := by
    intro t ht
    rw [← Real.norm_eq_abs]
    exact (hC (θ,t,t) (hseg t ht t ⟨ht.1, le_rfl⟩)).trans (le_abs_self _)
  have hosc : ∀ i ∈ cells n l u, ∀ x ∈ Set.Icc (bot n i) (top n i),
      |f θ (top n i) (bot n i) - f θ x x| ≤ e := by
    intro i hi x hx
    obtain ⟨hlow, hupp⟩ := (mem_cells.mp hi).2.2
    have hbot := bot_ge hedge hi
    have h₁ := hseg (top n i) ⟨hlow.le, hupp⟩ (bot n i) ⟨hbot, (bot_lt _ _).le⟩
    have h₂ := hseg x ⟨hbot.trans hx.1, hx.2.trans hupp⟩ x ⟨hbot.trans hx.1, le_rfl⟩
    rw [← Real.dist_eq]
    apply hcont _ h₁ _ h₂
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff]
    have hg : top n i - bot n i = step n := by unfold bot; ring
    refine ⟨hρ.le, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith only [hg, hstep, hρ, hx.1, hx.2]
  apply (grid_error hedge hl hlu hu he.le (abs_nonneg C)
    (fun t => f θ t t) (fun i => f θ (top n i) (bot n i)) hf hbound hosc).trans
  have heq : e/bottom = ε/2 := by unfold e; field_simp [bottom_pos.ne']
  linarith only [htail, heq]

private def strip (d : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0,bottom,bottom) (1,1,1) ∩
    {p | p.2.2 ≤ p.2.1} ∩ {p | d * p.2.1 ≤ p.1}

private theorem strip_compact (d : ℝ) : IsCompact (strip d) := by
  unfold strip
  refine (isCompact_Icc.inter_right ?_).inter_right ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

private theorem strip_mem {d R t y : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hy : bottom ≤ y) (hyt : y ≤ t) (ht : t ≤ 1) (hd : d*t ≤ R) :
    (R,t,y) ∈ strip d :=
  ⟨⟨⟨⟨hR, hy.trans hyt, hy⟩, hR', ht, hyt.trans ht⟩, hyt⟩, hd⟩

private theorem strip_info {d : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ strip d) :
    0 < p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ d*p.2.1 ≤ p.1 :=
  ⟨bottom_pos.trans_le hp.1.1.1.2.2, hp.1.2, hp.2⟩

theorem plus_step_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R z : ℝ, 3*bottom ≤ R → R ≤ 1 → bottom ≤ z → z ≤ 1 →
      |plus R bottom + (∑ i ∈ cells n bottom (min z (R/3)), wt n i *
        minus (R - top n i) (bot n i)) - plus R z| ≤ ε := by
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => minus (p.1 - p.2.1) p.2.2) (strip 3) := by
    refine minus_continuousOn (R := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1)
      (z := fun p => p.2.2) (by fun_prop) (by fun_prop) ?_ ?_
    · exact fun _ hp => (strip_info hp).1
    intro p hp
    obtain ⟨_, hy, hd⟩ := strip_info hp
    linarith only [hy, hd]
  filter_upwards [grid_uniform hε (strip_compact 3) (fun R t y => minus (R-t) y) hc]
    with n hn R z h₁ h₂ h₃ h₄
  have hlo : bottom ≤ min z (R/3) := le_min h₃ (by linarith)
  have hup : min z (R/3) ≤ 1 := (min_le_left _ _).trans h₄
  rw [plus_step bottom_pos hlo, add_sub_add_left_eq_sub]
  apply hn R bottom _ (edge_bottom n) le_rfl hlo hup
  intro t ht y hy
  exact strip_mem (by linarith [bottom_pos]) h₂ hy.1 hy.2 (ht.2.trans hup)
    (by linarith only [ht.2, min_le_right z (R/3)])

theorem minus_step_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R z l : ℝ, Edge n l → bottom ≤ l → 2*z ≤ R → R ≤ 1 → l ≤ z → z ≤ 1 →
      |minus R l + (∑ i ∈ cells n l z, wt n i *
        plus (R - top n i) (bot n i)) - minus R z| ≤ ε := by
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => plus (p.1 - p.2.1) p.2.2) (strip 2) := by
    refine plus_continuousOn (R := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1)
      (z := fun p => p.2.2) (by fun_prop) (by fun_prop) ?_ ?_
    · intro p hp
      obtain ⟨hz, hy, hd⟩ := strip_info hp
      linarith only [hz, hy, hd]
    exact fun _ hp => (strip_info hp).1
  filter_upwards [grid_uniform hε (strip_compact 2) (fun R t y => plus (R-t) y) hc]
    with n hn R z l he hl h₁ h₂ h₃ h₄
  rw [minus_step (bottom_pos.trans_le hl) h₃ h₁, add_sub_add_left_eq_sub]
  apply hn R l _ he hl h₃ h₄
  intro t ht y hy
  exact strip_mem (by linarith [bottom_pos]) h₂ (hl.trans hy.1) hy.2 (ht.2.trans h₄)
    (by linarith only [ht.2, h₁])

end Compressed.Approx

end

import Mathlib

theorem Conjectures.TwinPrimes.QuadraticQuotientExcessAndSharpCutoff : (by
  classical
  exact
    ∀ x a T r K : ℝ, 0 < x → x ≤ 1/7 → 0 ≤ a → a ≤ 14/25 → 0 ≤ r → r ≤ T → 0 ≤ K →
    let u := fun t : ℝ => 1/(1+Real.exp t)
    let g := fun t : ℝ => max 0 (2*u t - (max 0 (2*x+2*(1-x)*u t-1))^2/(2*x*(1-x)) -
     4*a*u t*(1-u t))
    AntitoneOn g (Set.Ici 0) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∀ t ∈ Set.Icc 0 T, 0 ≤ f t ∧ f t ≤ K) →
    (∫ t in (0:ℝ)..T, f t) ≤ K*r →
    (∫ t in (0:ℝ)..T, g t*f t) ≤ K*(∫ t in (0:ℝ)..r, g t)) := by
  intro x a T r K hx hx' ha ha' hr hrT _hK u g
  have h1 : 0 < 1-x := by linarith
  have hd : 0 < 2*x*(1-x) := by positivity
  let B := fun p : ℝ => 2*x+2*(1-x)*p-1
  let G := fun p : ℝ => max 0 (2*p - (max 0 (B p))^2/(2*x*(1-x)) - 4*a*p*(1-p))
  have hb : Monotone B := by
    intro p q hpq
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hpq (show 0 ≤ 2*(1-x) by positivity)]
  have low (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : B q ≤ 0) :
      G p ≤ G q := by
    unfold G
    rw [max_eq_left ((hb hpq).trans hq), max_eq_left hq, zero_pow (by decide : 2 ≠ 0),
      zero_div, sub_zero, sub_zero]
    have he (z : ℝ) : 2*z-4*a*z*(1-z) = z*(2-4*a*(1-z)) := by ring
    rw [he, he q]
    apply max_le (le_max_left _ _)
    by_cases h : 0 ≤ 2-4*a*(1-p)
    · have hfac : 2-4*a*(1-p) ≤ 2-4*a*(1-q) := by
        linarith only [mul_le_mul_of_nonneg_left hpq ha]
      exact le_trans (mul_le_mul hpq hfac h (hp.trans hpq)) (le_max_right _ _)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_ge h)) (le_max_left _ _)
  have high (p q : ℝ) (hp : 0 ≤ B p) (hpq : p ≤ q) (hq : q ≤ 1/2) :
      G p ≤ G q := by
    unfold G
    rw [max_eq_right hp, max_eq_right (hp.trans (hb hpq))]
    apply max_le_max le_rfl
    have hc : 0 ≤ 2*(1-x)-4*a*x := by
      linarith only [hx', mul_le_mul_of_nonneg_right ha' hx.le]
    have hs : 0 ≤ 1-p-q := by linarith
    have H := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hpq) hs) hc)
      (show 0 ≤ 2*(1-x) by positivity)
    have scale (z : ℝ) :
        2*x*(1-x)*(2*z - (B z)^2/(2*x*(1-x)) - 4*a*z*(1-z)) =
        2*x*(1-x)*(2*z) - (B z)^2 - 2*x*(1-x)*(4*a*z*(1-z)) := by
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hd.ne']
    refine le_of_mul_le_mul_left ?_ hd
    rw [scale p, scale q]
    unfold B
    linarith only [H]
  have hg : AntitoneOn g (Set.Ici 0) := by
    intro s hs t _ hst
    change G (u t) ≤ G (u s)
    have hp : 0 ≤ u t := by unfold u; positivity
    have hpq : u t ≤ u s := by
      unfold u
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith only [Real.exp_le_exp.mpr hst])
    have hq : u s ≤ 1/2 := by
      unfold u
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.one_le_exp (show 0 ≤ s from hs)])
    rcases le_total (B (u s)) 0 with h | h
    · exact low _ _ hp hpq h
    rcases le_total 0 (B (u t)) with k | k
    · exact high _ _ k hpq hq
    let b := (1-2*x)/(2*(1-x))
    have hb0 : B b = 0 := by
      unfold B b
      rw [mul_div_cancel₀ _ (show 2*(1-x) ≠ 0 by positivity)]
      ring
    have htb : u t ≤ b := by
      unfold B at k hb0
      exact le_of_mul_le_mul_left (by linarith only [k, hb0]) (show 0 < 2*(1-x) by positivity)
    have hbs : b ≤ u s := by
      unfold B at h hb0
      exact le_of_mul_le_mul_left (by linarith only [h, hb0]) (show 0 < 2*(1-x) by positivity)
    exact (low _ _ hp htb hb0.le).trans (high _ _ hb0.ge hbs hq)
  refine ⟨hg, ?_⟩
  intro f hf hfK hmass
  have hT := hr.trans hrT
  have hu : Continuous u := by
    unfold u
    have den : Continuous (fun t : ℝ => 1 + Real.exp t) :=
      continuous_const.add Real.continuous_exp
    exact continuous_const.div den (fun t => (add_pos one_pos (Real.exp_pos t)).ne')
  have cg : Continuous g := by
    unfold g
    fun_prop
  have fi : IntervalIntegrable f MeasureTheory.volume 0 T := by
    refine (intervalIntegrable_const (c := K)).mono_fun' hf.aestronglyMeasurable ?_
    rw [Set.uIoc_of_le hT]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨h0, hK⟩ := hfK t ⟨ht.1.le, ht.2⟩
    change ‖f t‖ ≤ K
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hK
  have fl : IntervalIntegrable f MeasureTheory.volume 0 r := by
    apply fi.mono_set
    rw [Set.uIcc_of_le hr, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc le_rfl hrT
  have fr : IntervalIntegrable f MeasureTheory.volume r T := by
    apply fi.mono_set
    rw [Set.uIcc_of_le hrT, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc hr le_rfl
  have gl := fl.continuousOn_mul cg.continuousOn
  have gr := fr.continuousOn_mul cg.continuousOn
  have gi : IntervalIntegrable g MeasureTheory.volume 0 r := cg.intervalIntegrable _ _
  have ci : IntervalIntegrable (fun _ => g r) MeasureTheory.volume 0 r :=
    intervalIntegrable_const
  have L := intervalIntegral.integral_mono_on hr (gl.sub (fl.const_mul (g r)))
    ((gi.sub ci).const_mul K) (by
      intro t ht
      have H := mul_le_mul_of_nonneg_left (hfK t ⟨ht.1, ht.2.trans hrT⟩).2
        (sub_nonneg.mpr (hg (show t ∈ Set.Ici (0 : ℝ) from ht.1) (show r ∈ Set.Ici (0 : ℝ) from hr) ht.2))
      linarith only [H])
  have R := intervalIntegral.integral_mono_on hrT gr (fr.const_mul (g r)) (by
    intro t ht
    exact mul_le_mul_of_nonneg_right (hg (show r ∈ Set.Ici (0 : ℝ) from hr) (show t ∈ Set.Ici (0 : ℝ) from hr.trans ht.1) ht.1)
      (hfK t ⟨hr.trans ht.1, ht.2⟩).1)
  rw [intervalIntegral.integral_sub gl (fl.const_mul (g r)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub gi ci, intervalIntegral.integral_const, smul_eq_mul] at L
  rw [intervalIntegral.integral_const_mul] at R
  rw [← intervalIntegral.integral_add_adjacent_intervals fl fr] at hmass
  rw [← intervalIntegral.integral_add_adjacent_intervals gl gr]
  have hgr : 0 ≤ g r := le_max_left _ _
  linarith only [L, R, mul_le_mul_of_nonneg_left hmass hgr]

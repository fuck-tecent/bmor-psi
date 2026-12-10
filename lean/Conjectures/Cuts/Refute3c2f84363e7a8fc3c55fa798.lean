import Mathlib

private theorem analytic_zero_of_positive_support {W : ℝ → ℝ}
    (hW : ContDiff ℝ ⊤ W) (hs : tsupport W ⊆ Set.Ioi 0) : W = 0 := by
  have hz : W =ᶠ[nhds (-1 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => lt_asymm (show x < 0 from hx) (show 0 < x from hs h))
  have hall := hW.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (-1 : ℝ)) hz
  exact funext fun x => hall (Set.mem_univ x)

theorem Conjectures.Cuts.Refute3c2f84363e7a8fc3c55fa798 : ¬ (∀ κ S : ℝ, 1<κ → 0≤S →
      ∀ c : ℕ → ℝ, (∀ n : ℕ, 2≤n → 0≤c n) →
      (∀ W : ℝ → ℝ, ContDiff ℝ ⊤ W → HasCompactSupport W → tsupport W ⊆ Set.Ioo 1 κ →
        Filter.Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 2 ⌊κ*x⌋₊,
          c n/(n:ℝ) * (W ((n:ℝ)/x))^2) Filter.atTop
          (nhds (S * (∫ u : ℝ, (W u)^2/u)))) →
      Filter.Tendsto (fun y : ℝ => (∑ n ∈ Finset.Icc 2 ⌊y⌋₊, c n)/y) Filter.atTop (nhds S)) := by
  classical
  intro claim
  have bad := claim 2 1 (by norm_num) (by norm_num) (fun _ => 0) (by simp) (by
    intro W hW _ hs
    obtain rfl := analytic_zero_of_positive_support hW (fun x hx => lt_trans zero_lt_one (hs hx).1)
    simp)
  have h : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 1) := by
    simpa using bad
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h
  exact zero_ne_one heq

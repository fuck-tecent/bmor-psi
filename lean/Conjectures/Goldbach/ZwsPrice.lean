import Mathlib
theorem Conjectures.Goldbach.ZwsPrice : (by
  classical
  exact
    ∀ C E : ℕ → ℝ, Filter.Tendsto C Filter.atTop (nhds 1) → Filter.Tendsto E Filter.atTop (nhds 0) →
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → 0.001627 < (3/20)*C n - 0.12759715 - (3/10)*0.06925269 - E n) := by
  intro C E hC hE
  have hlim : Filter.Tendsto
      (fun n : ℕ => (3/20 : ℝ) * C n - 0.12759715 - (3/10) * 0.06925269 - E n)
      Filter.atTop (nhds ((3/20 : ℝ) * 1 - 0.12759715 - (3/10) * 0.06925269 - 0)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (3/20 : ℝ) * C n) Filter.atTop
        (nhds ((3/20 : ℝ) * 1)) := hC.const_mul (3/20)
    have h2 : Filter.Tendsto (fun n : ℕ => (3/20 : ℝ) * C n - 0.12759715) Filter.atTop
        (nhds ((3/20 : ℝ) * 1 - 0.12759715)) := h1.sub_const _
    have h3 : Filter.Tendsto
        (fun n : ℕ => (3/20 : ℝ) * C n - 0.12759715 - (3/10) * 0.06925269) Filter.atTop
        (nhds ((3/20 : ℝ) * 1 - 0.12759715 - (3/10) * 0.06925269)) := h2.sub_const _
    exact h3.sub hE
  have hpos : (0.001627 : ℝ) < (3/20 : ℝ) * 1 - 0.12759715 - (3/10) * 0.06925269 - 0 := by
    norm_num
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (0.001627 : ℝ) < (3/20 : ℝ) * C n - 0.12759715 - (3/10) * 0.06925269 - E n :=
    hlim.eventually (isOpen_Ioi.mem_nhds hpos)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  exact ⟨K, fun n hn => hK n hn⟩

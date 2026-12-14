import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

theorem Conjectures.Goldbach.Ogp11Limit : (
by
  classical
  exact
    ∀ (r K δ : ℕ → ℝ) (u e w : ℕ → ℕ → ℝ),
    (∀ s, 0 < K s ∧ 0 ≤ δ s) → Filter.Tendsto (fun s => K s * δ s) Filter.atTop (nhds 0) →
    (∀ s, Filter.Tendsto (u s) Filter.atTop (nhds 0) ∧ Filter.Tendsto (w s) Filter.atTop (nhds 0) ∧
    Filter.Eventually (fun n => |r n-1| ≤ K s * (u s n + e s n) ∧ e s n ≤ δ s + w s n) Filter.atTop) →
    Filter.Tendsto r Filter.atTop (nhds 1)
) := by
  intro r K δ u e w hK hδ h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s, hs⟩ := (hδ.eventually (gt_mem_nhds hε)).exists
  have hsmall : K s * δ s < ε := hs
  obtain ⟨hu, hw, hb⟩ := h s
  have ht : Filter.Tendsto (fun n => K s * (u s n + (δ s + w s n)))
      Filter.atTop (nhds (K s * δ s)) := by
    have hd : Filter.Tendsto (fun _ : ℕ => δ s) Filter.atTop (nhds (δ s)) :=
      tendsto_const_nhds
    have hk : Filter.Tendsto (fun _ : ℕ => K s) Filter.atTop (nhds (K s)) :=
      tendsto_const_nhds
    simpa only [add_zero, zero_add] using hk.mul (hu.add (hd.add hw))
  apply (hb.and (ht.eventually (gt_mem_nhds hsmall))).mono
  intro n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hn.1.1.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hn.1.2 (u s n)) (hK s).1.le)) hn.2

import Mathlib

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.SierksmaTenthPointFeasibilityRegion : (by
  classical
  exact
    ∀ A K : Set (ℝ × ℝ), A.Nonempty → Convex ℝ A → Convex ℝ K → Disjoint A K →
    let R := {x : ℝ × ℝ | (convexHull ℝ (insert x A) ∩ K).Nonempty}
    Convex ℝ R ∧
      R = {x | ∃ a ∈ A, ∃ y ∈ K, ∃ t : ℝ, 0 ≤ t ∧ x = y + t • (y - a)}) := by
  intro A K hA cA cK hd R
  have hr : R = {x | ∃ a ∈ A, ∃ y ∈ K, ∃ t : ℝ, 0 ≤ t ∧ x = y + t • (y - a)} := by
    ext x
    change (convexHull ℝ (insert x A) ∩ K).Nonempty ↔ _
    rw [convexHull_insert hA, cA.convexHull_eq, convexJoin_singleton_left]
    constructor
    · rintro ⟨y, hy, hk⟩
      obtain ⟨a, ha, u, v, hu, hv, huv, he⟩ := Set.mem_iUnion₂.mp hy
      have hn : u ≠ 0 := by
        intro h
        have h1 : v = 1 := by linarith
        rw [h, h1, zero_smul, one_smul, zero_add] at he
        exact Set.disjoint_left.mp hd ha (he.symm ▸ hk)
      refine ⟨a, ha, y, hk, v / u, div_nonneg hv hu, (smul_right_inj hn).mp ?_⟩
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hn]
      calc
        u • x = y - v • a := eq_sub_of_add_eq he
        _ = u • y + v • (y - a) := by
          rw [show u = 1 - v by linarith]
          module
    · rintro ⟨a, ha, y, hk, t, ht, rfl⟩
      have hp : 0 < 1 + t := by linarith
      refine ⟨y, Set.mem_iUnion₂.mpr ⟨a, ha, 1 / (1+t), t / (1+t),
        by positivity, by positivity, by rw [← add_div, div_self hp.ne'], ?_⟩, hk⟩
      apply (smul_right_inj hp.ne').mp
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
      module
  refine ⟨?_, hr⟩
  rw [hr]
  have merge : ∀ {S : Set (ℝ × ℝ)}, Convex ℝ S → ∀ {x y}, x ∈ S → y ∈ S →
      ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
        ∃ z ∈ S, (u + v) • z = u • x + v • y := by
    intro S hc x y hx hy u v hu hv
    by_cases hn : u + v = 0
    · refine ⟨x, hx, ?_⟩
      rw [show u = 0 by linarith, show v = 0 by linarith]
      simp
    refine ⟨_, hc hx hy (div_nonneg hu (add_nonneg hu hv))
      (div_nonneg hv (add_nonneg hu hv)) (by rw [← add_div, div_self hn]), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]
  rintro _ ⟨a, ha, y, hy, t, ht, rfl⟩ _ ⟨b, hb, z, hz, s, hs, rfl⟩ u v hu hv huv
  obtain ⟨c, hc, ec⟩ := merge cA ha hb (mul_nonneg hu ht) (mul_nonneg hv hs)
  obtain ⟨w, hw, ew⟩ := merge cK hy hz (mul_nonneg hu (add_nonneg zero_le_one ht))
    (mul_nonneg hv (add_nonneg zero_le_one hs))
  rw [show u * (1+t) + v * (1+s) = 1 + (u*t + v*s) by linarith] at ew
  refine ⟨c, hc, w, hw, u*t + v*s, by positivity, ?_⟩
  rw [add_smul, one_smul] at ew
  rw [smul_sub _ w c, ← add_sub_assoc w, ew, ec]
  module

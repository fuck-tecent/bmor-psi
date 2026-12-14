import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.NtqWitness : (by
  classical
  exact
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    ∀ (s : Finset ℕ) (t : ℕ → ℕ),
    let S := fun a b : ℝ => ∑ i ∈ s, W (t i) (1+a*(t i)+b*(t i:ℝ)^2)
    ∃ a b : ℝ, ∀ c e : ℝ, S c e ≤ S a b) := by
  classical
  intro W s t S
  let r := fun i : s => Real.sqrt ((t i : ℝ) - 1)
  let u : EuclideanSpace ℝ s := WithLp.toLp 2 fun i => -r i
  let x : EuclideanSpace ℝ s := WithLp.toLp 2 fun i => r i * t i
  let y : EuclideanSpace ℝ s := WithLp.toLp 2 fun i => r i * (t i : ℝ)^2
  let K := Submodule.span ℝ ({x, y} : Set (EuclideanSpace ℝ s))
  obtain ⟨v, hv, hd⟩ := K.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0, K.zero_mem⟩ u
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  have score (c e : ℝ) :
      S c e = (∑ i : s, if t i = 0 then (1 : ℝ) else 0) -
        dist u (c • x + e • y) ^ 2 := by
    dsimp only [S, W]
    rw [← Finset.sum_coe_sort, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      u, x, y, r]
    by_cases h : t i = 0
    · simp [h, Real.sqrt_eq_zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
    · rw [ite_eq_right h]
      have ht : (1 : ℝ) ≤ t i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hr := Real.sq_sqrt (sub_nonneg.mpr ht)
      linear_combination (1 + c * (t i : ℝ) + e * (t i : ℝ)^2)^2 * hr
  refine ⟨a, b, ?_⟩
  intro c e
  have hmem : c • x + e • y ∈ (K : Set (EuclideanSpace ℝ s)) :=
    Submodule.mem_span_pair.mpr ⟨c, e, rfl⟩
  rw [score, score]
  exact sub_le_sub_left (pow_le_pow_left₀ dist_nonneg
    (hd.symm.le.trans (Metric.infDist_le_dist_of_mem hmem)) 2) _

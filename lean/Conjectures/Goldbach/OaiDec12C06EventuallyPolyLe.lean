import Mathlib

theorem Conjectures.Goldbach.OaiDec12C06EventuallyPolyLe : (by
  classical
  exact
    ∀ (k : ℕ) {ε : ℝ} (hε : 0 < ε), ∀ᶠ n : ℕ in Filter.atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n)) := by
  intro k ε hε
  let r : ℝ := 2 ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hp : 0 < r := zero_lt_one.trans hr
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 / r by positivity)))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have h := (div_lt_iff₀ (pow_pos hp (n+1))).mp (hN (n+1) (by omega))
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact h.le.trans (le_of_eq (show 1 / r * r ^ (n+1) = r ^ n by rw [pow_succ]; field_simp))

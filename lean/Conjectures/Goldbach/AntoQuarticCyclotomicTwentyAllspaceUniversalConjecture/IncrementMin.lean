import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.IncrementGrowth

/-!
A coarse lower bound uniform in the small-prime exclusions.
Uses the Selberg normalization from the adaptation of @zhengjieji's
seventh cyclotomic proof (108bb05fa), Apache License 2.0.
-/

open Seven Filter Real Finset NumberField CMGold
open scoped Classical
namespace Twenty.Cut
open Twenty.ConeSelection Twenty.WedgeGrid

set_option maxRecDepth 4096 in
theorem increment_min (cut : Cut) {m D : ℕ} (p : Plan m D selWalkPower) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ {ε δ c C} (q : FiberShell m z ε δ c C t),
      let M := cutoff D p.A t
      let A := selUpper M (cut.stop t)
      let Λ := selG A (cut.stop t) - selG A (cut.start t)
      (t^101)⁻¹ ≤ primeDensity (q.selSmall M) * Λ := by
  filter_upwards [cut.increment_growth p z,prime_reciprocal_le,eventually_ge_atTop (1:ℝ),
    (tendsto_exp_div_pow_atTop (power D p.A)).eventually (eventually_ge_atTop 1)]
    with t h hp ht hpow ε δ c C q
  have ht' := zero_lt_one.trans_le ht
  have hu : t^power D p.A ≤ exp t := by
    have hh := (le_div_iff₀ (by positivity : 0 < t^power D p.A)).mp hpow
    rwa [one_mul] at hh
  let M := cutoff D p.A t
  have hj (P) (hP : P ∈ q.selSmall M) := (q.selSmall_mem hP).1
  have hm : (primeDensity (q.selSmall M))⁻¹ ≤ t^4 := by
    refine selDensity_inv_pow hj ht' (hp _ hj ?_)
    exact fun P hP => (Nat.cast_le.mpr (q.selSmall_mem hP).2).trans
      ((Nat.floor_le (by positivity : 0 ≤ t ^ power D p.A)).trans hu)
  have hρ := primeDensity_pos hj
  refine le_trans ?_ (le_mul_of_one_le_right hρ.le (h q).1)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ hρ).mp (hm.trans (pow_le_pow_right₀ ht (by decide)))

end Twenty.Cut

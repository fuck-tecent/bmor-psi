import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith

namespace Conjectures.Goldbach.Ford

open Filter Finset

/-- Primes in a dyadic interval with real endpoints. -/
noncomputable def dyadicPrimes (x : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesLE ⌊x⌋₊

theorem mem_dyadicPrimes {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ dyadicPrimes x ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x := by
  rw [dyadicPrimes, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨h, h'⟩, hlow⟩
    have hh : ⌊x⌋₊ < p := by
      by_contra! hh
      exact hlow ⟨hh, h'⟩
    exact ⟨h', Nat.lt_of_floor_lt hh, (Nat.le_floor_iff (by positivity)).mp h⟩
  · rintro ⟨h, hl, hu⟩
    exact ⟨⟨(Nat.le_floor_iff (by positivity)).mpr hu, h⟩,
      fun hh => (not_le_of_gt hl) ((Nat.le_floor_iff hx).mp hh.1)⟩

/-- The theta form of the prime number theorem gives a uniform count for real endpoints. -/
theorem eventually_dyadic_primes_lower :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ x : ℝ, R ≤ x →
      x / 2 ≤ (dyadicPrimes x).card * Real.log (2 * x) := by
  have hscaled : Tendsto (fun x : ℝ => Chebyshev.theta (2*x)/(2*x)) atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have h₂ := hscaled.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have h₁ := Chebyshev.tendsto_theta_div_atTop.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 5/4))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h₂.and h₁)
  refine ⟨max 2 R, le_max_left _ _, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ((le_max_left _ _).trans hx)
  obtain ⟨hh, hl⟩ := hR x ((le_max_right _ _).trans hx)
  have hlow : x / 2 ≤ Chebyshev.theta (2*x) - Chebyshev.theta x := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*x)).mp hh, (div_lt_iff₀ hxpos).mp hl]
  apply hlow.trans
  have hsub := Nat.primesLE_mono (Nat.floor_mono (show x ≤ 2*x by linarith))
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, ← sum_sdiff_eq_sub hsub]
  calc
    ∑ p ∈ dyadicPrimes x, Real.log p ≤ ∑ _ ∈ dyadicPrimes x, Real.log (2*x) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp, _, hpu⟩ := (mem_dyadicPrimes hxpos.le).mp hp
      exact Real.log_le_log (by exact_mod_cast hpp.pos) hpu
    _ = _ := by simp

end Conjectures.Goldbach.Ford

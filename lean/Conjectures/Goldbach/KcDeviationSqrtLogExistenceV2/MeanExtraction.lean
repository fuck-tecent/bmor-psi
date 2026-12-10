import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ConditionalReduction

open Finset

namespace KcSqrtLogReduction

theorem meanLower_of_weighted_sum {M d : ℕ} {plus : Bool} {c W : ℝ}
    (R : Finset ℕ) (u : ℕ → ℝ) (f : ℝ → ℝ)
    (hmem : ∀ r ∈ R, r.Prime ∧ 2*r^d ≤ M ∧ (r^d : ℝ) ≤ W)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hsupp : ∀ x, W < |x-(M : ℝ)/2| → f x = 0)
    (hu : ∀ r ∈ R, 0 ≤ u r) (hmass : 0 < ∑ r ∈ R, u r)
    (hlower : c*W*(∑ r ∈ R, u r) ≤ ∑ r ∈ R, u r * Weight (Shift M d r plus) f) :
    MeanLower d M c W plus := by
  classical
  obtain ⟨r, hr, hpos⟩ := (sum_pos_iff_of_nonneg hu).mp hmass
  have h : ∃ t ∈ R, c*W ≤ Weight (Shift M d t plus) f := by
    by_contra! h
    have hlt : (∑ t ∈ R, u t * Weight (Shift M d t plus) f) < ∑ t ∈ R, u t*(c*W) :=
      sum_lt_sum (fun t ht => mul_le_mul_of_nonneg_left (h t ht).le (hu t ht))
        ⟨r, hr, mul_lt_mul_of_pos_left (h r hr) hpos⟩
    rw [← sum_mul] at hlt
    linarith
  obtain ⟨t, ht, he⟩ := h
  refine ⟨{t}, f, singleton_nonempty _, ?_, hf, hsupp, ?_⟩
  · simpa only [mem_singleton, forall_eq] using hmem t ht
  · simpa only [card_singleton, Nat.cast_one, mul_one, sum_singleton] using he

theorem meanLower_of_fourier_average {M d : ℕ} {plus : Bool} {L W : ℝ}
    (R : Finset ℕ) (u A : ℕ → ℝ) (f : ℝ → ℝ) (hW : 0 ≤ W)
    (hmem : ∀ r ∈ R, r.Prime ∧ 2*r^d ≤ M ∧ (r^d : ℝ) ≤ W)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hsupp : ∀ x, W < |x-(M : ℝ)/2| → f x = 0)
    (hu : ∀ r ∈ R, 0 ≤ u r) (hmass : 0 < ∑ r ∈ R, u r)
    (hcard : (∑ r ∈ R, u r) ≤ 2*L)
    (hfourier : W*L/4 ≤ ∑ r ∈ R, u r * A r)
    (hpowers : ∀ r ∈ R, A r ≤ Weight (Shift M d r plus) f + W/100) :
    MeanLower d M (1/10) W plus := by
  apply meanLower_of_weighted_sum R u f hmem hf hsupp hu hmass
  have he := sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hpowers r hr) (hu r hr)
  simp_rw [mul_add] at he
  rw [sum_add_distrib, ← sum_mul] at he
  nlinarith only [he, hfourier, mul_le_mul_of_nonneg_left hcard hW, mul_nonneg hW hmass.le]

theorem shift_bounds {Y W D : ℝ} {d M r : ℕ} (hY : 0 ≤ Y)
    (hr : (r : ℝ) ≤ 2*Y) (hD : (2:ℝ)^d ≤ D)
    (hscale : D*Y^d = W) (hM : 2*W ≤ M) :
    2*r^d ≤ M ∧ (r : ℝ)^d ≤ W := by
  have h : (r : ℝ)^d ≤ W := calc
    _ ≤ (2*Y)^d := pow_le_pow_left₀ (Nat.cast_nonneg r) hr _
    _ = (2:ℝ)^d*Y^d := mul_pow _ _ _
    _ ≤ D*Y^d := mul_le_mul_of_nonneg_right hD (pow_nonneg hY d)
    _ = W := hscale
  exact ⟨by exact_mod_cast (show 2*(r : ℝ)^d ≤ M by linarith), h⟩

end KcSqrtLogReduction

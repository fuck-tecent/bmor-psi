import Mathlib

theorem Conjectures.EhMomentFrontier.EhFourthBudgetSplitGeneric : (by
  classical
  let Budget : (ℝ → ℕ → ℝ) → ℝ → Prop := fun F θ =>
    ∃ C B : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop, ∀ N : ℕ,
      0 < N → N ≤ ⌊x ^ θ⌋₊ →
      ∑ q ∈ Finset.Ioc (N / 2) N, F x q ≤
        (C * Real.log x ^ B * x ^ (1 / 2 : ℝ)) ^ (4 : ℝ)
  exact ∀ (F G H : ℝ → ℕ → ℝ) (θ : ℝ),
    (∀ x q, F x q = G x q + H x q) →
    (∀ x q, 0 ≤ G x q) → (∀ x q, 0 ≤ H x q) →
    (Budget F θ ↔ Budget G θ ∧ Budget H θ)) := by
  intro Budget F G H θ heq hg hh
  constructor
  · rintro ⟨C,B,hC,h⟩
    constructor
    · refine ⟨C,B,hC,?_⟩
      filter_upwards [h] with x hx
      intro N hN hle
      refine le_trans ?_ (hx N hN hle)
      exact Finset.sum_le_sum fun q _ => by rw [heq]; exact le_add_of_nonneg_right (hh x q)
    · refine ⟨C,B,hC,?_⟩
      filter_upwards [h] with x hx
      intro N hN hle
      refine le_trans ?_ (hx N hN hle)
      exact Finset.sum_le_sum fun q _ => by rw [heq]; exact le_add_of_nonneg_left (hg x q)
  · rintro ⟨⟨C,B,hC,h1⟩,⟨D,A,hD,h2⟩⟩
    refine ⟨C+D,max B A,by positivity,?_⟩
    filter_upwards [h1,h2,Filter.eventually_ge_atTop (Real.exp 1)] with x hG hH hx
    intro N hN ht
    have hx0 := (Real.exp_pos 1).trans_le hx
    have hx1 : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
    have hl : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hx1
    simp only [heq,Finset.sum_add_distrib]
    refine le_trans (add_le_add (hG _ hN ht) (hH _ hN ht)) ?_
    have ht4 (y : ℝ) : y^(4:ℝ) = y^4 := by norm_cast
    simp only [ht4,add_mul]
    have H1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left B A)) hC.le)
      (show 0 ≤ x ^ (1/2:ℝ) by positivity)
    have H2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right B A)) hD.le)
      (show 0 ≤ x ^ (1/2:ℝ) by positivity)
    refine (add_le_add (pow_le_pow_left₀ (by positivity) H1 4) (pow_le_pow_left₀ (by positivity) H2 4)).trans ?_
    have aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : u^4+v^4 ≤ (u+v)^4 := by
      rw [← sub_nonneg, show (u+v)^4-(u^4+v^4) = 4*u^3*v + 6*u^2*v^2 + 4*u*v^3 by ring]
      positivity
    exact aux _ _ (by positivity) (by positivity)

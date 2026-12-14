import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.JoshiAbc.LlzLocalWeightBound : (∀ (α β : ℂ) (g : ℝ) (j : ℕ),
  β = (starRingEnd ℂ) α → ‖α‖ = 1 → |g| ≤ 1 →
  let lam : ℕ → ℂ := fun r => ∑ i ∈ Finset.range (r+1), α^(r-i)*β^i
  let prev : ℕ → ℂ := fun r => if r=0 then 0 else lam (r-1)
  ∃ P : ℝ, (P : ℂ) = (∑ r ∈ Finset.range (j+1), (lam r - (g : ℂ)*prev r)^2) ∧
    1 ≤ P ∧ P ≤ ((j : ℝ)+1)^5) := by
  intro α β g j hβ hα hg
  intro lam prev
  have hβnorm : ‖β‖ = 1 := by rw [hβ, Complex.norm_conj, hα]
  have hcoα : (starRingEnd ℂ) α = β := hβ.symm
  have hcoβ : (starRingEnd ℂ) β = α := by rw [hβ]; simp
  have hlam0 : lam 0 = 1 := by
    change (∑ i ∈ Finset.range 1, α^(0-i)*β^i) = 1
    simp
  have hprev0 : prev 0 = 0 := by
    change (if 0 = 0 then (0:ℂ) else lam (0-1)) = 0
    simp
  have hlamconj : ∀ r : ℕ, (starRingEnd ℂ) (lam r) = lam r := by
    intro r
    have hsum : (starRingEnd ℂ) (lam r) = ∑ i ∈ Finset.range (r+1), β^(r-i)*α^i := by
      change (starRingEnd ℂ) (∑ i ∈ Finset.range (r+1), α^(r-i)*β^i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, map_pow, map_pow, hcoα, hcoβ]
    rw [hsum]
    change (∑ i ∈ Finset.range (r+1), β^(r-i)*α^i)
        = (∑ i ∈ Finset.range (r+1), α^(r-i)*β^i)
    have hrefl := Finset.sum_range_reflect (fun i => β^i*α^(r-i)) (r+1)
    have h2 : (∑ i ∈ Finset.range (r+1), β^(r-i)*α^i)
        = (∑ i ∈ Finset.range (r+1), β^((r+1)-1-i)*α^(r-((r+1)-1-i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      have e1 : (r+1)-1-i = r-i := by omega
      have e2 : r-(r-i) = i := by omega
      rw [e1, e2]
    rw [h2, hrefl]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hprevconj : ∀ r : ℕ, (starRingEnd ℂ) (prev r) = prev r := by
    intro r
    change (starRingEnd ℂ) (if r = 0 then (0:ℂ) else lam (r-1))
      = (if r = 0 then (0:ℂ) else lam (r-1))
    by_cases h : r = 0
    · simp [h]
    · simp only [h, if_false]
      exact hlamconj (r-1)
  have hwconj : ∀ r : ℕ, (starRingEnd ℂ) (lam r - (g:ℂ)*prev r) = lam r - (g:ℂ)*prev r := by
    intro r
    rw [map_sub, map_mul, hlamconj r, hprevconj r]
    congr 1
  have hwim : ∀ r : ℕ, (lam r - (g:ℂ)*prev r).im = 0 := by
    intro r
    have h := congrArg Complex.im (hwconj r)
    rw [Complex.conj_im] at h
    linarith
  have htermre : ∀ r : ℕ, ((lam r - (g:ℂ)*prev r)^2).re
      = ((lam r - (g:ℂ)*prev r).re)^2 := by
    intro r
    rw [pow_two, Complex.mul_re, hwim r]
    ring
  have hSconj : (starRingEnd ℂ) (∑ r ∈ Finset.range (j+1), (lam r - (g:ℂ)*prev r)^2)
      = (∑ r ∈ Finset.range (j+1), (lam r - (g:ℂ)*prev r)^2) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [map_pow, hwconj r]
  refine ⟨(∑ r ∈ Finset.range (j+1), (lam r - (g:ℂ)*prev r)^2).re, ?_, ?_, ?_⟩
  · exact (Complex.conj_eq_iff_re).1 hSconj
  · have h0mem : 0 ∈ Finset.range (j+1) := Finset.mem_range.2 (Nat.succ_pos j)
    have hre0 : ((lam 0 - (g:ℂ)*prev 0)^2).re = 1 := by
      rw [hlam0, hprev0, mul_zero, sub_zero, one_pow]
      simp
    have hnonneg : ∀ r ∈ Finset.range (j+1), 0 ≤ ((lam r - (g:ℂ)*prev r)^2).re := by
      intro r hr
      rw [htermre r]
      positivity
    have hsumre := Complex.re_sum (s := Finset.range (j+1))
      (f := fun r => (lam r - (g:ℂ)*prev r)^2)
    rw [hsumre]
    calc (1:ℝ) = ((lam 0 - (g:ℂ)*prev 0)^2).re := hre0.symm
      _ ≤ ∑ r ∈ Finset.range (j+1), ((lam r - (g:ℂ)*prev r)^2).re :=
          Finset.single_le_sum hnonneg h0mem
  · have hlam_norm : ∀ r : ℕ, ‖lam r‖ ≤ (r:ℝ)+1 := by
      intro r
      change ‖∑ i ∈ Finset.range (r+1), α^(r-i)*β^i‖ ≤ (r:ℝ)+1
      calc ‖∑ i ∈ Finset.range (r+1), α^(r-i)*β^i‖
          ≤ ∑ i ∈ Finset.range (r+1), ‖α^(r-i)*β^i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range (r+1), (1:ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [norm_mul, norm_pow, norm_pow, hα, hβnorm]
            simp
        _ = (r:ℝ)+1 := by
            rw [Finset.sum_const, Finset.card_range]
            simp
    have hprev_norm : ∀ r : ℕ, ‖prev r‖ ≤ (r:ℝ) := by
      intro r
      by_cases h : r = 0
      · subst h
        change ‖(if 0 = 0 then (0:ℂ) else lam (0-1))‖ ≤ ((0:ℕ):ℝ)
        simp
      · have hpr : prev r = lam (r-1) := by
          change (if r = 0 then (0:ℂ) else lam (r-1)) = lam (r-1)
          rw [if_neg h]
        rw [hpr]
        have h1 : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h)
        calc ‖lam (r-1)‖ ≤ ((r-1:ℕ):ℝ)+1 := hlam_norm (r-1)
          _ = (r:ℝ) := by
              rw [← h1]
              push_cast
              ring
    have hbound : ∀ r ∈ Finset.range (j+1), ((lam r - (g:ℂ)*prev r)^2).re ≤ ((2*r:ℝ)+1)^2 := by
      intro r hr
      have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
      rw [htermre r]
      have h1 : |(lam r - (g:ℂ)*prev r).re| ≤ ‖lam r - (g:ℂ)*prev r‖ := Complex.abs_re_le_norm _
      have h2 : ‖lam r - (g:ℂ)*prev r‖ ≤ ‖lam r‖ + ‖(g:ℂ)*prev r‖ := norm_sub_le _ _
      have h3 : ‖(g:ℂ)*prev r‖ ≤ ‖prev r‖ := by
        rw [norm_mul]
        have hgC : ‖(g:ℂ)‖ = |g| := RCLike.norm_ofReal g
        rw [hgC]
        nlinarith [abs_nonneg g, hg, norm_nonneg (prev r)]
      have h4 : |(lam r - (g:ℂ)*prev r).re| ≤ 2*(r:ℝ)+1 := by
        linarith [h1, h2, h3, hlam_norm r, hprev_norm r]
      calc ((lam r - (g:ℂ)*prev r).re)^2 = |(lam r - (g:ℂ)*prev r).re|^2 := by
            rw [sq_abs]
        _ ≤ (2*(r:ℝ)+1)^2 := by
            apply pow_le_pow_left₀ (abs_nonneg _) h4
    have hsum_bound : (∑ r ∈ Finset.range (j+1), ((lam r - (g:ℂ)*prev r)^2).re)
        ≤ (j+1:ℕ) * (2*(j:ℝ)+1)^2 := by
      calc (∑ r ∈ Finset.range (j+1), ((lam r - (g:ℂ)*prev r)^2).re)
          ≤ ∑ r ∈ Finset.range (j+1), ((2*r:ℝ)+1)^2 := Finset.sum_le_sum hbound
        _ ≤ ∑ r ∈ Finset.range (j+1), ((2*(j:ℝ)+1)^2) := by
            apply Finset.sum_le_sum
            intro r hr
            have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
            have : (2*(r:ℝ)+1) ≤ 2*(j:ℝ)+1 := by
              have : (r:ℝ) ≤ (j:ℝ) := by exact_mod_cast hrj
              linarith
            exact pow_le_pow_left₀ (by positivity) this 2
        _ = (j+1:ℕ) * (2*(j:ℝ)+1)^2 := by
            rw [Finset.sum_const, Finset.card_range]
            simp
    have hsumre := Complex.re_sum (s := Finset.range (j+1))
      (f := fun r => (lam r - (g:ℂ)*prev r)^2)
    rw [hsumre]
    have hfin : (j+1:ℕ) * (2*(j:ℝ)+1)^2 ≤ ((j:ℝ)+1)^5 := by
      have hj1 : (1:ℝ) ≤ (j:ℝ)+1 := by
        have h0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
        linarith
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        norm_num
      · have hj2 : (2:ℝ) ≤ (j:ℝ)+1 := by
          have : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
          linarith
        have h1 : (2*(j:ℝ)+1)^2 ≤ (2*((j:ℝ)+1))^2 := by
          apply pow_le_pow_left₀ (by positivity)
          nlinarith
        have h2 : (2*((j:ℝ)+1))^2 ≤ ((j:ℝ)+1)^4 := by
          have h3 : (4:ℝ) ≤ ((j:ℝ)+1)^2 := by nlinarith
          nlinarith
        have h4 : ((j+1:ℕ):ℝ) = (j:ℝ)+1 := by push_cast; ring
        rw [h4]
        nlinarith [h1, h2, hj1]
    exact hsum_bound.trans hfin

import Mathlib

private lemma log_div_upper_sharp {x : ℝ} (h0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
        2 * x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2)) := by
  have hc : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
  set m : ℕ := 2 * n + 1 with hm
  set c : ℝ := 1 / ((m : ℝ) * (1 - x ^ 2)) with hcdef
  let F : ℝ → ℝ := fun y =>
    1 / 2 * Real.log ((1 + y) / (1 - y)) -
      ∑ i ∈ Finset.range n, y ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  let G : ℝ → ℝ := fun y => F y - c * y ^ m
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hG : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt G ((y ^ 2) ^ n / (1 - y ^ 2) - y ^ (2 * n) / (1 - x ^ 2)) y := by
    intro y hy
    have hF := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n hy.1 hy.2
    have hpow : HasDerivAt (fun y : ℝ => y ^ m) ((m : ℝ) * y ^ (m - 1)) y :=
      hasDerivAt_pow m y
    have hterm : HasDerivAt (fun y : ℝ => c * y ^ m) (c * ((m : ℝ) * y ^ (m - 1))) y :=
      hpow.const_mul c
    have hsub := hF.sub hterm
    refine hsub.congr_deriv ?_
    have hm1 : m - 1 = 2 * n := by simp [hm]
    rw [hm1]
    have hmm : (m : ℝ) ≠ 0 := hmpos.ne'
    have hcx : (1 - x ^ 2) ≠ 0 := hc.ne'
    simp only [hcdef]
    field_simp
  have hcont : ContinuousOn G (Set.Icc 0 x) := by
    intro y hy
    have hy' : y ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> [linarith [hy.1]; linarith [hy.2]]
    exact (hG y hy').continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ interior (Set.Icc 0 x),
      HasDerivWithinAt G ((y ^ 2) ^ n / (1 - y ^ 2) - y ^ (2 * n) / (1 - x ^ 2))
        (interior (Set.Icc 0 x)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy' : y ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor <;> [linarith [hy.1]; linarith [hy.2]]
    exact (hG y hy').hasDerivWithinAt
  have hnonpos : ∀ y ∈ interior (Set.Icc 0 x),
      (y ^ 2) ^ n / (1 - y ^ 2) - y ^ (2 * n) / (1 - x ^ 2) ≤ 0 := by
    intro y hy
    rw [interior_Icc] at hy
    have hy1 : (0 : ℝ) < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hpow : 0 ≤ (y ^ 2) ^ n := by positivity
    have hle : (y ^ 2) ^ n / (1 - y ^ 2) ≤ (y ^ 2) ^ n / (1 - x ^ 2) := by
      have hyx : (1 : ℝ) - x ^ 2 ≤ 1 - y ^ 2 := by
        have : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1.le hy.2.le 2
        linarith
      gcongr
    have hpow_eq : (y ^ 2) ^ n = y ^ (2 * n) := (pow_mul y 2 n).symm
    rw [hpow_eq] at hle ⊢
    linarith
  have hanti : AntitoneOn G (Set.Icc 0 x) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x) hcont hderiv hnonpos
  have hGx : G x ≤ G 0 := hanti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  have hG0 : G 0 = 0 := by
    simp [G, F]
  have hFx : F x ≤ x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2)) := by
    have : F x ≤ c * x ^ m := by
      simp only [G, hG0] at hGx
      linarith
    refine this.trans ?_
    have hmR : (m : ℝ) = 2 * (n : ℝ) + 1 := by simp [hm]
    rw [show x ^ m = x ^ (2 * n + 1) by rw [hm]]
    rw [hcdef, hmR]
    field_simp
    rfl
  have hlog : Real.log ((1 + x) / (1 - x)) =
      2 * (F x + ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
    simp only [F]
    ring
  rw [hlog]
  have : 2 * (F x + ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤
      2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
        x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - x ^ 2))) := by
    linarith [hFx]
  refine this.trans (le_of_eq ?_)
  ring

theorem Conjectures.Goldbach.PortDirectedDyadicRationalLogBounds : (by
  classical
  exact
    ∀ {input scale : ℕ}, 2 ^ scale ≤ input → ∀ terms : ℕ,
      let logStep := fun (numerator denominator : ℕ) =>
        if numerator = denominator then ((0 : ℚ), (0 : ℚ)) else
          let y : ℚ := ((numerator : ℚ) - denominator) / (numerator + denominator)
          let series := ∑ k ∈ Finset.range terms, (2 : ℚ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
          (series, series + 2 / (2 * terms + 1) * y ^ (2 * terms + 1) / (1 - y ^ 2))
      let logTwo := logStep 2 1
      let remainder := logStep input (2 ^ scale)
      let interval := ((scale : ℚ) * logTwo.1 + remainder.1, (scale : ℚ) * logTwo.2 + remainder.2)
      (interval.1 : ℝ) ≤ Real.log (input : ℝ) ∧ Real.log (input : ℝ) ≤ (interval.2 : ℝ)) := by
  intro input scale hle terms
  intro logStep logTwo remainder interval
  have hstep : ∀ num den : ℕ, 0 < den → den ≤ num →
      ((logStep num den).1 : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
      Real.log ((num : ℝ) / (den : ℝ)) ≤ ((logStep num den).2 : ℝ) := by
    intro num den hden hdle
    by_cases heq : num = den
    · subst heq
      dsimp only [logStep]
      rw [if_pos rfl]
      constructor <;> simp [hden.ne']
    · dsimp only [logStep]
      rw [if_neg heq]
      have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have hnumR : (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast hdle
      have hsumR : (0 : ℝ) < (num : ℝ) + (den : ℝ) := by linarith
      set z : ℝ := ((num : ℝ) - (den : ℝ)) / ((num : ℝ) + (den : ℝ)) with hz
      have hz0 : 0 ≤ z := by
        rw [hz]
        exact div_nonneg (by linarith) hsumR.le
      have hz1 : z < 1 := by
        rw [hz, div_lt_one hsumR]
        linarith
      have hid : (1 + z) / (1 - z) = (num : ℝ) / (den : ℝ) := by
        rw [hz]
        field_simp [hdenR.ne']
        ring
      have hgoal : (∑ x ∈ Finset.range terms, 2 * (1 / (2 * (x : ℝ) + 1)) * z ^ (2 * x + 1)) =
          2 * (∑ i ∈ Finset.range terms, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      constructor
      · simp only [Prod.fst]
        push_cast
        rw [hgoal]
        have h := Real.sum_range_le_log_div hz0 hz1 terms
        rw [hid] at h
        linarith
      · simp only [Prod.snd]
        push_cast
        rw [show (∑ x ∈ Finset.range terms, 2 * (1 / (2 * (x : ℝ) + 1)) * z ^ (2 * x + 1)) +
              2 / (2 * (terms : ℝ) + 1) * z ^ (2 * terms + 1) / (1 - z ^ 2) =
            2 * (∑ i ∈ Finset.range terms, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
              2 * z ^ (2 * terms + 1) / ((2 * (terms : ℝ) + 1) * (1 - z ^ 2)) by
          rw [hgoal]
          have hz2 : (0 : ℝ) < 1 - z ^ 2 := by nlinarith
          have hT : (0 : ℝ) < 2 * (terms : ℝ) + 1 := by positivity
          field_simp [hz2.ne', hT.ne']]
        rw [← hid]
        exact log_div_upper_sharp hz0 hz1 terms
  have hTwo := hstep 2 1 (by norm_num) (by norm_num)
  have hRem := hstep input (2 ^ scale) (by positivity) hle
  have hlog : Real.log (input : ℝ) =
      (scale : ℝ) * Real.log 2 + Real.log ((input : ℝ) / ((2 : ℝ) ^ scale)) := by
    have h2p : Real.log ((2 : ℝ) ^ scale) = (scale : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hIn : (0 : ℝ) < (input : ℝ) := by
      have h1 : 0 < 2 ^ scale := by positivity
      have h2 : 0 < input := by omega
      exact_mod_cast h2
    have h2s : (0 : ℝ) < (2 : ℝ) ^ scale := by positivity
    have hmul : (2 : ℝ) ^ scale * ((input : ℝ) / ((2 : ℝ) ^ scale)) = (input : ℝ) := by
      field_simp
    calc Real.log (input : ℝ) =
        Real.log ((2 : ℝ) ^ scale * ((input : ℝ) / ((2 : ℝ) ^ scale))) := by rw [hmul]
      _ = Real.log ((2 : ℝ) ^ scale) + Real.log ((input : ℝ) / ((2 : ℝ) ^ scale)) :=
          Real.log_mul h2s.ne' (div_pos hIn h2s).ne'
      _ = (scale : ℝ) * Real.log 2 + Real.log ((input : ℝ) / ((2 : ℝ) ^ scale)) := by rw [h2p]
  have h1lo : (logTwo.1 : ℝ) ≤ Real.log 2 := by
    have := hTwo.1
    simpa [logTwo] using this
  have h1hi : Real.log 2 ≤ (logTwo.2 : ℝ) := by
    have := hTwo.2
    simpa [logTwo] using this
  have h2lo : (remainder.1 : ℝ) ≤ Real.log ((input : ℝ) / ((2 : ℝ) ^ scale)) := by
    have := hRem.1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  have h2hi : Real.log ((input : ℝ) / ((2 : ℝ) ^ scale)) ≤ (remainder.2 : ℝ) := by
    have := hRem.2
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  have hs : (0 : ℝ) ≤ (scale : ℝ) := by positivity
  dsimp only [interval]
  constructor
  · push_cast
    rw [hlog]
    have hm := mul_le_mul_of_nonneg_left h1lo hs
    linarith
  · push_cast
    rw [hlog]
    have hm := mul_le_mul_of_nonneg_left h1hi hs
    linarith

import Conjectures.Goldbach.Fgkmt2018ErdosLargePrimeGaps.Gaps

theorem Conjectures.Goldbach.Fgkmt2018ErdosLargePrimeGaps : (letI := Classical.propDecidable;
∃ (c_fgkmt X₀ : ℝ),
  0 < c_fgkmt ∧ 4000000 ≤ X₀ ∧
  ∀ X : ℝ, X₀ ≤ X →
    ∃ p ∈ Finset.Icc 2 ⌊X⌋₊,
      ∃ q ∈ Finset.Icc (p + 1) ⌊X⌋₊,
        p.Prime ∧ q.Prime ∧
        (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
        c_fgkmt * Real.log X * Real.log (Real.log X) *
          Real.log (Real.log (Real.log (Real.log X))) /
            Real.log (Real.log (Real.log X)) ≤
          ((q - p : ℕ) : ℝ)) := by
  classical
  obtain ⟨c, hc, hlarge⟩ := LongGapsBetweenPrimes.long_gap_theorem
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hlarge
  have h₁ := Real.tendsto_log_atTop
  have h₂ := h₁.comp h₁
  have h₃ := h₁.comp h₂
  have lev : ∀ᶠ X : ℝ in Filter.atTop,
      1 ≤ Real.log X ∧ 1 ≤ Real.log (Real.log X) ∧
        1 ≤ Real.log (Real.log (Real.log X)) := by
    filter_upwards [h₁.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      h₂.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      h₃.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with X ha hb hd
    exact ⟨ha, hb, hd⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp lev
  refine ⟨c, max 4000000 (max B T), hc, le_max_left _ _, ?_⟩
  intro X hX
  have hBT : max B T ≤ X := (le_max_right _ _).trans hX
  obtain ⟨p, q, hcon, hqX, hwidth⟩ := hB X ((le_max_left _ _).trans hBT)
  obtain ⟨hp, hq, hpq, hbetween⟩ := hcon
  have hf : q ≤ ⌊X⌋₊ := Nat.le_floor hqX
  refine ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hpq.le.trans hf⟩,
    q, Finset.mem_Icc.mpr ⟨by omega, hf⟩, hp, hq, ?_, ?_⟩
  · intro m hm
    obtain ⟨hpm, hmq⟩ := Finset.mem_Ioc.mp hm
    exact hbetween m hpm (by omega)
  · let a := Real.log X
    let b := Real.log a
    let d := Real.log b
    let e := Real.log d
    obtain ⟨ha₁, hb₁, hd₁⟩ := hT X ((le_max_right _ _).trans hBT)
    have ha : 0 ≤ a := (by linarith : 0 ≤ Real.log X)
    have hb : 0 < b := (by linarith : 0 < Real.log (Real.log X))
    have hd : 0 < d := (by linarith : 0 < Real.log (Real.log (Real.log X)))
    have he : 0 ≤ e := Real.log_nonneg hd₁
    have hdb : d ≤ b := by
      change Real.log b ≤ b
      linarith [Real.log_le_sub_one_of_pos hb]
    change c * (a * b ^ 2 * e / d ^ 2) ≤ ((q - p : ℕ) : ℝ) at hwidth
    change c * a * b * e / d ≤ ((q - p : ℕ) : ℝ)
    refine le_trans ?_ hwidth
    rw [← mul_div_assoc, div_le_div_iff₀ hd (sq_pos_of_pos hd)]
    calc
      c * a * b * e * d ^ 2 = (c * a * b * e * d) * d := by ring
      _ ≤ (c * a * b * e * d) * b := mul_le_mul_of_nonneg_left hdb (by positivity)
      _ = c * (a * b ^ 2 * e) * d := by ring

import Mathlib

theorem Conjectures.Goldbach.PortDirectedExponentialEndpointFloor : (by
  classical
  exact
    ∀ {argument : ℚ} {scale terms index : ℕ},
      0 ≤ argument → argument ≤ (scale : ℚ) → 0 < scale → 0 < terms →
      let reduced := argument / scale
      let series := ∑ k ∈ Finset.range terms, reduced ^ k / k.factorial
      let lower := series ^ scale
      let upper := (series + reduced ^ terms * (terms + 1) / ((terms.factorial : ℚ) * terms)) ^ scale
      (index : ℚ) ≤ lower → upper < (index : ℚ) + 1 →
      ⌊Real.exp (argument : ℝ)⌋₊ = index) := by
  intro argument scale terms index harg0 hargle hscale hterms
  intro reduced series lower upper hlow hup
  have hscaleR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hargR : (0 : ℝ) ≤ (argument : ℝ) := by exact_mod_cast harg0
  have hx0 : 0 ≤ (reduced : ℝ) := by
    dsimp only [reduced]
    push_cast
    exact div_nonneg hargR hscaleR.le
  have hx1 : (reduced : ℝ) ≤ 1 := by
    dsimp only [reduced]
    push_cast
    rw [div_le_one hscaleR]
    have hle : (argument : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hargle
    linarith
  have hsr : (scale : ℝ) * (reduced : ℝ) = (argument : ℝ) := by
    dsimp only [reduced]
    push_cast
    rw [mul_comm, div_mul_cancel₀ _ hscaleR.ne']
  have hseries_cast : (series : ℝ) =
      ∑ k ∈ Finset.range terms, (reduced : ℝ) ^ k / (k.factorial : ℝ) := by
    dsimp only [series]
    push_cast
    rfl
  have htail_cast : ((reduced ^ terms * (terms + 1) / ((terms.factorial : ℚ) * terms) : ℚ) : ℝ) =
      (reduced : ℝ) ^ terms * ((terms : ℝ) + 1) / ((terms.factorial : ℝ) * (terms : ℝ)) := by
    push_cast
    rfl
  have hsum_le_exp : (series : ℝ) ≤ Real.exp (reduced : ℝ) := by
    rw [hseries_cast]
    exact Real.sum_le_exp_of_nonneg hx0 terms
  have hexp_le : Real.exp (reduced : ℝ) ≤ (series : ℝ) +
      (reduced : ℝ) ^ terms * ((terms : ℝ) + 1) / ((terms.factorial : ℝ) * (terms : ℝ)) := by
    have hb := Real.exp_bound' hx0 hx1 hterms
    rw [← hseries_cast] at hb
    exact hb
  have hseries_nn : 0 ≤ (series : ℝ) := by
    rw [hseries_cast]
    apply Finset.sum_nonneg
    intro k _
    positivity
  have htail_nn : 0 ≤ (reduced : ℝ) ^ terms * ((terms : ℝ) + 1) /
      ((terms.factorial : ℝ) * (terms : ℝ)) := by positivity
  have hlower_le : (lower : ℝ) ≤ Real.exp (argument : ℝ) := by
    have hcast : (lower : ℝ) = (series : ℝ) ^ scale := by
      dsimp only [lower]
      push_cast
      rfl
    rw [hcast]
    calc (series : ℝ) ^ scale ≤ Real.exp (reduced : ℝ) ^ scale :=
          pow_le_pow_left₀ hseries_nn hsum_le_exp scale
      _ = Real.exp ((scale : ℝ) * (reduced : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (argument : ℝ) := by rw [hsr]
  have hexp_le_upper : Real.exp (argument : ℝ) ≤ (upper : ℝ) := by
    have hcast : (upper : ℝ) = ((series : ℝ) + (reduced : ℝ) ^ terms * ((terms : ℝ) + 1) /
        ((terms.factorial : ℝ) * (terms : ℝ))) ^ scale := by
      dsimp only [upper]
      push_cast
      rfl
    rw [hcast]
    have heq : Real.exp (argument : ℝ) = Real.exp (reduced : ℝ) ^ scale := by
      rw [← Real.exp_nat_mul, hsr]
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le scale
  have hlowR : (index : ℝ) ≤ Real.exp (argument : ℝ) := by
    have h : (index : ℝ) ≤ (lower : ℝ) := by exact_mod_cast hlow
    exact h.trans hlower_le
  have hupR : Real.exp (argument : ℝ) < (index : ℝ) + 1 := by
    have h : (upper : ℝ) < (index : ℝ) + 1 := by exact_mod_cast hup
    exact hexp_le_upper.trans_lt h
  exact (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨hlowR, hupR⟩

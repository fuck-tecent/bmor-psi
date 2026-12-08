import Mathlib

theorem Conjectures.Goldbach.KcDeviationArcDisjointness : (by
  classical
  exact
    ∀ (N : ℝ), 3 ≤ N → ∀ (a a' : ℤ) (v v' : ℕ), 1 ≤ v → 1 ≤ v' → (v : ℝ) ≤ 1.9 * Real.sqrt N → (v' : ℝ) ≤ 1.9 * Real.sqrt N → Nat.Coprime a.natAbs v → Nat.Coprime a'.natAbs v' → (¬ ∃ k : ℤ, (a : ℝ) / (v : ℝ) - (a' : ℝ) / (v' : ℝ) = (k : ℝ)) → ∀ (u u' : ℝ), |u| ≤ 1 / (2 * (v : ℝ) * (1.9 * Real.sqrt N)) → |u'| ≤ 1 / (2 * (v' : ℝ) * (1.9 * Real.sqrt N)) → ¬ ∃ k : ℤ, ((a : ℝ) / (v : ℝ) + u) - ((a' : ℝ) / (v' : ℝ) + u') = (k : ℝ)) := by
  intro N hN a a' v v' hv hv' hvQ hv'Q hcop hcop' hcenter u u' hu hu' hshift
  rcases hshift with ⟨k, hk⟩
  let Q : ℝ := 1.9 * Real.sqrt N
  let d : ℝ := (a : ℝ) / (v : ℝ) - (a' : ℝ) / (v' : ℝ)
  have hNpos : 0 ≤ N := by linarith
  have hsqrt : 1 < Real.sqrt N := by
    have hsquare : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hNpos
    have hsqrtnonneg := Real.sqrt_nonneg N
    nlinarith
  have hQgt1 : 1 < Q := by dsimp [Q]; nlinarith
  have hQpos : 0 < Q := by linarith
  have hvpos : 0 < (v : ℝ) := by
    have hvNat : 0 < v := by omega
    exact_mod_cast hvNat
  have hv'pos : 0 < (v' : ℝ) := by
    have hv'Nat : 0 < v' := by omega
    exact_mod_cast hv'Nat
  have hvle : (v : ℝ) ≤ Q := by simpa [Q] using hvQ
  have hv'le : (v' : ℝ) ≤ Q := by simpa [Q] using hv'Q
  have huQ : |u| ≤ 1 / (2 * (v : ℝ) * Q) := by simpa [Q] using hu
  have hu'Q : |u'| ≤ 1 / (2 * (v' : ℝ) * Q) := by simpa [Q] using hu'
  have hcenterK : d ≠ (k : ℝ) := by
    intro heq
    exact hcenter ⟨k, by simpa [d] using heq⟩
  have hdiff : d - (k : ℝ) = u' - u := by
    dsimp [d]
    linarith [hk]
  have hupper : |d - (k : ℝ)| ≤
      1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v' : ℝ) * Q) := by
    rw [hdiff]
    calc
      |u' - u| ≤ |u'| + |u| := by simpa using abs_sub_le u' 0 u
      _ ≤ 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v' : ℝ) * Q) := by linarith [huQ, hu'Q]
  by_cases hvEq : v = v'
  · subst v'
    let cross : ℤ := a - a' - k * (v : ℤ)
    have hcrossFactor : (cross : ℝ) = (d - (k : ℝ)) * (v : ℝ) := by
      dsimp [cross, d]
      push_cast
      field_simp [ne_of_gt hvpos]
    have hcrossNe : cross ≠ 0 := by
      intro hzero
      have hzeroR : (cross : ℝ) = 0 := by exact_mod_cast hzero
      rw [hcrossFactor] at hzeroR
      rcases mul_eq_zero.mp hzeroR with hgap | hvzero
      · exact hcenterK (by linarith)
      · exact (ne_of_gt hvpos) hvzero
    have hcrossAbs : (1 : ℝ) ≤ |(cross : ℝ)| := by
      exact_mod_cast Int.one_le_abs hcrossNe
    have hsep : 1 / (v : ℝ) ≤ |d - (k : ℝ)| := by
      have hquot : d - (k : ℝ) = (cross : ℝ) / (v : ℝ) := by
        rw [hcrossFactor]
        field_simp [ne_of_gt hvpos]
      rw [hquot, abs_div, abs_of_pos hvpos]
      exact (div_le_div_iff_of_pos_right hvpos).2 hcrossAbs
    have hrad : 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v : ℝ) * Q) < 1 / (v : ℝ) := by
      rw [show 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v : ℝ) * Q) =
        1 / ((v : ℝ) * Q) by
          field_simp [ne_of_gt hvpos, ne_of_gt hQpos]
          ring]
      field_simp [ne_of_gt hvpos, ne_of_gt hQpos]
      nlinarith [mul_pos hvpos (sub_pos.mpr hQgt1)]
    linarith
  · have hvNe : v ≠ v' := hvEq
    have hsum : (v : ℝ) + (v' : ℝ) < 2 * Q := by
      rcases lt_or_gt_of_ne hvNe with hlt | hgt
      · have hltR : (v : ℝ) < (v' : ℝ) := by exact_mod_cast hlt
        linarith
      · have hgtR : (v' : ℝ) < (v : ℝ) := by exact_mod_cast hgt
        linarith
    let cross : ℤ := a * (v' : ℤ) - a' * (v : ℤ) -
      k * (v : ℤ) * (v' : ℤ)
    have hcrossFactor : (cross : ℝ) =
        (d - (k : ℝ)) * ((v : ℝ) * (v' : ℝ)) := by
      dsimp [cross, d]
      push_cast
      field_simp [ne_of_gt hvpos, ne_of_gt hv'pos]
    have hcrossNe : cross ≠ 0 := by
      intro hzero
      have hzeroR : (cross : ℝ) = 0 := by exact_mod_cast hzero
      rw [hcrossFactor] at hzeroR
      rcases mul_eq_zero.mp hzeroR with hgap | hden
      · exact hcenterK (by linarith)
      · exact (ne_of_gt (mul_pos hvpos hv'pos)) hden
    have hcrossAbs : (1 : ℝ) ≤ |(cross : ℝ)| := by
      exact_mod_cast Int.one_le_abs hcrossNe
    have hsep : 1 / ((v : ℝ) * (v' : ℝ)) ≤ |d - (k : ℝ)| := by
      have hquot : d - (k : ℝ) =
          (cross : ℝ) / ((v : ℝ) * (v' : ℝ)) := by
        rw [hcrossFactor]
        field_simp [ne_of_gt hvpos, ne_of_gt hv'pos]
      rw [hquot, abs_div, abs_of_pos (mul_pos hvpos hv'pos)]
      exact (div_le_div_iff_of_pos_right (mul_pos hvpos hv'pos)).2 hcrossAbs
    have hrad : 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v' : ℝ) * Q) <
        1 / ((v : ℝ) * (v' : ℝ)) := by
      rw [show 1 / (2 * (v : ℝ) * Q) + 1 / (2 * (v' : ℝ) * Q) =
        ((v : ℝ) + (v' : ℝ)) / (2 * (v : ℝ) * (v' : ℝ) * Q) by
          field_simp [ne_of_gt hvpos, ne_of_gt hv'pos, ne_of_gt hQpos]
          ring]
      rw [show 1 / ((v : ℝ) * (v' : ℝ)) =
        (2 * Q) / (2 * (v : ℝ) * (v' : ℝ) * Q) by
          field_simp [ne_of_gt hvpos, ne_of_gt hv'pos, ne_of_gt hQpos]]
      exact (div_lt_div_iff_of_pos_right (by positivity)).2 hsum
    linarith

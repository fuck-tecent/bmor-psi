import Mathlib

theorem Conjectures.Goldbach.LiuPcAtwin : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    0 < twin) := by
  intro twin S
  have key : 0 < twin := by
    have hpos : ∀ p : ℕ, 0 < (if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1) := by
      intro p
      split_ifs with h
      · have h3 : (3:ℝ) ≤ p := by exact_mod_cast h.2
        have h4 : (4:ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith
        have h5 : 1/((p:ℝ)-1)^2 ≤ 1/4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      · exact one_pos
    have hg : Summable (fun p : ℕ => (if p.Prime ∧ 2 < p then -(1/((p : ℝ)-1)^2) else 0)) := by
      have hs : Summable (fun n : ℕ => 4 * (1 / (n:ℝ)^2)) :=
        (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 4
      refine Summable.of_norm_bounded hs ?_
      intro p
      split_ifs with h
      · have h3 : (3:ℝ) ≤ p := by exact_mod_cast h.2
        have hp1 : 0 < ((p:ℝ)-1)^2 := by nlinarith
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        rw [mul_one_div, div_le_div_iff₀ hp1 (by positivity)]
        nlinarith
      · simp
    have hl : Summable (fun p : ℕ => Real.log (if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1)) := by
      refine (Real.summable_log_one_add_of_summable hg).congr ?_
      intro p
      split_ifs <;> simp [sub_eq_add_neg]
    have := Real.rexp_tsum_eq_tprod hpos hl
    show 0 < ∏' p : ℕ, (if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1)
    rw [← this]
    exact Real.exp_pos _
  exact key


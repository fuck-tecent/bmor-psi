import Mathlib

theorem Conjectures.Goldbach.LiuPcAeven : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 0<n → Even n → c ≤ S n) := by
  intro twin S
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1/((p : ℝ)-1)^2 else 0
  have hs : Summable f := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_nonneg_of_le ?_ ?_
    · intro n
      unfold f
      split <;> positivity
    · intro n
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      split
      · exact le_rfl
      · positivity
  have hp (p : ℕ) : 0 < 1 + -f p := by
    unfold f
    split
    · next h =>
      have h2 : (2:ℝ) < p := by exact_mod_cast h.2
      have hsq : 1 < ((p:ℝ)-1)^2 := by nlinarith
      rw [← sub_eq_add_neg]
      exact sub_pos.mpr ((div_lt_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr hsq)
    · norm_num
  have ht : 0 < twin := by
    have hprod := Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs.neg)
    have heq : twin = ∏' p : ℕ, (1 + -f p) := by
      apply tprod_congr
      intro p
      unfold f
      split <;> simp [sub_eq_add_neg]
    rw [heq, ← hprod]
    exact Real.exp_pos _
  have hS (n : ℕ) (he : Even n) : 2*twin ≤ S n := by
    unfold S
    rw [ite_eq_left he]
    apply le_mul_of_one_le_right (by positivity)
    apply Finset.one_le_prod₀
    intro p _
    split
    · next h =>
      have h2 : (2:ℝ) < p := by exact_mod_cast h
      exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
    · exact le_rfl
  exact ⟨2*twin, by positivity, fun n _ he => hS n he⟩

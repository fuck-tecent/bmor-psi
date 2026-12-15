import Mathlib

theorem Conjectures.Goldbach.Wave15Jitter : (by
  classical
  exact
    ∀ (m : ℕ) (w : ℂ), 3 ≤ m → IsPrimitiveRoot w m →
    let I := Finset.range m
    let P := fun j : ℕ => Nat.Prime (2*j+1)
    let F := fun k : ℕ => ∑ j ∈ I, if P j then w^(j*k) else 0
    let R := (I.filter (fun j => P j ∧ P (m-1-j))).card
    let A := fun G : ℕ → ℂ => (∑ k ∈ I, w^k * (G k)^2)/(m : ℂ)
    ∀ u : ℕ → ℂ, (∀ k ∈ I, ‖u k‖ = 1 ∧ ‖u k - w^k‖ ≤ 1/(8*(m : ℝ)^3)) →
     (∑ k ∈ I, ‖(∑ j ∈ I, if P j then (u k)^j else 0) - F k‖^2) ≤ 1/64) := by
  classical
  intro m w hm hw I P F R A u hu
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp : (0 : ℝ) < m := by linarith
  have hw' := Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one (by omega)
  let d : ℝ := 1/(8*(m : ℝ)^3)
  have hd : 0 ≤ d := by unfold d; positivity
  have hc : I.card = m := Finset.card_range _
  refine le_trans (b := ∑ _k ∈ I, ((m : ℝ) * (m * d))^2) (Finset.sum_le_sum ?_) ?_
  · intro k hk
    obtain ⟨ha,hb⟩ := hu k hk
    have hv : ‖w^k‖ = 1 := by simp [norm_pow, hw']
    have h : ∀ j : ℕ, ‖u k ^ j - (w^k)^j‖ ≤ j * d := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show u k ^ (j+1) - (w^k)^(j+1) =
          (u k ^ j - (w^k)^j) * u k + (w^k)^j * (u k - w^k) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow (w^k), hv, one_pow, ha, mul_one, one_mul,
          Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih hb
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    unfold F
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ I, (m : ℝ) * d := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hjp : P j
        · simp only [if_pos hjp, mul_comm j k, pow_mul]
          exact (h j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
            (Finset.mem_range.mp hj).le) hd)
        · simp only [if_neg hjp, sub_self, norm_zero]
          positivity
      _ = _ := by rw [Finset.sum_const, hc, nsmul_eq_mul]
  · rw [Finset.sum_const, hc, nsmul_eq_mul]
    unfold d
    field_simp
    <;> nlinarith


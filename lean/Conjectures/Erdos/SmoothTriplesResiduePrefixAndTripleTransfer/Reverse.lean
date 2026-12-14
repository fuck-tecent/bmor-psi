import Mathlib

namespace ST

theorem reverse (x : ℕ → ℤ) (hx : ∀ n, x n=0 ∨ x n=1) (hz : x 0=0) (M r h : ℕ)
    (hr : r<12) (hh : h≤10) :
    |(∑ n ∈ Finset.Icc 1 M, if n % 12=r then x n*x (n-h) else 0) -
      (∑ n ∈ Finset.Icc 1 M, if n % 12=(r+12-h) % 12 then x n*x (n+h) else 0)| ≤ (h:ℤ) := by
  let S := Finset.Icc 1 M
  let T := Finset.Icc 1 (M-h)
  let F (n : ℕ) : ℤ := if n % 12=(r+12-h) % 12 then x n*x (n+h) else 0
  have sub : T ⊆ S := Finset.Icc_subset_Icc (le_refl _) (Nat.sub_le _ _)
  have eq : (∑ n ∈ Finset.Icc 1 M, if n % 12=r then x n*x (n-h) else 0) =
      ∑ n ∈ T, F n := by
    let U := S.filter fun n => h < n
    calc
      _ = ∑ n ∈ U, if n % 12=r then x n*x (n-h) else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hn
        have hs : i ≤ h := le_of_not_gt fun hlt => hn (Finset.mem_filter.mpr ⟨hi,hlt⟩)
        simp [Nat.sub_eq_zero_of_le hs, hz]
      _ = _ := by
        symm
        apply Finset.sum_bij (fun n _ => n+h)
        · intro n hn
          obtain ⟨a,b⟩ := Finset.mem_Icc.mp hn
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),by omega⟩
        · intro i _ j _ he
          omega
        · intro n hn
          obtain ⟨a,b⟩ := Finset.mem_filter.mp hn
          obtain ⟨c,d⟩ := Finset.mem_Icc.mp a
          exact ⟨n-h,Finset.mem_Icc.mpr (by omega),by omega⟩
        · intro n _
          have e : n % 12=(r+12-h) % 12 ↔ (n+h) % 12=r := by omega
          simp only [F, e, Nat.add_sub_cancel, mul_comm]
  rw [eq]
  change |(∑ n ∈ T, F n) - ∑ n ∈ S, F n| ≤ _
  rw [← Finset.sum_sdiff sub, abs_sub_comm, add_sub_cancel_right]
  calc
    _ ≤ ∑ n ∈ S \ T, |F n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S \ T, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro n _
      unfold F
      split
      · rcases hx n with e|e <;> rcases hx (n+h) with g|g <;> simp [e,g]
      · simp
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset sub]
      simp only [S,T,Nat.card_Icc]
      omega

end ST

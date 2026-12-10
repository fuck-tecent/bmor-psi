import Mathlib

/- Elementary finite Euler-product estimate by an explicit telescoping sum.
No infinite prime sum, prime number theorem, or sieve estimate is assumed. -/
noncomputable section
namespace KcNpcShift

private theorem reciprocal_pair_telescope (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2] <;> ring

/-- Distinct integer moduli at least two have inverse-square sum at most one. -/
theorem finite_moduli_inverse_square_sum_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (hm : ∀ i, 2 ≤ m i) (hinj : Function.Injective m) :
    (∑ i, 1 / (m i : ℝ) ^ 2) ≤ 1 := by
  classical
  let f (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  let N : ℕ := Finset.univ.sup m
  have hfinj : Function.Injective (fun i => m i - 2) := by
    intro i j h
    apply hinj
    have hi := hm i
    have hj := hm j
    change m i - 2 = m j - 2 at h
    omega
  have hsub : (Finset.univ.image (fun i => m i - 2)) ⊆ Finset.range N := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_range.mpr
    have hle : m i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hi := hm i
    omega
  calc
    _ ≤ ∑ i, f (m i - 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (2 : ℝ) ≤ m i := by exact_mod_cast hm i
      have hpos : 0 < ((m i : ℝ) - 1) * (m i : ℝ) :=
        mul_pos (by linarith) (by linarith)
      have hle : ((m i : ℝ) - 1) * (m i : ℝ) ≤ (m i : ℝ) ^ 2 := by nlinarith
      have he : (m i : ℝ) = ((m i - 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (Nat.sub_add_cancel (hm i)).symm
      calc
        _ ≤ 1 / (((m i : ℝ) - 1) * (m i : ℝ)) :=
          one_div_le_one_div_of_le hpos hle
        _ = f (m i - 2) := by
          dsimp [f]
          rw [he]
          congr 1 <;> ring
    _ = ∑ n ∈ Finset.univ.image (fun i => m i - 2), f n := by
      rw [Finset.sum_image (fun i _ j _ h => hfinj h)]
    _ ≤ ∑ n ∈ Finset.range N, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by dsimp [f]; positivity)
    _ = 1 - 1 / ((N : ℝ) + 1) := reciprocal_pair_telescope N
    _ ≤ 1 := by
      have hn : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
      linarith

/-- The entire finite Euler product has an absolute bound independent of its size. -/
theorem finite_moduli_euler_product_le_exp_four
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (hm : ∀ i, 2 ≤ m i) (hinj : Function.Injective m) :
    (∏ i, (1 + 4 / (m i : ℝ) ^ 2)) ≤ Real.exp 4 := by
  calc
    _ ≤ Real.exp (∑ i, 4 / (m i : ℝ) ^ 2) :=
      Real.prod_one_add_le_exp_sum Finset.univ (fun i => by positivity)
    _ = Real.exp (4 * ∑ i, 1 / (m i : ℝ) ^ 2) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsum := finite_moduli_inverse_square_sum_le_one m hm hinj
      linarith)

end KcNpcShift

import Conjectures.TwinPrimes.GouRatiosFixedShifts.OddShift

open Filter Finset Real ArithmeticFunction
namespace GouFixed
noncomputable section

def count (h : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ range (⌊X⌋₊+1), vonMangoldt n * vonMangoldt (n+h)

theorem count_nonneg (h : ℕ) (X : ℝ) : 0 ≤ count h X :=
  sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

theorem count_mono (h : ℕ) : Monotone (count h) := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (Nat.floor_mono hxy)))
  exact fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

theorem sharp_of_shell_bound (h : ℕ) (s κ d : ℝ) (hk : 1<κ) (hd : 0<d)
    {A T : ℝ}
    (shell : ∀ Y : ℝ, T≤Y →
      |count h (κ*Y)-count h Y - s*(κ*Y-Y)| ≤ A*Y^d) :
    ∃ C X₀ : ℝ, 0<C ∧ 2≤X₀ ∧ ∀ X : ℝ, X₀≤X → |count h X-X*s| ≤ C*X^d := by
  let K := max (max (max 1 T) (1/(κ-1))) 2
  have hK1 : 1 ≤ K := (le_max_left 1 T).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hKT : T ≤ K := (le_max_right 1 T).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hKg : 1/(κ-1) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk0 := zero_lt_one.trans hk
  have hkd : 1 < κ^d := Real.one_lt_rpow hk hd
  let R := κ*K
  let B := count h R + R*|s|
  let C := max (B+1) (A/(κ^d-1))
  have hR : 0 ≤ R := mul_nonneg hk0.le (zero_le_one.trans hK1)
  have hB : 0 ≤ B := add_nonneg (count_nonneg ..) (mul_nonneg hR (abs_nonneg _))
  have hC : 0<C := lt_of_lt_of_le (by linarith : 0<B+1) (le_max_left _ _)
  have hCA : A ≤ C*(κ^d-1) := (div_le_iff₀ (sub_pos.mpr hkd)).mp (le_max_right _ _)
  have step (n : ℕ) : ∀ X : ℝ, ⌊X⌋₊=n → 1 ≤ X → |count h X-X*s| ≤ C*X^d := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hn hx
      by_cases hXR : X≤R
      · have hle : |count h X-X*s| ≤ B := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (count_nonneg ..), abs_mul, abs_of_nonneg (zero_le_one.trans hx)]
          exact add_le_add (count_mono h hXR) (mul_le_mul_of_nonneg_right hXR (abs_nonneg s))
        exact hle.trans ((show B ≤ C from (by linarith : B ≤ B+1).trans (le_max_left _ _)).trans
          (le_mul_of_one_le_right hC.le (Real.one_le_rpow hx hd.le)))
      · let Y := X/κ
        have hyx : κ*Y=X := by dsimp [Y]; field_simp
        have hy : K≤Y := (le_div_iff₀ hk0).mpr (by dsimp [R] at hXR; linarith)
        have hdiff : Y+1 ≤ X := by
          have h := (div_le_iff₀ (sub_pos.mpr hk)).mp (hKg.trans hy)
          nlinarith only [h,hyx]
        have hfl : ⌊Y⌋₊ < n := by
          rw [← hn]
          have h := Nat.floor_mono hdiff
          rwa [Nat.floor_add_one (zero_le_one.trans (hK1.trans hy))] at h
        have hind := ih ⌊Y⌋₊ hfl Y rfl (hK1.trans hy)
        have H := shell Y (hKT.trans hy)
        rw [hyx] at H
        have he : count h X-X*s = (count h X-count h Y-s*(X-Y))+(count h Y-Y*s) := by ring
        rw [he]
        calc _ ≤ _ := abs_add_le _ _
             _ ≤ A*Y^d + C*Y^d := add_le_add H hind
             _ ≤ C*X^d := by
               rw [← hyx, Real.mul_rpow hk0.le (zero_le_one.trans (hK1.trans hy))]
               nlinarith only [mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (zero_le_one.trans (hK1.trans hy)) d)]
  exact ⟨C,2,hC,le_rfl,fun X hX => step ⌊X⌋₊ X rfl (by linarith)⟩

end
end GouFixed

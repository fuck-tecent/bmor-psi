import Mathlib

private theorem liuWeight_zero {W : ℝ → ℂ} (hW : tsupport W ⊆ Set.Ioo 0 1)
    {x y : ℝ} (hxy : 2 ≤ x + y) : W x * star (W y) = 0 := by
  by_cases hx : W x = 0
  · rw [hx, zero_mul]
  have hx' : x < 1 := (hW (subset_tsupport W hx)).2
  have hy : W y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hy'
    have hlt : y < 1 := (hW hy').2
    linarith only [hx', hlt, hxy]
  rw [hy, star_zero, mul_zero]

private theorem liuD_zero {W : ℝ → ℂ} (hW : tsupport W ⊆ Set.Ioo 0 1)
    {y : ℝ} (hy : 2 ≤ y) :
    (∫ u in (0 : ℝ)..y, W u * star (W (y - u))) = 0 := by
  have hf : (fun u : ℝ => W u * star (W (y - u))) = (fun _ : ℝ => (0 : ℂ)) := by
    funext u
    apply liuWeight_zero hW
    linarith only [hy]
  rw [hf, intervalIntegral.integral_zero]

private theorem liuR_zero (V : ℕ → ℝ) {W : ℝ → ℂ} (hW : tsupport W ⊆ Set.Ioo 0 1)
    {n h : ℕ} (hn : 0 < (n : ℝ)) (hh : 2 * n ≤ h) :
    (∑ m ∈ Finset.Icc 1 (h - 1), (V m : ℂ) * V (h - m) * W (m / (n : ℝ)) *
      star (W ((h - m : ℕ) / (n : ℝ)))) = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have hmh : m ≤ h := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le _ _)
  have hxy : 2 ≤ (m : ℝ) / n + ((h - m : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hmh, ← add_div, add_sub_cancel, le_div_iff₀ hn]
    exact_mod_cast hh
  rw [mul_assoc, liuWeight_zero hW hxy, mul_zero]

theorem Conjectures.Goldbach.LiuSmoothCdiagonal : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let B := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else R W X (k*n)
    let U := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)
    let Agg := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n → ∀ X : ℝ, 1≤X → X≤(n:ℝ)^2 →
      ‖B W X n-(X:ℂ)*U W X n‖ ≤ C*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε)
    let Diag := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n →
      ‖R W n n - (n:ℂ)*S n*D W 1‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε)
    Agg → Diag) := by
  classical
  intro twin S V R Good Small D _J B U Agg Diag hAgg W hW ε hε
  obtain ⟨C, hC, M, hM⟩ := hAgg W hW.1 ε hε
  refine ⟨C, hC, max M 1, ?_⟩
  intro n hn
  obtain ⟨hMn, hn1⟩ := max_le_iff.mp hn
  have hn0 : n ≠ 0 := by omega
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hnR
  have h := hM n hMn n hnR (le_self_pow₀ hnR (by decide))
  have hB : B W n n = R W n n := by
    unfold B
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      split
      · rfl
      · have hk2 : 2 ≤ k := by omega
        exact liuR_zero V hW.2 hnpos (Nat.mul_le_mul_right n hk2)
  have hU : U W n n = (S n : ℂ) * D W 1 := by
    unfold U
    rw [tsum_eq_single 1]
    · simp [hn0]
    · intro k hk
      split
      · rfl
      · have hk2 : 2 ≤ k := by omega
        refine mul_eq_zero.mpr (Or.inr ?_)
        apply liuD_zero hW.2
        apply (le_div_iff₀ hnpos).2
        exact_mod_cast Nat.mul_le_mul_right n hk2
  have he : (3 : ℝ) / 2 + (-1 + ε) = 1 / 2 + ε := by ring
  rw [hB, hU, mul_assoc C, ← Real.rpow_add hnpos, he] at h
  rw [mul_assoc (n : ℂ)]
  exact h

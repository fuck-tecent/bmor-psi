import Mathlib

theorem Conjectures.Goldbach.LiuSmoothAcollapse : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    ∀ W, Small W → ∀ n : ℕ, 0<n → H W n n = -(S n:ℂ)*D W 1) := by
  intro twin S Good Small D J H W hw n hn
  have dz (y : ℝ) (hy : 2 ≤ y) : D W y = 0 := by
    have hz (x : ℝ) (hx : 1 ≤ x) : W x = 0 := by
      by_contra h
      exact (hw.2 (subset_tsupport W h)).2.not_ge hx
    unfold D
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro u _
    by_cases hu : 1 ≤ u
    · rw [hz u hu, zero_mul]
    rw [hz (y-u) (by linarith),star_zero,mul_zero]
  have jz (y : ℝ) (hy : 1 ≤ y) : J W y = 0 := by
    unfold J
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    have ht : W (u+y) = 0 := by
      by_contra h
      have hh := hw.2 (subset_tsupport W h)
      change 0 < u at hu
      linarith [hh.2]
    rw [ht,zero_mul]
  have ee (k : ℕ) : (k:ℝ)*n/n = k := mul_div_cancel_right₀ _ (by positivity)
  unfold H
  rw [tsum_eq_single 1]
  · simp [div_self (by positivity : (n:ℝ) ≠ 0), jz 1 le_rfl]
  intro k hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hu : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  simp [hk0,ee,dz k hu,jz k (by linarith)]

import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.NtqStability : (by
  classical
  exact
    ∀ A B C ε : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 ≤ ε → ε < 1/256 →
    let L := fun Q : ℝ → ℝ → ℝ => A*(Q 2 0)^2+B*(Q 0 2)^2+C*(Q 1 1)^2+ε*(Q 2 2)^2
    ∃ a b c : ℝ, ∀ u v : ℝ, L (fun x y => (1+a*x)*(1+b*y)+c*x*y) < L (fun x y => (1+u*x)*(1+v*y))) := by
  intro A B C ε hA hB hC he ht L
  refine ⟨-1/2, -1/2, -1/4, ?_⟩
  intro u v
  unfold L
  norm_num
  have bound (D x : ℝ) (h : 1 ≤ D) : x^2 ≤ D*x^2 :=
    le_mul_of_one_le_left (sq_nonneg x) h
  have hx := bound A (1+u*2) hA
  have hy := bound B (1+v*2) hB
  have hz := bound C ((1+u)*(1+v)) hC
  have hw := mul_nonneg he (sq_nonneg ((1+u*2)*(1+v*2)))
  by_contra! H
  have small : (1+u*2)^2 + (1+v*2)^2 + ((1+u)*(1+v))^2 < 1/256 := by
    linarith only [hx, hy, hz, hw, ht, H]
  have low (x : ℝ) (h : (1+x*2)^2 < 1/256) : 1/4 ≤ 1+x := by
    nlinarith only [h, sq_nonneg (1+x*2+1/2)]
  have hu := low u (by linarith only [small, sq_nonneg (1+v*2), sq_nonneg ((1+u)*(1+v))])
  have hv := low v (by linarith only [small, sq_nonneg (1+u*2), sq_nonneg ((1+u)*(1+v))])
  have hp := mul_le_mul hu hv (by norm_num) (by linarith only [hu])
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4*(1/4)) hp 2
  linarith only [small, hs, sq_nonneg (1+u*2), sq_nonneg (1+v*2)]

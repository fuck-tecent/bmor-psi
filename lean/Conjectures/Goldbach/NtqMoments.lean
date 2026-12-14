import Mathlib

theorem Conjectures.Goldbach.NtqMoments : (by
  classical
  exact
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    ∀ (s : Finset ℕ) (t : ℕ → ℕ) (a b : ℝ),
    let M := fun j : ℕ => ∑ i ∈ s, (t i : ℝ)^j
    (∑ i ∈ s, W (t i) (1+a*(t i)+b*(t i:ℝ)^2)) =
    M 0 + (2*a-1)*M 1 + (a^2+2*b-2*a)*M 2 + (2*a*b-a^2-2*b)*M 3 + (b^2-2*a*b)*M 4 - b^2*M 5) := by
  intro W s t a b M
  simp only [M, W, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

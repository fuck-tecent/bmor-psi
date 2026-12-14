import Mathlib

namespace Tr

theorem size (L A B C N : ℕ) (hl : 0 < L) (ha : 0 < A) :
    ∃ T M : ℕ, 0 < T ∧ M.Prime ∧ N ≤ M ∧ L < M ∧
      6*(A*T^2+B*T) < M ∧ (∀ x t : ℕ, x < M/(4*L) → t < T → L*x+A*t^2+B*t+C < M) ∧
      10000*(M:ℝ)/(T:ℝ)^2 ≤ 240000*(A:ℝ) := by
  let T := B+C+N+L+1
  have ht : 0 < T := by dsimp [T]; omega
  let H := 12*A*T^2
  have ht2 : T ≤ T^2 := Nat.le_self_pow (by decide) _
  have hat : T^2 ≤ A*T^2 := Nat.le_mul_of_pos_left _ ha
  have hh : H = 12*(A*T^2) := by dsimp [H];ring
  have hn : N ≤ T := by dsimp [T];omega
  have hlt : L ≤ T := by dsimp [T];omega
  have hc : C ≤ T := by dsimp [T];omega
  have hb : B*T ≤ T^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by dsimp [T];omega)
  obtain ⟨M,hm,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul H (by omega)
  refine ⟨T,M,ht,hm,by omega,by omega,by omega,?_,?_⟩
  · intro x t hxt htt
    have hx : x*(4*L) < M := (Nat.mul_lt_mul_of_pos_right hxt (by positivity : 0 < 4*L)).trans_le
      (Nat.div_mul_le_self _ _)
    have h1 : A*t^2 ≤ A*T^2 := by gcongr
    have h2 : B*t ≤ B*T := Nat.mul_le_mul_left _ htt.le
    rw [show x*(4*L) = 4*(L*x) by ring] at hx
    omega
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < (T:ℝ)^2)]
    have : (M:ℝ) ≤ 2*(12*(A:ℝ)*(T:ℝ)^2) := by exact_mod_cast hhi
    linarith

end Tr

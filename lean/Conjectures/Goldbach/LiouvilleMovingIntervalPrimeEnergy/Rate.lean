import Mathlib

namespace MovingPrime

open Filter

private theorem log_rate (C ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (X:ℝ) ∧
      (24*C^2 + 64) * Real.log (X:ℝ)^4 ≤ ε * (X:ℝ)^(1/4:ℝ) := by
  have hd : 0 < 24*C^2 + 64 := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (4:ℝ)
    (by norm_num : (0:ℝ) < 1/4)).bound (div_pos he hd)
  have t : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually h, (Real.tendsto_log_atTop.comp t).eventually
    (eventually_ge_atTop 1)] with X hx hl
  refine ⟨hl, ?_⟩
  change ‖Real.log (X:ℝ) ^ (4:ℝ)‖ ≤ ε / (24*C^2 + 64) * ‖(X:ℝ) ^ (1/4:ℝ)‖ at hx
  rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm] at hx
  exact hx

private theorem estimate_rate (Q L R C ε K M : ℝ)
    (hq : 1 ≤ Q) (hl : 1 ≤ L) (hr : 0 ≤ R) (rl : R ≤ L)
    (hc : 0 < C) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (k : K+1 ≤ 3*Q) (m : M ≤ 2*Q^3)
    (small : (24*C^2 + 64) * L^4 ≤ ε * Q) :
    L^2 * (8*(K+1)*(Q^4*(C*Q^3*R)^2) + 16*Q^4*M^2) ≤ ε*(Q^4)^3 := by
  have ql : 1 ≤ Q*L^2 := one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hl)
  calc
    _ ≤ L^2 * (8*(3*Q)*(Q^4*(C*Q^3*L)^2) + 16*Q^4*(2*Q^3)^2) := by gcongr
    _ = 24*C^2*L^4*Q^11 + 64*L^2*Q^10 := by ring
    _ ≤ 24*C^2*L^4*Q^11 + 64*L^2*Q^10*(Q*L^2) :=
      by linarith only [le_mul_of_one_le_right (show 0 ≤ 64*L^2*Q^10 by positivity) ql]
    _ = ((24*C^2+64) * L^4) * Q^11 := by ring
    _ ≤ (ε*Q) * Q^11 := mul_le_mul_of_nonneg_right small (by positivity)
    _ = ε*(Q^4)^3 := by ring

theorem rate (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ K M : ℕ, 0 < M ∧ X ≤ K*M ∧
      Real.log (X:ℝ)^2 * (8*((K:ℝ)+1)*((X:ℝ)*(C*(X:ℝ)^(3/4:ℝ)*
        Real.log (X:ℝ)^(3/4:ℝ))^2) + 16*(X:ℝ)*(M:ℝ)^2) ≤ ε*(X:ℝ)^3 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),log_rate C ε he] with X hX h
  let Q := (X:ℝ) ^ (1/4:ℝ)
  have hq : 1 ≤ Q := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  have q3 : Q^3 = (X:ℝ)^(3/4:ℝ) := by
    unfold Q
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  have q4 : Q^4 = (X:ℝ) := by
    unfold Q
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  let K := ⌊Q⌋₊ + 1
  let M := ⌊Q^3⌋₊ + 1
  refine ⟨K,M,Nat.succ_pos _,?_,?_⟩
  · have k : Q ≤ (K:ℝ) := by simpa [K] using (Nat.lt_floor_add_one Q).le
    have m : Q^3 ≤ (M:ℝ) := by simpa [M] using (Nat.lt_floor_add_one (Q^3)).le
    have e : (X:ℝ) ≤ (K:ℝ)*M := by
      rw [← q4, show Q^4 = Q * Q^3 by ring]
      gcongr
    exact_mod_cast e
  have k : (K:ℝ)+1 ≤ 3*Q := by
    unfold K
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ Q)]
  have m : (M:ℝ) ≤ 2*Q^3 := by
    unfold M
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ Q^3), one_le_pow₀ hq (n:=3)]
  have hl := h.1
  have r : Real.log (X:ℝ)^(3/4:ℝ) ≤ Real.log (X:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have w := estimate_rate Q _ _ C ε K M hq hl (by positivity) r hc
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) k m h.2
  rw [q4, q3] at w
  exact w

end MovingPrime

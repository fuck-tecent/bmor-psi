import Mathlib

namespace RectangleScaleLogs

theorem K_upper {K M : ℕ} (h : K^3 < (M+1)^25) : K ≤ (M+1)^9 := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (Nat.zero_le _)
  have hpow : (M+1)^25 ≤ (M+1)^27 := pow_le_pow_right₀ (by omega) (by decide)
  calc
    _ ≤ (M+1)^25 := h.le
    _ ≤ _ := hpow
    _ = _ := by ring

theorem three_scale_bounds {K M : ℕ} (hM : 1 ≤ M) (h : K^3 < (M+1)^25) :
    M+K ≤ (4*M)^10 ∧ M^2 ≤ (4*M)^10 ∧ 0 < M+K := by
  have hu := K_upper h
  have hq : M+1 ≤ 4*M := by omega
  have hq1 : 1 ≤ 4*M := by omega
  have hK : K ≤ (4*M)^9 := hu.trans (Nat.pow_le_pow_left hq 9)
  have hM9 : M ≤ (4*M)^9 := by
    calc
      M ≤ 4*M := by omega
      _ = (4*M)^1 := (pow_one _).symm
      _ ≤ (4*M)^9 := pow_le_pow_right₀ hq1 (by decide)
  refine ⟨?_,?_,by omega⟩
  · calc
      _ ≤ (4*M)^9+(4*M)^9 := Nat.add_le_add hM9 hK
      _ = 2*(4*M)^9 := by ring
      _ ≤ (4*M)*(4*M)^9 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · calc
      _ ≤ (4*M)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := pow_le_pow_right₀ hq1 (by decide)

theorem log_dyadic_bound {M n : ℕ} (hM : 1 ≤ M) (hn : 0 < n) (hu : n ≤ (4*M)^10) :
    ((Nat.log 2 n+1:ℕ):ℝ) ≤ (11/Real.log 2)*Real.log (4*(M:ℝ)) := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0:ℝ) < 4*(M:ℝ) := by positivity
  have hpow := Nat.pow_log_le_self 2 hn.ne'
  have hpw : (2:ℝ)^(Nat.log 2 n) ≤ (4*(M:ℝ))^10 := by exact_mod_cast hpow.trans hu
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n)) hpw
  rw [Real.log_pow,Real.log_pow] at hlog
  have h2 : Real.log 2 ≤ Real.log (4*(M:ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast
  apply le_of_mul_le_mul_right _ hL2
  calc
    _ = (Nat.log 2 n:ℝ)*Real.log 2+Real.log 2 := by ring
    _ ≤ 10*Real.log (4*(M:ℝ))+Real.log (4*(M:ℝ)) :=
      (add_le_add (by simpa only [Nat.cast_ofNat] using hlog) h2)
    _ = 11*Real.log (4*(M:ℝ)) := by ring
    _ = _ := by field_simp

theorem frozen_log_controls {K M : ℕ} (hM : 1 ≤ M) (hs : K^3 < (M+1)^25) :
    ((Nat.log 2 (M+K)+1:ℕ):ℝ) ≤ (11/Real.log 2)*Real.log (4*(M:ℝ)) ∧
    ((Nat.log 2 (M^2)+1:ℕ):ℝ) ≤ (11/Real.log 2)*Real.log (4*(M:ℝ)) := by
  obtain ⟨h1,h2,h3⟩ := three_scale_bounds hM hs
  exact ⟨log_dyadic_bound hM h3 h1,log_dyadic_bound hM (by positivity) h2⟩

end RectangleScaleLogs

import Mathlib
open scoped BigOperators Topology
open Filter MeasureTheory
namespace GouExactSelector
noncomputable section

def select (x : ℝ) : ℝ := Real.exp (20*(1-x)) * Real.sinc (Real.pi*(x-1)) ^ 2

theorem select_nonneg (x : ℝ) : 0 ≤ select x := by unfold select; positivity

theorem select_continuous : Continuous select := by
  unfold select
  fun_prop

theorem select_nat (k : ℕ) : select k = if k = 1 then 1 else 0 := by
  split_ifs with hk
  · simp [hk, select]
  · have harg : Real.pi*((k:ℝ)-1) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hk))
    rw [select, Real.sinc_of_ne_zero harg]
    have hs : Real.sin (Real.pi*((k:ℝ)-1)) = 0 := by
      rw [mul_sub, mul_one, mul_comm Real.pi (k:ℝ), Real.sin_sub,
        Real.sin_nat_mul_pi, Real.sin_pi]
      ring
    rw [hs]; ring

theorem select_bound (x : ℝ) : select x ≤ Real.exp (20*(1-x)) := by
  have hs := Real.abs_sinc_le_one (Real.pi*(x-1))
  have hs2 : Real.sinc (Real.pi*(x-1)) ^ 2 ≤ 1 := by
    rw [abs_le] at hs
    nlinarith
  exact (mul_le_mul_of_nonneg_left hs2 (Real.exp_pos _).le).trans_eq (mul_one _)

theorem select_multiple {N m n : ℕ} (hN : 0 < N) :
    (if N ∣ m+n then select (((m+n:ℕ):ℝ)/N) else 0) = if m+n=N then 1 else 0 := by
  classical
  by_cases hd : N ∣ m+n
  · obtain ⟨k, hk⟩ := hd
    rw [if_pos (show N ∣ m+n from ⟨k,hk⟩), hk]
    have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hN0, select_nat]
    congr 1
    exact propext (mul_eq_left₀ hN.ne').symm
  · have hn : m+n ≠ N := fun he => hd (he ▸ dvd_refl N)
    rw [if_neg hd, if_neg hn]

theorem exact_pair_selector {N m n : ℕ} (hN : 0 < N) (c : ℕ → ℕ → ℝ) :
    (if N ∣ m+n then c m n * select (((m+n:ℕ):ℝ)/N) else 0) =
      if m+n=N then c m n else 0 := by
  have h := congrArg (fun x : ℝ => c m n * x) (select_multiple (m:=m) (n:=n) hN)
  simpa only [mul_ite, mul_zero, mul_one] using h

theorem tsum_add_eq (N : ℕ) (c : ℕ → ℕ → ℝ) :
    (∑' m : ℕ, ∑' n : ℕ, if m+n=N then c m n else 0) =
      ∑ m ∈ Finset.range (N+1), c m (N-m) := by
  classical
  rw [tsum_eq_sum (s:=Finset.range (N+1))]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmN : m ≤ N := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hm
    rw [tsum_eq_single (N-m)]
    · rw [if_pos (Nat.add_sub_of_le hmN)]
    · intro n hn
      exact if_neg (by omega)
  · intro m hm
    have hz : ∀ n : ℕ, (if m+n=N then c m n else 0) = 0 := by
      intro n
      exact if_neg (by simp only [Finset.mem_range] at hm; omega)
    simp only [hz, tsum_zero]

theorem exact_convolution {N : ℕ} (hN : 0 < N) (c : ℕ → ℕ → ℝ) :
    (∑' m : ℕ, ∑' n : ℕ, if N ∣ m+n then
      c m n * select (((m+n:ℕ):ℝ)/N) else 0) =
      ∑ m ∈ Finset.range (N+1), c m (N-m) := by
  simp_rw [exact_pair_selector hN c]
  exact tsum_add_eq N c

theorem sinc_integral (r:ℝ) :
    (∫ t in (-1:ℝ)..1, Complex.exp (((r*t:ℝ):ℂ)*Complex.I)) = 2*(Real.sinc r:ℂ) := by
  by_cases hr:r=0
  · norm_num [hr]
  · rw [intervalIntegral.integral_comp_mul_left (fun t:ℝ=>Complex.exp ((t:ℂ)*Complex.I)) hr]
    simp only [mul_neg, mul_one, integral_exp_mul_I_eq_sinc, Complex.real_smul,
      Complex.ofReal_inv]
    field_simp [show (r:ℂ)≠0 by exact_mod_cast hr]

theorem selector_double_integral (x:ℝ) :
    (select x:ℂ) = Complex.exp (20*(1-(x:ℂ)))/4 *
      ∫ t in (-1:ℝ)..1, ∫ u in (-1:ℝ)..1,
        Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I) := by
  have hprod : (∫ t in (-1:ℝ)..1, ∫ u in (-1:ℝ)..1,
      Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I)) =
      (2*(Real.sinc (Real.pi*(x-1)):ℂ))^2 := by
    have he (t u:ℝ) : Complex.exp (((Real.pi*(x-1)*(t+u):ℝ):ℂ)*Complex.I) =
        Complex.exp (((Real.pi*(x-1)*t:ℝ):ℂ)*Complex.I)*
        Complex.exp (((Real.pi*(x-1)*u:ℝ):ℂ)*Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [he, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_mul_const, sinc_integral]
    ring
  rw [hprod]
  unfold select
  push_cast
  ring

end
end GouExactSelector

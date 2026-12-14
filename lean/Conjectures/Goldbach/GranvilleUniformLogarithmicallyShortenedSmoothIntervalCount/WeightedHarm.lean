import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.WeightF

/-!
All positive integer arguments are retained, including powers of primes.
Dirichlet convolution gives the two bounds: a doubling inequality for the
harmonic sums, and a logarithmic moment controlled by Chebyshev's estimate.
-/

open Finset ArithmeticFunction

namespace Slim

private lemma positive_Icc (X : ℕ) : Icc 1 X = Ioc 0 X :=
  Icc_succ_left_eq_Ioc 0 X

private lemma divisor_pos {n d : ℕ} (hd : d ∈ n.divisors) :
    0 < d ∧ 0 < n / d ∧ d * (n / d) = n := by
  have h := Nat.mem_divisors.mp hd
  have hp := Nat.pos_of_mem_divisors hd
  exact ⟨hp, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1) hp,
    Nat.mul_div_cancel' h.1⟩

private lemma sum_convolution (f g : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f d * g (n / d)) =
      ∑ d ∈ Icc 1 X, f d * ∑ m ∈ Icc 1 (X / d), g m := by
  let F₀ : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else f d, by simp⟩
  let G₀ : ArithmeticFunction ℝ := ⟨fun m => if m = 0 then 0 else g m, by simp⟩
  simp_rw [positive_Icc]
  trans ∑ n ∈ Ioc 0 X, (F₀ * G₀) n
  · refine sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun i j => F₀ i * G₀ j]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd, hm, _⟩ := divisor_pos hd
    simp only [F₀, G₀, coe_mk, ite_eq_right hd.ne', ite_eq_right hm.ne']
  · rw [sum_Ioc_mul_eq_sum_sum]
    refine sum_congr rfl fun d hd => ?_
    have hFd : F₀ d = f d := ite_eq_right (mem_Ioc.mp hd).1.ne'
    rw [hFd]
    congr 1
    exact sum_congr rfl fun m hm => ite_eq_right (mem_Ioc.mp hm).1.ne'

private lemma tau_mul_F (k : ℕ) {n : ℕ} (hn : 0 < n) :
    n.divisors.card * F (k + 1) n ≤ F k n := by
  calc
    _ ≤ 2 ^ cardFactors n * F (k + 1) n :=
      mul_le_mul_of_nonneg_right (tau_le hn) (F_nonneg _ _)
    _ = F k n := by
      unfold F
      rw [add_mul, one_mul, pow_add]
      have h : (2 : ℝ) ^ cardFactors n ≠ 0 := by positivity
      field_simp

theorem harm_sq_step (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    harm (k + 1) X ^ 2 ≤ harm k (X ^ 2) := by
  let w := fun n : ℕ => F (k + 1) n / (n : ℝ)
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (F_nonneg _ _) (Nat.cast_nonneg _)
  have hXX : X ≤ X ^ 2 := by nlinarith
  calc
    harm (k + 1) X ^ 2 = ∑ d ∈ Icc 1 X, w d * harm (k + 1) X := by
      rw [← sum_mul, sq]
      rfl
    _ ≤ ∑ d ∈ Icc 1 X, w d * harm (k + 1) (X ^ 2 / d) := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (harm_mono _ ?_) (hw d)
      obtain ⟨hd, hdX⟩ := mem_Icc.mp hd
      rw [Nat.le_div_iff_mul_le hd, sq]
      exact Nat.mul_le_mul_left _ hdX
    _ ≤ ∑ d ∈ Icc 1 (X ^ 2), w d * harm (k + 1) (X ^ 2 / d) :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hXX)
        (fun d _ _ => mul_nonneg (hw d) (harm_nonneg _ _))
    _ = ∑ n ∈ Icc 1 (X ^ 2), ∑ d ∈ n.divisors, w d * w (n / d) :=
      (sum_convolution w w _).symm
    _ ≤ harm k (X ^ 2) := by
      refine sum_le_sum fun n hn => ?_
      have heq : (∑ d ∈ n.divisors, w d * w (n / d)) =
          ∑ _d ∈ n.divisors, w n := by
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨hd, hm, hd'⟩ := divisor_pos hd
        dsimp only [w]
        rw [div_mul_div_comm, ← F_mul _ hd hm, ← Nat.cast_mul, hd']
      rw [heq, sum_const, nsmul_eq_mul]
      dsimp only [w]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (tau_mul_F k (mem_Icc.mp hn).1) (Nat.cast_nonneg n)

private theorem harm_pow_le (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    harm k X ^ (2 ^ k : ℕ) ≤ 1 + (2 : ℝ) ^ k * Real.log X := by
  induction k generalizing X with
  | zero =>
      simpa only [harm, F, Nat.zero_mul, pow_zero, pow_one, inv_one, one_div, one_mul,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log X
  | succ k ih =>
      rw [pow_succ' (2 : ℕ), pow_mul]
      apply (pow_le_pow_left₀ (sq_nonneg _) (harm_sq_step k hX) (2 ^ k)).trans
      have h := ih (X := X ^ 2) (one_le_pow₀ hX)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
      rw [pow_succ (2 : ℝ) k, mul_assoc]
      exact h

theorem harm_sq_le {X : ℕ} (hX : 1 ≤ X) : harm 1 X ^ 2 ≤ 1 + 2 * Real.log X := by
  simpa only [pow_one] using harm_pow_le 1 hX

theorem harm_le (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    harm k X ≤ (1 + (2 : ℝ) ^ k * Real.log X) ^ (((2 : ℝ) ^ k)⁻¹) := by
  have hp := Real.log_natCast_nonneg X
  apply (Real.le_rpow_inv_iff_of_pos (harm_nonneg k X) (by positivity) (by positivity)).mpr
  rw [show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using harm_pow_le k hX

theorem sum_F_log_le (X : ℕ) :
    (∑ n ∈ Icc 1 X, F 1 n * Real.log n) ≤ (Real.log 4 + 4) * X * harm 1 X := by
  calc
    _ ≤ ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, F 1 d * vonMangoldt (n / d) := by
      refine sum_le_sum fun n _ => ?_
      rw [← vonMangoldt_sum, ← Nat.sum_div_divisors n (fun m => vonMangoldt m), mul_sum]
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ vonMangoldt_nonneg
      obtain ⟨hd, hm, he⟩ := divisor_pos hd
      have hf := F_mul 1 hd hm
      rw [he] at hf
      rw [hf]
      exact mul_le_of_le_one_right (F_nonneg _ _) (F_le_one _ _)
    _ = ∑ d ∈ Icc 1 X, F 1 d * ∑ m ∈ Icc 1 (X / d), vonMangoldt m :=
      sum_convolution (F 1) vonMangoldt X
    _ ≤ ∑ d ∈ Icc 1 X, F 1 d * ((Real.log 4 + 4) * ((X : ℝ) / d)) := by
      refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (F_nonneg _ _)
      have h := Chebyshev.psi_le_const_mul_self (x := ((X / d : ℕ) : ℝ)) (by positivity)
      rw [Chebyshev.psi, Nat.floor_natCast] at h
      rw [positive_Icc]
      apply h.trans
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le
        (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    _ = _ := by
      rw [harm, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      ring

end Slim

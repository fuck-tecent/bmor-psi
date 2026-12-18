import Conjectures.TriangleLogSaving.Lc3.FreqBase

noncomputable section
namespace LC3
open Finset
open scoped Classical

namespace Freq

def angle (N : ℕ) (k : ℤ) : ℝ := 2 * Real.pi * k / (100 * Real.log N)

theorem angle_le (N Q : ℕ) (k : ℤ) (hN : 4 ≤ N) (hQ : Q ≤ N)
    (hk : k ∈ Icc (-(Q:ℤ)) (Q:ℤ)) : |angle N k| ≤ N := by
  have hr : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast (show 2 ≤ N by omega))
  have hr' : 0 < Real.log N := by linarith only [hr,Real.log_two_gt_d9]
  have ht : 2*Real.pi ≤ 100*Real.log N := by
    linarith only [Real.pi_lt_four,hr,Real.log_two_gt_d9]
  have hu : |(k:ℝ)| ≤ N := by
    have hq : |k| ≤ (Q:ℤ) := abs_le.mpr (mem_Icc.mp hk)
    exact (show |(k:ℝ)| ≤ Q by exact_mod_cast hq).trans (by exact_mod_cast hQ)
  unfold angle
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),
    abs_of_pos (by positivity : 0 < 100 * Real.log N),div_le_iff₀ (by positivity),mul_comm (N:ℝ)]
  exact mul_le_mul ht hu (abs_nonneg _) (by positivity)

theorem eval_eq (N Q : ℕ) (χ : DirichletCharacter ℂ 73) (c : ℤ → ℂ) (n : ℕ) :
    liftF N χ (spec N Q c) n = ∑ k ∈ Icc (-(Q:ℤ)) (Q:ℤ),
      c k * (Real.sqrt N:ℂ) * amp χ (angle N k) n := by
  unfold liftF spec
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hp : 2 * Real.pi * Complex.I * k * u N n =
      Complex.I * angle N k * Real.log n := by
    unfold u angle
    push_cast
    ring
  rw [hp,amp]
  ring

theorem factor (N : ℕ) (Y : ℝ) (χ : DirichletCharacter ℂ 73) (t : ℝ) (k : ℕ) :
    (∑ x : Fin k → ↥(primes N Y), amp χ t (tn x)) = (∑ p ∈ primes N Y, amp χ t p)^k := by
  rw [← sum_coe_sort (primes N Y) (amp χ t), Fintype.sum_pow]
  refine sum_congr rfl fun x _ => ?_
  have hn : ∀ i ∈ (univ : Finset (Fin k)), ((x i).val:ℝ) ≠ 0 := by
    intro i _
    have hp := (mem_filter.mp (x i).property).2.1.ne_zero
    exact_mod_cast hp
  unfold amp tn
  simp only [Nat.cast_prod, map_prod, Real.log_prod hn, Complex.ofReal_sum, mul_sum,
    Complex.exp_sum, Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (α:=ℝ) (x i).val),
    Complex.ofReal_prod,prod_div_distrib,prod_mul_distrib]

theorem layer (N Q k : ℕ) (Y : ℝ) (χ : DirichletCharacter ℂ 73) (c : ℤ → ℂ) (A : ℝ)
    (hN : 4 ≤ N) (hQ : Q ≤ N) (ha : 1 ≤ A)
    (hc : (∑ j ∈ Icc (-(Q:ℤ)) (Q:ℤ), ‖c j‖) ≤ 3*Real.sqrt Q)
    (hs : ∀ t : ℝ, |t| ≤ N → ‖∑ p ∈ primes N Y, amp χ t p‖ ≤ A)
    (hk : k ∈ Icc 1 43) :
    ‖(∑ x : Fin k → ↥(primes N Y), liftF N χ (spec N Q c) (tn x))/(k.factorial:ℂ)‖ ≤
      3 * Real.sqrt Q * Real.sqrt N * A^43 := by
  rw [norm_div,Complex.norm_natCast]
  have hd : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  apply (div_le_self (norm_nonneg _) hd).trans
  simp_rw [eval_eq N Q χ c]
  rw [sum_comm]
  have ht : 0 < A := zero_lt_one.trans_le ha
  calc
    _ ≤ ∑ j ∈ Icc (-(Q:ℤ)) (Q:ℤ), ‖c j‖ * Real.sqrt N * A^43 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [← mul_sum, factor, norm_mul, norm_mul, norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hs _ (angle_le N Q j hN hQ hj)) k).trans
        (pow_le_pow_right₀ ha (mem_Icc.mp hk).2)
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
        (by positivity)

end Freq

theorem agg_freq (N Q : ℕ) (Y : ℝ) (χ : DirichletCharacter ℂ 73) (c : ℤ → ℂ) (A : ℝ)
    (hN : 4 ≤ N) (_hY : 2 ≤ Y) (hQ : Q ≤ N) (ha : 1 ≤ A)
    (hc : (∑ k ∈ Finset.Icc (-(Q:ℤ)) (Q:ℤ), ‖c k‖) ≤ 3*Real.sqrt Q)
    (hs : ∀ t : ℝ, |t| ≤ N → ‖∑ p ∈ primes N Y, amp χ t p‖ ≤ A) :
    ‖agg N Y (liftF N χ (spec N Q c))‖ ≤ 129*Real.sqrt Q*Real.sqrt N*A^43 := by
  unfold agg
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk =>
    Freq.layer N Q k Y χ c A hN hQ ha hc hs hk).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  norm_num
  ring

end LC3
end

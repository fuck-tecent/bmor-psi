import Conjectures.TriangleLogSaving.Lc3.PAbel

noncomputable section
namespace TwP
open Complex Finset Goldbach GoldbachSmoothing LC3 ArithmeticFunction
open scoped Classical

lemma shift_pow (n : ℕ) (hn : 0<n) (t : ℝ) :
    (n:ℂ)^twist t = (Real.sqrt n:ℂ)/Complex.exp (I * t * Real.log n) := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n:ℂ)^((1:ℂ)/2) = (Real.sqrt n:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast; rfl
  have h2 : (n:ℂ)^((t:ℂ)*I) = Complex.exp (I * t * Real.log n) := by
    rw [cpow_def_of_ne_zero h,Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
    congr 1; ring
  rw [twist,cpow_sub _ _ h,h1,h2]

lemma prime_eq (χ : DirichletCharacter ℂ 73) (t : ℝ) (n : ℕ) (hn : n.Prime) :
    w n • a χ t n = amp χ t n := by
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn.one_lt)
  rw [w, max_eq_right hn.two_le,a,shift_pow _ hn.pos,twistedCoefficient,Pi.mul_apply,
    vonMangoldt_apply_prime hn,Complex.real_smul,ofReal_inv,div_div_eq_mul_div,amp]
  have h : (Real.log n:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp

lemma amp_cost (χ : DirichletCharacter ℂ 73) (t : ℝ) (n : ℕ) (hn : IsPrimePow n) :
    ‖w n • a χ t n‖ ≤ (Real.sqrt n)⁻¹ := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff n).mp hn
  have h2 : 2 ≤ n := by
    rw [← hpk]
    exact hp.two_le.trans (Nat.le_self_pow hk.ne' p)
  have h0 : 0 < n := by omega
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (w_pos n),w,max_eq_right h2,a,
    norm_div,norm_natCast_cpow_of_pos h0,re_twist,← Real.sqrt_eq_rpow,
    twistedCoefficient,Pi.mul_apply,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)).trans (one_div _).le
  rw [inv_mul_le_iff₀ hl, mul_one]
  exact (mul_le_of_le_one_left hv (χ.norm_le_one _)).trans vonMangoldt_le_log

lemma rem (χ : DirichletCharacter ℂ 73) (t : ℝ) (N : ℕ) (hN : 0<N) :
    ‖(∑ n ∈ (range (N+1)).filter Nat.Prime, amp χ t n) -
       ∑ n ∈ range (N+1), w n • a χ t n‖ ≤ 2 * Real.log N * (1+Real.log N) := by
  rw [sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (badpowers N hN))
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i.Prime
  · simp [h,prime_eq χ t i h]
  by_cases h' : IsPrimePow i
  · simpa [h,h'] using amp_cost χ t i h'
  have hv : vonMangoldt i = 0 := vonMangoldt_eq_zero_iff.mpr h'
  simp [h,h',a,twistedCoefficient,hv]

lemma cube_est (N : ℕ) (B : ℝ) (hN : 0<N) (hb : (N:ℝ)+1≤B) (hB : 4≤B) :
    2*Real.log N*(1+Real.log N) ≤ 4*Real.log B^4 := by
  have hl := logB hB
  have h0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have h := Real.log_le_log (by positivity : 0 < (N:ℝ)) (show (N:ℝ) ≤ B by linarith)
  calc
    _ ≤ 2*Real.log B * (2*Real.log B) := by gcongr; linarith
    _ = 4*Real.log B^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end TwP
end

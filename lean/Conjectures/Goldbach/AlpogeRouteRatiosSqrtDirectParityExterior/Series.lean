import Mathlib
open MeasureTheory Set
namespace SqrtDirectExterior
noncomputable section

def delta (q : ℕ) : ℂ := (ArithmeticFunction.moebius q : ℂ) +
  if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0

theorem delta_bound (q : ℕ) : ‖delta q‖ ≤ 2 := by
  have h (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
  unfold delta
  split_ifs
  · exact (norm_add_le _ _).trans (by linarith only [h q,h (q/2)])
  · simpa using (h q).trans (by norm_num : (1:ℝ) ≤ 2)

def term (q : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  if n.Coprime q then ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)^2/(n:ℂ)^z else 0

private theorem log_bound {η x : ℝ} (h : 0 < η) (hx : 1 ≤ x) :
    (Real.log x)^2 ≤ 2*x^η/η^2 := by
  have hx0 : 0 < x := by linarith
  have hb := Real.pow_div_factorial_le_exp (η*Real.log x) (mul_nonneg h.le (Real.log_nonneg hx)) 2
  norm_num [Nat.factorial] at hb
  rw [Real.rpow_def_of_pos hx0,mul_comm (Real.log x) η,le_div_iff₀ (by positivity)]
  nlinarith only [hb]

private theorem term_bound {η : ℝ} (he : 0 < η) (q : ℕ) {z : ℂ} (hz : z.re=1+2*η)
    {n : ℕ} (hn : 1 ≤ n) : ‖term q z n‖ ≤ (2/η^2)*(n:ℝ)^(-1-η) := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n:ℝ) := by linarith
  unfold term
  split_ifs
  · have hnrm : ‖(n:ℂ)^z‖ = (n:ℝ)^(1+2*η) := by
      simpa only [Complex.ofReal_natCast,hz] using Complex.norm_cpow_eq_rpow_re_of_pos hx0 z
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,hnrm]
    have hsq := (pow_le_pow_left₀ (ArithmeticFunction.vonMangoldt_nonneg (n:=n))
      ArithmeticFunction.vonMangoldt_le_log 2).trans (log_bound he hx)
    calc
      _ ≤ (2*(n:ℝ)^η/η^2)/(n:ℝ)^(1+2*η) := by gcongr
      _ = (2/η^2)*((n:ℝ)^η/(n:ℝ)^(1+2*η)) := by ring
      _ = _ := by rw [← Real.rpow_sub hx0,show η-(1+2*η) = -1-η by ring]
  · rw [norm_zero]; positivity

theorem series_bound {η : ℝ} (he : 0 < η) (q : ℕ) {z : ℂ} (hz : z.re=1+2*η) :
    ‖∑' n, term q z n‖ ≤ 2/η^3 := by
  let g : ℝ → ℝ := fun x => x^(-1-η)
  have hlt : -1-η < -1 := by linarith
  have hanti : AntitoneOn g (Ici (1:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (by linarith)
  have hi := hanti.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt hlt (by norm_num))
    (fun t ht => Real.rpow_nonneg (by have := ht.out; linarith) _)
  change (∑' n : ℕ, g (n+2:ℕ)) ≤ ∫ x in Ioi (1:ℝ), x^(-1-η) at hi
  rw [integral_Ioi_rpow_of_lt hlt (by norm_num),Real.one_rpow,show -1-η+1 = -η by ring,neg_div_neg_eq] at hi
  have hg : Summable (fun n : ℕ => g (n+2:ℕ)) :=
    (summable_nat_add_iff 2).2 (Real.summable_nat_rpow.mpr hlt)
  have hm (n : ℕ) : ‖term q z (n+2)‖ ≤ 2/η^2*g (n+2:ℕ) := term_bound he q hz (by omega)
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (term q z (n+2))) hm (hg.mul_left (2/η^2))
  have ht : Summable (term q z) := (summable_nat_add_iff 2).1 (Summable.of_norm hn)
  have hhead : ∑ k ∈ Finset.range 2, term q z k = 0 := by
    simp [Finset.sum_range_succ,term,ite_self]
  rw [← ht.sum_add_tsum_nat_add 2,hhead,zero_add]
  calc
    _ ≤ ∑' n, ‖term q z (n+2)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, 2/η^2*g (n+2:ℕ) := hn.tsum_le_tsum hm (hg.mul_left _)
    _ = (2/η^2)*(∑' n : ℕ, g (n+2:ℕ)) := tsum_mul_left
    _ ≤ (2/η^2)*(1/η) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring
end
end SqrtDirectExterior


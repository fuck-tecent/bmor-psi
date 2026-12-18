import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellNear
open MeasureTheory Set Filter
noncomputable section
namespace Shift18.Shell

def distmass (N K : ℕ) (x : ℝ) := ∫ t in Icc (x-7) (x+7), |rho K t-rho N t|

private theorem dist_maj {N K : ℕ} {Q t : ℝ} (hQ : 1 ≤ Q)
    (hf : ‖F K t - F N t‖ ≤ 1 / Q^300) :
    |rho K t-rho N t| ≤ 1/Q^300 * (2+rho N t) := by
  have hu : 1/Q^300 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hQ) (by positivity)
  have h := (abs_norm_sub_norm_le (F K t) (F N t)).trans hf
  have hp (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : |x-y| ≤ z) (hz : z ≤ 1) :
      |x^2-y^2| ≤ z * (2+y^2) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy), mul_comm (x+y)]
    exact mul_le_mul hd (by nlinarith [(abs_le.mp hd).2, sq_nonneg (y-1)])
      (add_nonneg hx hy) ((abs_nonneg _).trans hd)
  exact hp _ _ _ (norm_nonneg _) (norm_nonneg _) h hu

private theorem dist_small {N K : ℕ} {x Q : ℝ} (hQ : 100 ≤ Q)
    (hp : (∫ t in Icc (x-7) (x+7), rho N t) ≤ Q^108)
    (hd : ∀ t ∈ Icc (x-7) (x+7), ‖F K t - F N t‖ ≤ 1/Q^300) :
    distmass N K x ≤ 1/Q^180 := by
  have hi := rho_cont N
  have hj := rho_cont K
  have hQp : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  let S := Icc (x-7) (x+7)
  have h2 : IntegrableOn (fun _ => (2:ℝ)) S := integrableOn_const measure_Icc_lt_top.ne
  have h3 : IntegrableOn (rho N) S := hi.integrableOn_Icc
  calc
    _ ≤ ∫ t in S, 1/Q^300 * (2+rho N t) := by
      apply setIntegral_mono_on ((hj.sub hi).abs.integrableOn_Icc)
        ((h2.add h3).const_mul _) measurableSet_Icc
      exact fun t ht => dist_maj hQ1 (hd t ht)
    _ ≤ 1/Q^300 * (28 + Q^108) := by
      rw [integral_const_mul, integral_add h2 h3, setIntegral_const, Real.volume_real_Icc,
        max_eq_left (by linarith), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by unfold S; linarith) (by positivity)
    _ ≤ _ := by
      have h1 : 28 + Q^108 ≤ Q^120 := by
        have h0 := one_le_pow₀ (n:=108) hQ1
        have hh := pow_le_pow_right₀ hQ1 (show 109 ≤ 120 by decide)
        rw [pow_succ Q 108] at hh
        nlinarith
      rw [show Q^300 = Q^180 * Q^120 by rw [← pow_add]]
      field_simp
      exact h1

theorem edge {N K : ℕ} {s x : ℝ} (hQ : 100 ≤ q N)
    (hp : pressure N s 0 ≤ q N^104) (hx : x ∈ Icc (s-1) (s+q N+1))
    (hd : ∀ t ∈ Icc (x-7) (x+7), ‖F K t - F N t‖ ≤ 1/q N^300) :
    (∫ t in Icc (x-7) (x+7), rho K t) ≤ q N^110 ∧ distmass N K x ≤ 1/q N^180 := by
  have h0 : 0 < q N := by linarith
  have h1 : 1 ≤ q N := by linarith
  have hc := pressure_compare (K:=N) (v:=0) (x:=x) (y:=s) (3*q N)
    (by linarith) (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2])
  have he : (∫ t in Icc (x-7) (x+7), rho N t) ≤ q N^108 := by
    refine (rho_local N x).trans ((mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))) (by norm_num : 0 ≤ (27:ℝ))).trans ?_)
    rw [show q N^108 = (q N)^2 * (q N)^104 * (q N)^2 by ring]
    have h2 : 243 ≤ q N^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (q N)^2*(q N)^104 by positivity)]
  have hdist := dist_small hQ he hd
  refine ⟨?_,hdist⟩
  have hk := rho_cont K
  have hn := rho_cont N
  have hdiff : (∫ t in Icc (x-7) (x+7), rho K t - rho N t) ≤ distmass N K x :=
    integral_mono (hk.sub hn).integrableOn_Icc (hk.sub hn).abs.integrableOn_Icc
      (fun t => le_abs_self _)
  rw [integral_sub hk.integrableOn_Icc hn.integrableOn_Icc] at hdiff
  have hb : 1/q N^180 ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ h1) (by positivity)
  have hm := pow_le_pow_right₀ h1 (show 109 ≤ 110 by decide)
  rw [pow_succ (q N) 108] at hm
  nlinarith [one_le_pow₀ (n:=108) h1]

end Shift18.Shell

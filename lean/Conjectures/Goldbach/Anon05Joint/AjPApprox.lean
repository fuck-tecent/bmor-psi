import Conjectures.Goldbach.Anon05Joint.AjBase
import Conjectures.Goldbach.Anon05Joint.AdPMert
import Conjectures.Goldbach.Anon05Joint.AdUnit
import Conjectures.Goldbach.Anon05Conditional.AcShell

open GaussDisk GaussianChen Real Finset Filter Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

def p_term (t : ℝ) : ℂ := Complex.I * t - (t:ℂ)^2 / 2

def p_dir (s t : ℝ) := p_term t + p_term s

def p_wave (v s t : ℝ) := Complex.exp ((v:ℂ) * p_dir s t)

theorem p_phase_err {r t : ℝ} (hr : r ≤ 1) (ht : |t| ≤ r) :
    ‖phase t - 1 - p_term t‖ ≤ r^3 * exp 1 := by
  have he : phase t - 1 - p_term t = Complex.exp (Complex.I*t) -
      ∑ m ∈ range 3, (Complex.I * (t:ℂ))^m / (m.factorial:ℂ) := by
    norm_num [sum_range_succ,Nat.factorial,p_term,phase,mul_pow,Complex.I_sq]
    ring
  rw [he]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht 3)
    (exp_le_exp.mpr (ht.trans hr)) (exp_pos _).le
    (pow_nonneg ((abs_nonneg t).trans ht) _)

theorem p_term_le {r t : ℝ} (hr : r ≤ 1) (ht : |t| ≤ r) :
    ‖p_term t‖ ≤ 2*r := by
  have hr' := (abs_nonneg t).trans ht
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  have hs := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at hs
  nlinarith

theorem p_dir_le {r s t : ℝ} (hr : r ≤ 1) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    ‖p_dir s t‖ ≤ 4*r :=
  (norm_add_le_of_le (p_term_le hr ht) (p_term_le hr hs)).trans_eq (by ring)

theorem p_wave_le {v : ℝ} (hv : 0 ≤ v) (s t : ℝ) : ‖p_wave v s t‖ ≤ 1 := by
  rw [p_wave,Complex.norm_exp,Real.exp_le_one_iff,Complex.re_ofReal_mul]
  apply mul_nonpos_of_nonneg_of_nonpos hv
  simp [p_dir,p_term,sq,Complex.mul_re]
  nlinarith [sq_nonneg s,sq_nonneg t]

theorem p_mean_le (s t : ℝ) {p : G} (hp : IsPrimaryPrime p) :
    ‖Sieve.localMean (phase t - 1) (phase s - 1) p‖ ≤ 1 := by
  apply Sieve.mean_le _ _ hp <;> rw [add_sub_cancel,phase,Complex.norm_exp_I_mul_ofReal]

theorem p_local {r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    {p : G} (hp : IsPrimaryPrime p) :
    ‖Sieve.localMean (phase t - 1) (phase s - 1) p - p_wave (1/N p) s t‖ ≤
      2*exp 1*r^3 * (1/N p) + 16*r^2 * (1/(N p)^2) := by
  have hr' : 0 ≤ r := (abs_nonneg t).trans ht
  have hr1 : r ≤ 1 := by linarith
  have hp2 := Sieve.n_two hp
  have hp0 : 0 < N p := by linarith
  let u := p_dir s t / (N p:ℂ)
  have hu : ‖u‖ ≤ 4*r / N p := by
    rw [show u = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hp0.le]
    exact div_le_div_of_nonneg_right (p_dir_le hr1 hs ht) hp0.le
  have hu1 : ‖u‖ ≤ 1 := hu.trans ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : p_wave (1/N p) s t = Complex.exp u := by
    rw [p_wave,Complex.ofReal_div,Complex.ofReal_one,one_div,inv_mul_eq_div]
  rw [hw]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1+u) _).trans (add_le_add ?_ ?_)
  · have he : Sieve.localMean (phase t - 1) (phase s - 1) p - (1+u) =
        ((phase t - 1 - p_term t) + (phase s - 1 - p_term s)) / (N p:ℂ) := by
      unfold Sieve.localMean u p_dir
      ring
    rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg hp0.le]
    exact (div_le_div_of_nonneg_right (norm_add_le_of_le
      (p_phase_err hr1 ht) (p_phase_err hr1 hs)) hp0.le).trans_eq (by ring)
  · rw [norm_sub_rev,← sub_sub]
    exact ((Complex.norm_exp_sub_one_sub_id_le hu1).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu 2)).trans_eq (by ring)

end Aj05

namespace Aj05

theorem p_prod {r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (A : Finset G) (hA : ∀ p ∈ A, IsPrimaryPrime p) :
    ‖(∏ p ∈ A, Sieve.localMean (phase t - 1) (phase s - 1) p) -
      p_wave (∑ p ∈ A, 1/N p) s t‖ ≤
      2*exp 1*r^3 * (∑ p ∈ A, 1/N p) + 16*r^2 * (∑ p ∈ A, 1/(N p)^2) := by
  induction A using Finset.induction_on with
  | empty => simp [p_wave]
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have hA' (q : G) (hq : q ∈ A) := hA q (mem_insert_of_mem hq)
    let a := ∑ p ∈ A, 1/N p
    let u := Sieve.localMean (phase t - 1) (phase s - 1) p
    have hw : p_wave (1/N p + a) s t = p_wave (1/N p) s t * p_wave a s t := by
      rw [p_wave,Complex.ofReal_add,add_mul,Complex.exp_add]
      rfl
    have ha : 0 ≤ a := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
    rw [prod_insert hp,sum_insert hp,sum_insert hp,hw,mul_add,mul_add,add_add_add_comm,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u * p_wave a s t) _).trans ?_
    unfold u
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (p_mean_le _ _ hp')).trans (ih hA'))
      ((mul_le_of_le_one_right (norm_nonneg _) (p_wave_le ha s t)).trans (p_local hr hs ht hp'))

theorem p_exp_dist {z w : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) (hw : ‖Complex.exp w‖ ≤ 1) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2 * ‖z-w‖ := by
  by_cases h : ‖z-w‖ ≤ 1
  · have he : Complex.exp z - Complex.exp w = (Complex.exp (z-w)-1) * Complex.exp w := by
      rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
    rw [he,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (Complex.norm_exp_sub_one_le h)
  exact (norm_sub_le _ _).trans (by linarith)

theorem p_convert {r s t a v K : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hh : |a-v| ≤ K) :
    ‖p_wave a s t - bell v s * bell v t‖ ≤ 8*K*r := by
  have he : bell v s * bell v t = p_wave v s t := by
    unfold bell p_wave p_dir p_term
    rw [← Complex.exp_add]
    congr 1
    ring
  have hp := (abs_nonneg _).trans hh
  rw [he]
  refine (p_exp_dist (p_wave_le ha s t) (p_wave_le hv s t)).trans ?_
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hh (p_dir_le (by linarith) hs ht)
    (norm_nonneg _) hp) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

theorem p_global {X : ℕ} {C r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (hv : 0 ≤ V X) (hm : |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X))
    (hm' : (∑ p ∈ P X, 1/N p) ≤ 2 * V X) :
    ‖law X s t - bell (V X) s * bell (V X) t‖ ≤
      4*exp 1*r^3*V X + 16*r^2 + 8*(C*log (V X))*r := by
  have hA (p : G) (h : p ∈ P X) := (mem_gPrimaryPrimes.mp h).1
  have ha : 0 ≤ ∑ p ∈ P X, 1/N p := sum_nonneg fun _ _ => one_div_nonneg.mpr (N_nn _)
  have hr' := (abs_nonneg s).trans hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p_wave (∑ p ∈ P X, 1/N p) s t) _).trans
    (add_le_add ?_ (p_convert hr hs ht ha hv hm))
  refine (p_prod hr hs ht (P X) hA).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*exp 1*r^3)).trans_eq (by ring)
  · exact mul_le_of_le_one_right (by positivity)
      ((Ac05.shell ⌊y X⌋₊).trans (by norm_num))

end Aj05

namespace Aj05

theorem p_small {v C : ℝ} (hv : 1 ≤ v) (hc : 0 < C) :
    let r := v ^ (-7/16:ℝ)
    4*exp 1*r^3*v + 16*r^2 + 8*(C*log v)*r ≤
      (4*exp 1+16+64*C) * v^(-1/4:ℝ) := by
  intro r
  have hv' : 0 < v := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have h₁ : r^3 * v ≤ v^(-1/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hv'.le,← Real.rpow_add_one hv'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  have h₂ : r^2 ≤ v^(-1/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hv'.le]
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  have h₃ : log v * r ≤ 8 * v^(-1/4:ℝ) := by
    have hl := Real.log_le_self (show 0 ≤ v^(1/8:ℝ) by positivity)
    rw [Real.log_rpow hv'] at hl
    refine (mul_le_mul_of_nonneg_right
      (show log v ≤ 8*v^(1/8:ℝ) by linarith) hr).trans ?_
    unfold r
    rw [mul_assoc,← Real.rpow_add hv']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
      (by norm_num)
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add
      (by rw [mul_assoc (4*exp 1)]; exact mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (by linarith only [mul_le_mul_of_nonneg_left h₃ hc.le])

theorem approx : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
    |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
    ‖law X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨C,hc,hm⟩ := Aj05Aux.mertens
  refine ⟨4*exp 1+16+64*C,by positivity,?_⟩
  have hlim : Tendsto (fun X => (V X)^(-7/16:ℝ)) atTop (nhds 0) := by
    rw [show (-7/16:ℝ) = -(7/16) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/16)).comp p_v_lim
  filter_upwards [hm,p_v_lim.eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with X hm' hv hr
  intro s t hs ht
  have h : (V X)^(-7/16:ℝ) < 1/2 := hr
  exact (p_global h.le hs ht (by linarith) hm'.1 hm'.2).trans (p_small hv hc)

end Aj05

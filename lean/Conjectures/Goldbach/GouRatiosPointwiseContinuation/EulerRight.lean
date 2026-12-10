import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerCrude
open scoped Topology
open Complex
open GouReciprocalKernel
namespace GouEulerRight
noncomputable section

theorem inverse_factor_bound {x:ℂ} {r:ℝ} (hr:0≤r) (hr2:r≤1/2) (hx:‖x‖≤r) :
    ‖(1-x)⁻¹‖≤1+2*r := by
  have hd:=norm_sub_norm_le (1:ℂ) x
  rw [norm_one] at hd
  have hn : 0<‖1-x‖ := by linarith
  rw [norm_inv,inv_eq_one_div]
  apply (div_le_iff₀ hn).mpr
  have hmul:=mul_nonneg (show 0≤1+2*r by positivity) (show 0≤‖1-x‖-(1-r) by linarith)
  nlinarith [mul_nonneg hr (show 0≤1/2-r by linarith)]

def boundConstant (η:ℝ) : ℝ := Real.exp (∑' n:ℕ,2*(n:ℝ)^(-1-η))

theorem finite_bound {η:ℝ} (hη:0<η) (q:ℕ) (f:ℕ→ℂ)
    (hf:∀p∈q.primeFactors,‖f p‖≤1+2*(p:ℝ)^(-1-η)) :
    ‖∏p∈q.primeFactors,f p‖≤boundConstant η := by
  have hs : Summable (fun n:ℕ=>2*(n:ℝ)^(-1-η)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2
  rw [norm_prod]
  calc
    _ ≤ ∏p∈q.primeFactors,Real.exp (2*(p:ℝ)^(-1-η)) := by
      apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      intro p hp
      exact (hf p hp).trans (by linarith [Real.add_one_le_exp (2*(p:ℝ)^(-1-η))])
    _ = Real.exp (∑p∈q.primeFactors,2*(p:ℝ)^(-1-η)) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun _ _=>by positivity))

theorem cpow_bound {η:ℝ} (hη:0<η) {p:ℕ} (hp:p.Prime) {s:ℂ} (hs:1+η≤ s.re) :
    ‖(p:ℂ)^(-s)‖≤(p:ℝ)^(-1-η) ∧ (p:ℝ)^(-1-η)≤1/2 := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ)<p := by linarith
  constructor
  · rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp0,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · calc
      _ ≤ (p:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (p:ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1/2 := by apply (inv_le_comm₀ hp0 (by norm_num : (0:ℝ)<1/2)).mpr; norm_num; exact hp.two_le

theorem euler_bound {η:ℝ} (hη:0<η) (q:ℕ) {s:ℂ} (hs:1+η≤ s.re) :
    ‖finiteEuler q s‖≤boundConstant η ∧ ‖(finiteEuler q s)⁻¹‖≤boundConstant η := by
  constructor
  · apply finite_bound hη q
    intro p hp
    have hh:=cpow_bound hη (Nat.prime_of_mem_primeFactors hp) hs
    have hb:=norm_sub_le (1:ℂ) ((p:ℂ)^(-s))
    rw [norm_one] at hb
    have hpos : 0≤(p:ℝ)^(-1-η) := by positivity
    linarith
  · unfold finiteEuler
    rw [← Finset.prod_inv_distrib]
    apply finite_bound hη q
    intro p hp
    have hh:=cpow_bound hη (Nat.prime_of_mem_primeFactors hp) hs
    exact inverse_factor_bound (by positivity) hh.2 hh.1

end
end GouEulerRight

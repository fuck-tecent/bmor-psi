import Conjectures.Goldbach.Ogp05Divisor.DvMid
import Conjectures.Goldbach.Ogp05Divisor.AdPApprox

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05
namespace Middle

lemma small_mertens {K : ℝ} (hK : 0 < K)
    (hm : ∀ T : ℝ, 2 ≤ T → |(∑ p ∈ gPrimaryPrimes ⌊T⌋₊, 1/N p) - log (log T)| ≤ K)
    {v : ℝ} (hv : 2 ≤ v) (hl : 1 ≤ log v) :
    (∑ p ∈ primes ⌈v⌉₊, 1/N p) ≤ (K+1)*log v := by
  have h₂ : 2 ≤ (⌈v⌉₊:ℝ) := hv.trans (Nat.le_ceil v)
  have hx : 0 < log (⌈v⌉₊:ℝ) := log_pos (by linarith)
  have hy : log (⌈v⌉₊:ℝ) ≤ v := by
    linarith [log_le_sub_one_of_pos (show 0 < (⌈v⌉₊:ℝ) by linarith),
      Nat.ceil_lt_add_one (show 0 ≤ v by linarith)]
  have h := (abs_le.mp (hm _ h₂)).2
  rw [Nat.floor_natCast] at h
  unfold primes
  linarith [log_le_log hx hy,mul_le_mul_of_nonneg_left hl hK.le]

theorem estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    |(∑ p ∈ mid X ⌈V X⌉₊, 1/N p) - V X| ≤ C * log (V X) ∧
    (∑ p ∈ mid X ⌈V X⌉₊, 1/N p) ≤ 2 * V X := by
  obtain ⟨K,hK,hp⟩ := p_mert
  obtain ⟨C,hC,hm⟩ := mertens
  refine ⟨C+(K+1),by positivity,?_⟩
  filter_upwards [hm,p_y_event,p_v_lim.eventually (eventually_ge_atTop 2)] with X hM hy hv
  have hl := hy.2.1
  have hs := small_mertens hK hp hv hl
  let k := ⌈V X⌉₊
  have hm₁ : (∑ p ∈ mid X k, 1/N p) ≤ ∑ p ∈ P X, 1/N p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => one_div_nonneg.mpr (N_nn _))
  have hm₂ : (∑ p ∈ P X, 1/N p) ≤
      (∑ p ∈ mid X k, 1/N p) + ∑ p ∈ primes k, 1/N p := by
    have hd : Disjoint (mid X k) (primes k) :=
      disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    rw [← sum_union hd]
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => one_div_nonneg.mpr (N_nn _))
    intro p h
    by_cases he : p ∈ primes k
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,he⟩)
  refine ⟨?_,hm₁.trans hM.2⟩
  rw [abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp hM.1
  have hh : 0 ≤ (K+1)*log (V X) :=
    mul_nonneg (by positivity) (by linarith)
  dsimp only [k] at hm₁ hm₂
  constructor <;> linarith only [ha,hb,hm₁,hm₂,hs,hh]

lemma repr (X k : ℕ) (t : ℝ) :
    predictor X k t = ((∏ p ∈ mid X k, p_local t p : ℝ):ℂ) := by
  rw [predictor,Complex.ofReal_prod]
  refine prod_congr rfl fun p _ => ?_
  unfold p_local phase
  push_cast
  rw [Complex.cos,mul_comm Complex.I (t:ℂ),mul_comm Complex.I (-(t:ℂ))]
  ring

lemma transfer {X k : ℕ} {C : ℝ}
    (hm : |(∑ p ∈ mid X k, 1/N p) - V X| ≤ C * log (V X))
    (hm' : (∑ p ∈ mid X k, 1/N p) ≤ 2 * V X)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖predictor X k t - (exp (-(V X)*t^2):ℂ)‖ ≤
       4*t^4 * V X + t^2 * (C * log (V X)) := by
  let a := ∑ p ∈ mid X k, 1/N p
  have ha : 0 ≤ a := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
  have hv : 0 ≤ V X := by unfold a at ha; linarith
  have hA (p : G) (hp : p ∈ mid X k) : 2 ≤ N p := by
    rw [N_nat]
    exact_mod_cast gnorm_prime_ge_two (mem_gPrimaryPrimes.mp (mem_sdiff.mp hp).1).1.2
  rw [repr,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (exp (-t^2*a)) _).trans (add_le_add ?_ ?_)
  · refine (p_approx_sum ht (mid X k) hA).trans ?_
    exact (mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2*t^4 by positivity)).trans_eq (by ring)
  · refine (p_exp_gap (by nlinarith [mul_nonneg (sq_nonneg t) ha])
      (by nlinarith [mul_nonneg hv (sq_nonneg t)])).trans ?_
    rw [show -t^2*a - -(V X)*t^2 = -t^2*(a-V X) by ring,abs_mul,abs_neg,
      abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg t)

end Middle

theorem predict : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    |t| ≤ (V X)^(-3/8:ℝ) → ‖predictor X ⌈V X⌉₊ t - (exp (-(V X)*t^2):ℂ)‖ ≤ C*(V X)^(-1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := Middle.estimate
  refine ⟨4+2*C,by positivity,?_⟩
  filter_upwards [h,p_v_lim.eventually (eventually_ge_atTop 1)] with X hm hv
  intro t ht
  have ht' := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num))
  exact (Middle.transfer hm.1 hm.2 ht').trans (p_radius hv hC ht)

end Dv05

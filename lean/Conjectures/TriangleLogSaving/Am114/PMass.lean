import Conjectures.TriangleLogSaving.Am114.Basis
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Harmonic.Bounds
namespace MEdge
open MeasureTheory Finset Real Chebyshev Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

def mass (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n)^2

theorem mass_nonneg (x : ℝ) : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_mono : Monotone mass := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h))
    (fun _ _ _ => sq_nonneg _)

theorem mass_upper (x : ℝ) : mass x ≤ log x * psi x := by
  rw [psi_eq_sum_Icc]
  have he : (∑ n ∈ Icc 0 ⌊x⌋₊, Λ n) = (∑ n ∈ Icc 1 ⌊x⌋₊, Λ n) := by
    rw [←add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp
    apply sum_congr _ (fun _ _ => rfl)
    ext n; simp; omega
  rw [he,Finset.mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hx : 0 ≤ x := by
    by_contra! h
    rw [Nat.floor_of_nonpos h.le] at hn2; omega
  rw [sq]
  exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log hn' ((Nat.le_floor_iff hx).mp hn2))) ArithmeticFunction.vonMangoldt_nonneg

theorem mass_crude {x : ℝ} (hx : 1 ≤ x) :
    mass x ≤ 8*x*log x := by
  apply (mass_upper x).trans
  have hx0 : 0 ≤ x := by linarith
  have h : psi x ≤ 8*x := by
    exact (psi_le_const_mul_self hx0).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) hx0)
  rw [mul_comm (8*x)]
  exact mul_le_mul_of_nonneg_left h (log_nonneg hx)

theorem mass_lower (x : ℝ) :
    2*theta x*log x - (⌊x⌋₊.primeCounting:ℝ)*log x^2 ≤ mass x := by
  have hs : ⌊x⌋₊.primesLE ⊆ Icc 1 ⌊x⌋₊ := by
    intro p hp
    obtain ⟨h,h'⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨h'.one_lt.le,h⟩
  calc
    _ = ∑ p ∈ ⌊x⌋₊.primesLE, (2*log p*log x-log x^2) := by
      rw [theta_eq_sum_primesLE, sum_sub_distrib,sum_const,nsmul_eq_mul,
        Nat.primesLE_card_eq_primeCounting,←sum_mul,←mul_sum]
    _ ≤ ∑ p ∈ ⌊x⌋₊.primesLE, (Λ p)^2 := by
      apply sum_le_sum
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
      nlinarith [sq_nonneg (log p-log x)]
    _ ≤ mass x := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem mass_limit : Tendsto (fun x => mass x/(x*log x)) atTop (𝓝 1) := by
  have hpc : Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting:ℝ)*log x/x) atTop (𝓝 1) := by
    have hh := tendsto_theta_div_atTop.add
      isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
    rw [add_zero] at hh
    exact hh.congr (fun x => by simp only [id_eq]; ring)
  have low := (tendsto_theta_div_atTop.const_mul 2).sub hpc
  norm_num at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_psi_div_atTop
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have h1 : 0 < x := by linarith
    have h2 := Real.log_pos hx
    apply (le_div_iff₀ (by positivity : 0 < x*log x)).mpr
    apply le_trans _ (mass_lower x)
    exact le_of_eq (by field_simp)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have h1 : 0 < x := by linarith
    have h2 := Real.log_pos hx
    apply (div_le_iff₀ (by positivity : 0 < x*log x)).mpr
    exact (mass_upper x).trans_eq (by field_simp)

theorem mass_scaled {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => mass (x*u)/(x*log x)) atTop (𝓝 u) := by
  have h1 := mass_limit.comp (tendsto_id.atTop_mul_const hu)
  have hh := ((tendsto_log_atTop.const_div_atTop (log u)).const_add 1)
  have hm := (h1.mul hh).mul_const u
  rw [add_zero,one_mul,one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_id.atTop_mul_const hu).eventually
      (eventually_gt_atTop 1)] with x hx hxu
  change 1 < x*u at hxu
  have hx0 : 0 < x := by linarith
  have hx1 := Real.log_pos hx
  have hx2 := Real.log_pos hxu
  change mass (x*u)/(x*u*log (x*u))*(1+log u/log x)*u = _
  field_simp
  rw [Real.log_mul hx0.ne' hu.ne']

end
end MEdge

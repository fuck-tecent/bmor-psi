import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTProduct
open Finset Filter Real ChenCore
open scoped Classical Topology
noncomputable section
namespace Boundary
variable {x p : ℕ} {S : Finset ℕ}

lemma y_inf : Tendsto y atTop atTop := Real.tendsto_exp_atTop.comp u_inf

lemma factor_limit : Tendsto factor atTop (𝓝 constant) := by
  have he : Multipliable euler := Real.multipliable_of_summable_log euler_pos euler_sum
  have ht : Tendsto (fun x => ⌈y x⌉₊) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [y_inf.eventually_ge_atTop m] with x hx
    exact Nat.cast_le.mp (hx.trans (Nat.le_ceil _))
  apply (he.hasProd.tendsto_prod_nat.comp ht).congr
  intro x
  unfold factor Y
  exact (prod_filter_of_ne (fun p _ hp => by
    by_contra h
    exact hp (ite_eq_right (fun hh => h hh.1)))).symm

lemma large_le (hS : ∀ p ∈ S, Nat.Prime p ∧ y x ≤ (p:ℝ)) :
    0 ≤ survive g S ∧ survive g S ≤ 1 ∧ 1-survive g S ≤ (S.card:ℝ)*(2/y x) := by
  induction S using Finset.induction_on with
  | empty => simp [survive]
  | @insert p S hp ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih (fun p h => hS p (mem_insert_of_mem h))
    obtain ⟨h₃,h₄⟩ := hS p (mem_insert_self ..)
    obtain ⟨ha,hb⟩ := g_ok h₃
    have hv : (2:ℝ) ≤ p := by exact_mod_cast h₃.two_le
    have he : g p ≤ 2/y x := by
      unfold g
      rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) (show 0 < y x from exp_pos _)]
      linarith
    rw [show survive g (insert p S) = (1-g p) * survive g S from prod_insert hp,
      card_insert_of_notMem hp,Nat.cast_add_one]
    exact ⟨mul_nonneg (sub_nonneg.mpr hb) h₀,
      (mul_le_of_le_one_left h₀ (sub_le_self _ ha)).trans h₁,
      by linarith [mul_le_of_le_one_right ha h₁]⟩

lemma count_divs (hx : 2 ≤ x) : ((right x).card:ℝ) ≤ 4*log x := by
  have hs : right x ⊆ (2*x).primeFactors := (filter_subset _ _).trans (filter_subset _ _)
  have hpow : (2:ℕ)^(right x).card ≤ 2*x := by
    rw [← prod_const]
    exact (prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (hs hp)).two_le).trans
      (Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
        (Nat.prod_primeFactors_dvd _)))
  have hh := log_le_log (by positivity : (0:ℝ) < 2^(right x).card)
    (by exact_mod_cast hpow : (2:ℝ)^(right x).card ≤ 2*x)
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hh
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (right x).card,
    Real.log_le_log (by norm_num) (by exact_mod_cast hx : (2:ℝ) ≤ x)]

lemma log_inf : Tendsto (fun x : ℕ => log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma large_limit : Tendsto (fun x => survive g (right x)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [u_big,eventually_ge_atTop 2,log_inf.eventually_ge_atTop 1,
    log_inf.eventually (eventually_gt_atTop (8/ε))] with x hy hx hL hε
  have hu := large_le (x:=x) (S:=right x) (by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1
    exact ⟨hpr,le_of_not_gt (fun h => hn (mem_Y.mpr ⟨h,hpr⟩))⟩)
  have hL' : 0 < log x := by linarith
  have hh : (log x)^2 ≤ y x := (pow_le_pow_right₀ hL (by decide : 2 ≤ 10)).trans hy
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2.1),neg_sub]
  apply lt_of_le_of_lt hu.2.2
  have h : 8 / log x < ε :=
    (div_lt_iff₀ hL').mpr (by linarith [(div_lt_iff₀ he).mp hε])
  apply lt_of_le_of_lt _ h
  apply (mul_le_mul (count_divs hx) (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) hh) (div_nonneg (by norm_num) (exp_pos _).le) (by positivity)).trans
  exact le_of_eq (by field_simp;norm_num)

lemma normalization : Tendsto (fun x => adapt x / series x) atTop (𝓝 1) := by
  have ht := (factor_limit.div_const constant).mul large_limit
  rw [div_self const_pos.ne',mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1,y_inf.eventually (eventually_gt_atTop 2)] with x hx hy
  exact (tail_id hx hy).symm

end Boundary
end

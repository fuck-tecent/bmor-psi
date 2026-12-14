import Conjectures.Goldbach.BwSphereMeanSquare.Base
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace Sphere
open GoldbachDensity Finset Filter Real
open scoped Topology
noncomputable section

lemma prod_full {m R : ℕ} (hm : 0 < m) (he : Even m) (hr : m ≤ R) (hr2 : 2 ≤ R) :
    (∏ p ∈ primesThrough R, (1 + localTerm m p)) =
      2 * (∏ p ∈ range (R+1), twin p) * D m := by
  have eq (p : ℕ) (hp : p ∈ primesThrough R) :
      1 + localTerm m p = (if p = 2 then 2 else 1) * twin p *
        (if 2 < p ∧ p ∣ m then 1 + 1/((p:ℝ)-2) else 1) := by
    have h := (mem_filter.mp hp).2
    by_cases h2 : p = 2
    · subst p
      norm_num [localTerm,even_iff_two_dvd.mp he,twin]
    have h3 : 2 < p := lt_of_le_of_ne h.two_le (Ne.symm h2)
    have h4 : (2:ℝ) < p := by exact_mod_cast h3
    have h5 : (p:ℝ)-1 ≠ 0 := by linarith
    have h6 : (p:ℝ)-2 ≠ 0 := by linarith
    by_cases hd : p ∣ m
    · simp only [localTerm,hd,twin,h,h3,and_self,ite_true,ite_false,h2]
      field_simp
      ring
    simp [localTerm,hd,twin,h,h3,h2]
    ring
  have h2 : 2 ∈ primesThrough R :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have ht : (∏ p ∈ primesThrough R, twin p) = ∏ p ∈ range (R+1), twin p := by
    refine prod_subset (filter_subset ..) ?_
    intro p hp hn
    exact ite_eq_right fun hh => hn (mem_filter.mpr ⟨hp,hh.1⟩)
  have hd : (primesThrough R).filter (fun p => 2 < p ∧ p ∣ m) =
      m.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [primesThrough,mem_filter,mem_range,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨h.1.2,h.2.2,hm.ne'⟩,h.2.1⟩,
      fun h => ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hm h.1.2.1).trans hr),h.1.1⟩,h.2,h.1.2.1⟩⟩
  rw [prod_congr rfl eq,prod_mul_distrib,prod_mul_distrib,ht,prod_ite_eq',if_pos h2,
    ← prod_filter,hd]
  rfl

lemma larger_cut (m P R : ℕ) (hr : P ≤ R) :
    truncatedSingular m P =
      ∑ s ∈ (primesThrough R).powerset, if modulusOf s ≤ P then localProduct m s else 0 := by
  unfold truncatedSingular
  apply sum_subset
  · intro s hs
    exact mem_powerset.mpr ((mem_powerset.mp hs).trans (filter_subset_filter _ (range_mono (by omega))))
  intro s hs h
  refine ite_eq_right fun hle => h (mem_powerset.mpr ?_)
  intro p hp
  have hf (q) (hq : q ∈ s) := (mem_filter.mp (mem_powerset.mp hs hq)).2
  have hs0 : 0 < modulusOf s := prod_pos (fun q hq => (hf q hq).pos)
  have hpm : p ∣ modulusOf s := dvd_prod_of_mem id hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hs0 hpm).trans hle)),hf p hp⟩

theorem tail {ε : ℝ} (heps : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m P : ℕ), 0 < m → Even m → 0 < P →
      |S m - truncatedSingular m P| ≤ C*(m:ℝ)^ε/Real.sqrt P := by
  obtain ⟨C,hC,hbound⟩ := weighted_euler_bound heps
  refine ⟨C,hC,?_⟩
  intro m P hm he hp
  have hsp : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have ht : Tendsto (fun R : ℕ => ∏ p ∈ range (R+1), twin p) atTop (𝓝 C2) :=
    (hasProd_twin.multipliable.hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)
  rw [S_eq_two_C2_singular]
  apply le_of_tendsto ((((ht.const_mul 2).mul_const (D m)).sub_const (truncatedSingular m P)).abs)
  filter_upwards [eventually_ge_atTop P,eventually_ge_atTop m,eventually_ge_atTop 2] with R hr hr' hr2
  rw [← prod_full hm he hr' hr2,prod_one_add,larger_cut m P R hr,← sum_sub_distrib]
  apply (le_div_iff₀' hsp).2
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hsp.le)
  rw [Finset.mul_sum]
  apply le_trans _ ((weighted_singular_sum m R).le.trans (hbound m R hm))
  apply sum_le_sum
  intro s _
  change Real.sqrt P * |localProduct m s - (if modulusOf s ≤ P then localProduct m s else 0)| ≤ _
  split_ifs with h
  · simp only [sub_self,abs_zero,mul_zero]; positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp h).le)) (abs_nonneg _)
end
end Sphere

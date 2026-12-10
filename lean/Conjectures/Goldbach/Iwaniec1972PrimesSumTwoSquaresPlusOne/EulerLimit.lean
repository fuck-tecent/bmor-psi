import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.UpperMean

open Finset Filter Real
namespace IwaniecShift

private theorem interval_cancel {m n : ℕ} (hmn : m ≤ n) :
    inverseSieveProduct m n * sieveEuler (n+1) = sieveEuler (m+1) := by
  induction n,hmn using Nat.le_induction with
  | base => simp [inverseSieveProduct,Ioc_eq_empty_of_le (le_refl m)]
  | succ p hp ih =>
    let q := p+1
    have hm : m ≤ p := hp
    have he : inverseSieveProduct m (p+1) = (if q.Prime ∧ q % 4 = 3 then
        1+1/((q:ℝ)-2) else 1) * inverseSieveProduct m p := by
      unfold inverseSieveProduct
      rw [← insert_Ioc_right_eq_Ioc_add_one hm]
      dsimp only [q]
      by_cases h : (p+1).Prime ∧ (p+1) % 4 = 3 <;> simp [filter_insert,h]
    have he' : sieveEuler (q+1) = (if q.Prime ∧ q % 4 = 3 then
        1-1/((q:ℝ)-1) else 1) * sieveEuler q := by
      by_cases h : q.Prime ∧ q % 4 = 3 <;> simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
    rw [he,he']
    by_cases h : q.Prime ∧ q % 4 = 3
    · have h3 := h.2
      have hh : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
      have hc : (1+1/((q:ℝ)-2))*(1-1/((q:ℝ)-1))=1 := by
        field_simp [show (q:ℝ)-2 ≠ 0 by linarith,show (q:ℝ)-1 ≠ 0 by linarith]
        ring
      rw [ite_eq_left h,ite_eq_left h,mul_mul_mul_comm,hc,one_mul]
      exact ih
    · simpa only [ite_eq_right h,one_mul] using ih

theorem sieveEuler_pos (z : ℕ) : 0 < sieveEuler z := by
  apply prod_pos
  intro p hp
  have h3 := (mem_filter.mp hp).2.2
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

/-- The normalized discrete density has a positive limit. -/
theorem sieveEuler_limit : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun z : ℕ => sieveEuler z * Real.sqrt (Real.log z)) atTop (nhds c) := by
  obtain ⟨C,hC,hI⟩ := mertens_inert_product
  let F (n : ℕ) := Real.log (sieveEuler (n+1)) + Real.log (Real.log n)/2
  have hest (m n : ℕ) (hm : 2 ≤ m) (h : m ≤ n) : |F m - F n| ≤ C/Real.log m := by
    have hh := hI m n hm h
    have hre := interval_cancel h
    have hr := (eq_div_iff (sieveEuler_pos (n+1)).ne').mpr hre
    rw [hr,Real.log_div (sieveEuler_pos _).ne' (sieveEuler_pos _).ne'] at hh
    convert hh using 2
    dsimp [F]
    ring
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero : Tendsto (fun n : ℕ => C/Real.log n) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht
  have hf : CauchySeq F := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop (2:ℕ)).and (hzero.eventually_lt_const hε)).exists
    exact ⟨m,fun n hn => by rw [dist_comm,Real.dist_eq]; exact (hest m n hm hn).trans_lt he⟩
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hf
  have hlim : Tendsto (fun n : ℕ => sieveEuler (n+1)*Real.sqrt (Real.log n)) atTop (nhds (Real.exp b)) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp hb).congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    simp [F,Real.exp_add,Real.exp_half,Real.exp_log (sieveEuler_pos _),Real.exp_log hlog]
  let r (n : ℕ) : ℝ := if n.Prime ∧ n % 4 = 3 then 1-1/((n:ℝ)-1) else 1
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h22 : Tendsto (fun n : ℕ => 1/((n:ℝ)-1)) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht'
  have h1 : Tendsto (fun n : ℕ => 1-1/((n:ℝ)-1)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:= (1:ℝ))).sub h22
  have hr : Tendsto r atTop (nhds 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      dsimp [r]; split_ifs <;> first | rfl | linarith [show 0 ≤ 1/((n:ℝ)-1) by exact div_nonneg zero_le_one (by linarith)]
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      dsimp [r]; split_ifs <;> first | rfl | linarith [show 0 ≤ 1/((n:ℝ)-1) by exact div_nonneg zero_le_one (by linarith)]
  refine ⟨Real.exp b,Real.exp_pos _,?_⟩
  have hs := hlim.div hr (by norm_num)
  rw [div_one] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have eq : sieveEuler (n+1) = r n * sieveEuler n := by
    by_cases h : n.Prime ∧ n % 4 = 3 <;> simp [r,sieveEuler,inertPrimes,range_add_one,filter_insert,h]
  have hnz : r n ≠ 0 := by
    dsimp [r]; split_ifs
    · exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))).ne'
    · norm_num
  change (sieveEuler (n+1)*Real.sqrt (Real.log n)) / r n = _
  rw [eq]; field_simp

end IwaniecShift

import Mathlib

private theorem lowerGs (x : ℝ) (hx : 0 ≤ x) :
    x / (1 + x^2 / 2) ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (by positivity) (Real.cosh_pos x)]
  have hs := Real.self_le_sinh_iff.mpr hx
  have hp := hx.trans hs
  have hsq : x^2 ≤ Real.sinh x ^ 2 := by gcongr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, show Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 by
    linarith [Real.cosh_sq_sub_sinh_sq x]]
  nlinarith only [hsq, sq_nonneg (Real.sinh x * x^2)]

private theorem pointGs (K β y t : ℝ) (hk : 6 ≤ K)
    (hb : 1-3/(4*K) ≤ β) (hu : β ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 4)
    (ht : 0 < t) (he : 64*K*t^2 = 1) :
    K*(y*t) ≤ (K+1)*Real.tanh (β*y*t) := by
  have kp : 0 < K := by linarith
  have hb' := (le_div_iff₀ (by positivity : 0 < 4*K)).mp (show 1-β ≤ 3/(4*K) by linarith)
  have bp : 0 ≤ β := by nlinarith
  have bc : β*(K+1) ≥ K+1/8 := by
    apply le_of_mul_le_mul_left _ kp
    nlinarith only [mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ K+1), hk]
  have hxy : β*y*t ≤ 4*t := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    nlinarith
  have hsq : (β*y*t)^2 ≤ (4*t)^2 := by gcongr
  have hc : K*(1+(β*y*t)^2/2) ≤ β*(K+1) := by
    nlinarith only [bc, he, mul_le_mul_of_nonneg_left hsq kp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lowerGs (β*y*t) (by positivity)) (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ y*t)]

theorem Conjectures.Goldbach.Gs02OverlapToBranch : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let a := fun i : ℕ => if i ∈ P then 1+(i:ℝ)/n else 0
      let D := ∑ p ∈ P, (a p)^2
      let b := fun (l p : ℕ) => if l ≤ p ∧ p < l+n/8 then (0:ℝ) else a (n-p)
      (∀ l : ℕ, D ≤ (k:ℝ)*(∑ p ∈ P, a p*b l p)) →
      ∀ l : ℕ, ∀ β : ℝ, 1-3/(4*(k:ℝ)) ≤ β → β ≤ 1 →
        ∃ t : ℝ, 0 < t ∧ 64*(k:ℝ)*t^2 ≥ 1 ∧
          D*t = ∑ p ∈ P, a p * Real.tanh (β*(a p+b l p)*t)) := by
  classical
  intro n hn _ P k a D b hover l β hb hu
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk : 6 ≤ (k : ℝ) := by
    have h : 5 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    exact_mod_cast (show 6 ≤ k by unfold k; omega)
  have kp : 0 < (k : ℝ) := by linarith
  have ha (i : ℕ) : 0 ≤ a i ∧ a i ≤ 2 := by
    unfold a
    split
    next hi =>
      have hi' : (i : ℝ) < n := by
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
      exact ⟨by positivity, by linarith [(div_lt_one hn').mpr hi']⟩
    next => norm_num
  have hbl (i : ℕ) : 0 ≤ b l i ∧ b l i ≤ 2 := by
    unfold b
    split
    · norm_num
    · exact ha _
  let r := Real.sqrt (1/(64*(k:ℝ)))
  have hr : 0 < r := by unfold r; positivity
  have he : 64*(k:ℝ)*r^2 = 1 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hr1 : r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg r)]
  let f := fun t : ℝ => ∑ p ∈ P, a p * Real.tanh (β*(a p+b l p)*t)
  have lo : D*r ≤ f r := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
    calc
      _ ≤ (k:ℝ)*((D + ∑ p ∈ P, a p*b l p)*r) := by
        linarith only [mul_le_mul_of_nonneg_right (hover l) hr.le]
      _ = ∑ p ∈ P, a p * ((k:ℝ)*((a p+b l p)*r)) := by
        unfold D
        rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := by
        unfold f
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p _
        rw [mul_left_comm ((k:ℝ)+1)]
        exact mul_le_mul_of_nonneg_left (pointGs k β _ r hk hb hu
          (add_nonneg (ha p).1 (hbl p).1) (by linarith [(ha p).2, (hbl p).2]) hr he) (ha p).1
  have hi : f 1 ≤ D*1 := by
    rw [mul_one]
    apply Finset.sum_le_sum
    intro p hp
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ (ha p).1
    refine (Real.tanh_lt_one _).le.trans ?_
    simp only [a, ite_eq_left hp]
    exact le_add_of_nonneg_right (by positivity)
  have ct : Continuous Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  have cf : Continuous f := by
    unfold f
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (ct.comp (continuous_const.mul continuous_id))
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hr1
    ((continuous_const.mul continuous_id).sub cf : Continuous (fun t => D*t-f t)).continuousOn
    (show (0:ℝ) ∈ Set.Icc (D*r-f r) (D*1-f 1) from ⟨sub_nonpos.mpr lo, sub_nonneg.mpr hi⟩)
  refine ⟨t, hr.trans_le ht.1, ?_, sub_eq_zero.mp ht'⟩
  exact he.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht.1 2) (by positivity))

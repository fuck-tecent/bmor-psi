import Mathlib

theorem Conjectures.Goldbach.Gs02RestoreAndExtract : (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let a := fun i : ℕ => if i ∈ P then 1+(i:ℝ)/n else 0
      let D := ∑ p ∈ P, (a p)^2
      let b := fun (l p : ℕ) => if l ≤ p ∧ p < l+n/8 then (0:ℝ) else a (n-p)
      let β := 1-1/(2*(k:ℝ))
      (∃ t : ℝ, 0 < t ∧ 64*(k:ℝ)*t^2 ≥ 1 ∧
        D*t = ∑ p ∈ P, a p * Real.tanh (β*(a p+b 0 p)*t)) →
      (∃ s : ℝ, 0 < s ∧ 64*(k:ℝ)*s^2 ≥ 1 ∧
        D*s = ∑ p ∈ P, a p * Real.tanh (β*(a p+a (n-p))*s)) ∧
      (∃ p ∈ P, ∃ q ∈ P, p+q=n)) := by
  classical
  intro n hn _ P k a D b β h
  obtain ⟨t, ht, hsize, he⟩ := h
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.succ_pos (Nat.log 2 n)
  have hb : 0 < β := sub_pos.mpr ((div_lt_one (by linarith : 0 < 2*(k:ℝ))).mpr (by linarith))
  have hbl : β < 1 := sub_lt_self _ (by positivity)
  have ha (i : ℕ) : 0 ≤ a i := by unfold a; split <;> positivity
  have hp (i : ℕ) (hi : i ∈ P) : 1 ≤ a i := by
    simp only [a, ite_eq_left hi]
    exact le_add_of_nonneg_right (by positivity)
  have mono : Monotone Real.tanh := by
    intro x y hxy
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    have hs := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
    rw [Real.sinh_sub] at hs
    linarith only [hs]
  let F := fun x : ℝ => ∑ p ∈ P, a p * Real.tanh (β*(a p+a (n-p))*x)
  have hl : D*t ≤ F t := by
    rw [he]
    apply Finset.sum_le_sum
    intro p _
    have hbp : b 0 p ≤ a (n-p) := by unfold b; split; exact ha _; exact le_rfl
    exact mul_le_mul_of_nonneg_left (mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hbp _) hb.le) ht.le)) (ha _)
  constructor
  · let u := max t 1
    have hu : F u ≤ D*u := by
      unfold D
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hmem
      rw [sq, mul_assoc (a p) (a p)]
      exact mul_le_mul_of_nonneg_left ((Real.tanh_lt_one _).le.trans
        (one_le_mul_of_one_le_of_one_le (hp p hmem) (le_max_right _ _))) (ha _)
    have hc : Continuous Real.tanh := by
      simp_rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
        funext fun x => Real.tanh_eq_sinh_div_cosh x]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
    have cf : Continuous (fun x => D*x - F x) := by
      refine Continuous.sub (f := fun x => D*x) (g := F) (continuous_const.mul continuous_id) ?_
      unfold F
      apply continuous_finsetSum
      intro p _
      apply Continuous.mul continuous_const
      exact hc.comp (show Continuous (fun x : ℝ => β*(a p+a (n-p))*x) from continuous_const.mul continuous_id)
    obtain ⟨s, hs, hz⟩ := intermediate_value_Icc (show t ≤ u from le_max_left _ _)
      cf.continuousOn (show (0:ℝ) ∈ Set.Icc (D*t - F t) (D*u - F u) from
        ⟨sub_nonpos.mpr hl, sub_nonneg.mpr hu⟩)
    exact ⟨s, ht.trans_le hs.1, hsize.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le hs.1 2) (by positivity)), sub_eq_zero.mp hz⟩
  · by_contra hno
    have hne : P.Nonempty := ⟨3, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Nat.prime_three⟩⟩
    apply (not_lt_of_ge hl)
    unfold D
    rw [Finset.sum_mul]
    apply Finset.sum_lt_sum_of_nonempty hne
    intro p hmem
    have hnp : n-p ∉ P := by
      intro hq
      have hpn := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2
      exact hno ⟨p, hmem, n-p, hq, by omega⟩
    have hz : a (n-p) = 0 := ite_eq_right hnp
    have hap : 0 < a p := lt_of_lt_of_le zero_lt_one (hp p hmem)
    rw [hz, add_zero, sq, mul_assoc (a p) (a p)]
    apply mul_lt_mul_of_pos_left _ hap
    let x := β*a p*t
    have hx : 0 < x := by unfold x; positivity
    obtain ⟨c, hcx, hc⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
      Real.continuous_sinh.continuousOn (fun y _ => Real.hasDerivAt_sinh y)
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at hc
    have htx : Real.tanh x ≤ x := by
      rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x), ← hc, mul_comm x]
      exact mul_le_mul_of_nonneg_right (Real.cosh_strictMonoOn.monotoneOn
        hcx.1.le hx.le hcx.2.le) hx.le
    exact htx.trans_lt (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hap hbl) ht)

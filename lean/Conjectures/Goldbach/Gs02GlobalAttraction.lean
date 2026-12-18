import Mathlib

theorem Conjectures.Goldbach.Gs02GlobalAttraction : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ D t x : ℝ, 0 < D → 0 < t → D*t = F t → 0 < x →
        let G := fun y : ℝ => F y/D
        Filter.Tendsto (fun m : ℕ => (G^[m]) x) Filter.atTop (nhds t)) := by
  intro S A B hS hAB F D t x hD ht hfix hx G
  have hc : Continuous Real.tanh := by
    simp only [show Real.tanh = fun z => Real.sinh z / Real.cosh z from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun z => (Real.cosh_pos z).ne'
  have hm : Monotone Real.tanh := by
    intro u v huv
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
    rcases huv.eq_or_lt with rfl | h
    · exact le_rfl
    have hp := Real.sinh_pos_iff.mpr (sub_pos.mpr h)
    rw [Real.sinh_sub] at hp
    linarith
  have hr : StrictAntiOn (fun z => Real.tanh z / z) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi _) (hc.continuousOn.div
      continuousOn_id fun z hz => ne_of_gt hz) ?_
    intro z hz
    have hp : 0 < z := interior_subset hz
    have hd := ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z)
      (Real.cosh_pos z).ne').div (hasDerivAt_id' z) hp.ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    change deriv (Real.sinh / Real.cosh / fun x => x) z < 0
    rw [hd.deriv, Pi.div_apply]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hp)
    rw [mul_one, ← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq]
    have hcp := Real.cosh_pos z
    have hlt := lt_mul_of_one_lt_right (Real.sinh_pos_iff.mpr hp) (Real.one_lt_cosh.mpr hp.ne')
    field_simp
    linarith [Real.self_lt_sinh_iff.mpr hp]
  have cont : Continuous G := by
    unfold G F
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      (hc.comp (continuous_const.mul continuous_id'))).div_const _
  have mono : Monotone G := by
    intro u v huv
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hm (mul_le_mul_of_nonneg_left huv (hAB i hi).2.le))
        (hAB i hi).1.le) hD.le
  have cross (u v : ℝ) (hu : 0 < u) (huv : u < v) : G v * u < G u * v := by
    unfold G F
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hD,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty hS fun i hi => ?_
    obtain ⟨ha,hb⟩ := hAB i hi
    have pu := mul_pos hb hu
    have pv := mul_pos hb (hu.trans huv)
    have h := (div_lt_div_iff₀ pv pu).mp (hr (a := B i * u) (b := B i * v) pu pv (mul_lt_mul_of_pos_left huv hb))
    rw [mul_assoc, mul_assoc]
    apply mul_lt_mul_of_pos_left _ ha
    apply lt_of_mul_lt_mul_left _ hb.le
    simpa only [mul_left_comm] using h
  have gt : Function.IsFixedPt G t := by
    change F t / D = t
    rw [← hfix, mul_div_cancel_left₀ _ hD.ne']
  have up (y : ℝ) (hy : 0 < y) (h : y < t) : y < G y := by
    have p := cross y t hy h
    rw [gt.eq, mul_comm t] at p
    exact lt_of_mul_lt_mul_right p ht.le
  have down (y : ℝ) (h : t < y) : G y < y := by
    have p := cross t y ht h
    rw [gt.eq, mul_comm t] at p
    exact lt_of_mul_lt_mul_right p ht.le
  have finish (y : ℝ) (hy : 0 < y)
      (lim : Filter.Tendsto (fun n : ℕ => G^[n] x) Filter.atTop (nhds y)) :
      Filter.Tendsto (fun n : ℕ => G^[n] x) Filter.atTop (nhds t) := by
    have e : G y = y := isFixedPt_of_tendsto_iterate lim cont.continuousAt
    rcases lt_trichotomy y t with h | h | h
    · exact ((up y hy h).ne e.symm).elim
    · exact h ▸ lim
    · exact ((down y h).ne e).elim
  rcases lt_or_ge x t with h | h
  · have b : BddAbove (Set.range fun n : ℕ => G^[n] x) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact ((mono.iterate n) h.le).trans_eq (gt.iterate n).eq
    exact finish _ (hx.trans_le (le_ciSup b 0))
      (tendsto_atTop_ciSup (mono.monotone_iterate_of_le_map (up x hx h).le) b)
  · have lb (n : ℕ) : t ≤ G^[n] x :=
      (gt.iterate n).eq.symm.trans_le ((mono.iterate n) h)
    have b : BddBelow (Set.range fun n : ℕ => G^[n] x) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact lb n
    have he : G x ≤ x := h.eq_or_lt.elim (fun e => by rw [← e, gt.eq]) fun p => (down x p).le
    exact finish _ (ht.trans_le (le_ciInf lb))
      (tendsto_atTop_ciInf (mono.antitone_iterate_of_map_le he) b)

import Mathlib

theorem Conjectures.Goldbach.GranvilleShortDivisorExceptionalTail : (by
  classical
  exact let Δ := fun u : ℕ => sSup {k : ℕ | ∃ t : ℝ,
      k = (u.divisors.filter (fun g : ℕ => Real.exp t < (g : ℝ) ∧
        (g : ℝ) ≤ Real.exp (t + 1))).card}
    let bad := fun (B N : ℝ) => ((Finset.Icc 1 ⌊B * N⌋₊).filter (fun u : ℕ =>
      (Real.log (Real.log N)) ^ 4 < (Δ u : ℝ))).card
    (
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
        (∑ u ∈ Finset.Icc 1 ⌊X⌋₊, (Δ u : ℝ)) ≤ C * X * (Real.log (Real.log X)) ^ (11 / 4 : ℝ)
    ) →
    (∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in Filter.atTop,
      (bad B N : ℝ) ≤ C * N * (Real.log (Real.log N)) ^ (-(5 / 4 : ℝ))) ∧
    (
      ∀ B : ℝ, 0 < B → Filter.Tendsto (fun N : ℝ => (bad B N : ℝ) / N)
        Filter.atTop (nhds 0)
    )) := by
  classical
  intro Δ bad h
  obtain ⟨C,hC,hm⟩ := h
  have ll : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have tail (B : ℝ) (hB : 0 < B) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in Filter.atTop,
      (bad B N : ℝ) ≤ K * N * (Real.log (Real.log N)) ^ (-(5 / 4 : ℝ)) := by
    refine ⟨C*B*2^(11/4:ℝ), by positivity, ?_⟩
    have tb : Filter.Tendsto (fun N : ℝ => B*N) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop hB
    filter_upwards [tb.eventually hm, (Real.tendsto_log_atTop.comp tb).eventually (Filter.eventually_gt_atTop 1),
      Filter.eventually_gt_atTop (1:ℝ), Filter.eventually_ge_atTop B,
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 2)] with N s t p q r
    change 1 < Real.log (B*N) at t
    change 2 ≤ Real.log N at r
    have hN : 0 < N := by linarith
    have pos := Real.log_pos (show 1 < Real.log N by linarith)
    have cmp : Real.log (Real.log (B*N)) ≤ 2 * Real.log (Real.log N) := by
      have l : Real.log (B*N) ≤ Real.log N * Real.log N := by
        rw [Real.log_mul hB.ne' hN.ne']
        nlinarith [Real.log_le_log hB q]
      have u := Real.log_le_log (by linarith : 0 < Real.log (B*N)) l
      rw [Real.log_mul (by linarith : Real.log N ≠ 0) (by linarith), ← two_mul] at u
      exact u
    let S := Finset.Icc 1 ⌊B*N⌋₊
    let T := S.filter fun u => (Real.log (Real.log N)) ^ 4 < (Δ u : ℝ)
    apply le_of_mul_le_mul_right _ (pow_pos pos 4)
    calc
      _ = ∑ _u ∈ T, (Real.log (Real.log N)) ^ 4 := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ u ∈ T, (Δ u : ℝ) := Finset.sum_le_sum fun _ hu => (Finset.mem_filter.mp hu).2.le
      _ ≤ ∑ u ∈ S, (Δ u : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (by intros; positivity)
      _ ≤ C*(B*N)*(Real.log (Real.log (B*N)))^(11/4:ℝ) := s
      _ ≤ C*(B*N)*(2*Real.log (Real.log N))^(11/4:ℝ) := by
        have z : 0 ≤ Real.log (Real.log (B*N)) :=
          Real.log_nonneg t.le
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z cmp (by norm_num)) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pos.le, mul_assoc (C*B*2^(11/4:ℝ)*N),
          ← Real.rpow_natCast (Real.log (Real.log N)) 4, ← Real.rpow_add pos,
          show -(5/4:ℝ)+(↑(4:ℕ):ℝ)=11/4 by norm_num]
        ring
  refine ⟨tail,?_⟩
  intro B hB
  obtain ⟨K,_,hk⟩ := tail B hB
  have lim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/4)).comp ll).const_mul K
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) hN.le
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ), hk] with N hN b
  apply (div_le_iff₀ hN).mpr
  exact b.trans_eq (mul_right_comm _ _ _)

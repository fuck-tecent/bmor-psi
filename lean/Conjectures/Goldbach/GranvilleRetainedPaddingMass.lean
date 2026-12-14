import Mathlib

theorem Conjectures.Goldbach.GranvilleRetainedPaddingMass : (by
  classical
  exact ∀ (Q : Finset ℕ) (L η c : ℝ),
    1 < L → 0 < η → 0 ≤ c → c ≤ 2 * L →
    (∀ p ∈ Q, 2 ≤ p) →
    (∑ p ∈ Q, 1 / (p : ℝ)) ≤ Real.log L →
    (∑ p ∈ Q, Real.log (p : ℝ) / p) ≤ L →
    let S := ∏ p ∈ Q, (1 + 4 / (p : ℝ))
    let M : ℝ := ∑ j ∈ Finset.Icc 0 ⌊100 * L / η⌋₊, ∑ U ∈ Q.powerset,
      let y := c + ∑ p ∈ U, Real.log (p : ℝ)
      if (U.card : ℝ) ≤ 100 * Real.log L ∧ (j : ℝ) * η ≤ y ∧ y < (j + 1 : ℝ) * η
      then ∏ p ∈ U, 4 / (p : ℝ) else 0
    S / 2 ≤ M ∧ M ≤ S) := by
  intro Q L η c hL hη hc0 hc hQ h1 h2
  dsimp only
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hLpos : 0 < L := by linarith
  have key : ∀ (g : ℕ → ℝ), (∀ p, 0 ≤ g p) → ∀ (R : Finset ℕ),
      ∑ U ∈ R.powerset, (∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, g p) ≤
        (∏ p ∈ R, (1 + 4 / (p:ℝ))) * ∑ p ∈ R, 4 / (p:ℝ) * g p := by
    intro g hg R
    refine Finset.induction_on R ?_ ?_
    · simp
    · intro x R hx ih
      rw [Finset.sum_powerset_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
      have hP : ∑ t ∈ R.powerset, ∏ p ∈ t, 4 / (p:ℝ) = ∏ p ∈ R, (1 + 4 / (p:ℝ)) :=
        (Finset.prod_one_add R).symm
      have e : ∀ t ∈ R.powerset, (∏ p ∈ insert x t, 4 / (p:ℝ)) * (∑ p ∈ insert x t, g p)
          = 4 / (x:ℝ) * g x * (∏ p ∈ t, 4 / (p:ℝ))
            + 4 / (x:ℝ) * ((∏ p ∈ t, 4 / (p:ℝ)) * (∑ p ∈ t, g p)) := by
        intro t ht
        have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
        rw [Finset.prod_insert hxt, Finset.sum_insert hxt]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP]
      have hax : (0:ℝ) ≤ 4 / (x:ℝ) := by positivity
      have hPn : 0 ≤ ∏ p ∈ R, (1 + 4 / (p:ℝ)) :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hTn : 0 ≤ ∑ p ∈ R, 4 / (p:ℝ) * g p :=
        Finset.sum_nonneg (fun p _ => mul_nonneg (by positivity) (hg p))
      nlinarith [mul_nonneg hax (sub_nonneg.mpr ih), sub_nonneg.mpr ih,
        mul_nonneg hax (mul_nonneg (mul_nonneg hax (hg x)) hPn)]
  have hS : ∏ p ∈ Q, (1 + 4 / (p:ℝ)) = ∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ) :=
    Finset.prod_one_add Q
  have k1 := key (fun _ => 1) (fun _ => zero_le_one) Q
  have k2 := key (fun p => Real.log (p:ℝ)) (fun p => Real.log_natCast_nonneg p) Q
  beta_reduce at k1 k2
  rw [hS] at k1 k2
  have hSn : 0 ≤ ∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ) :=
    Finset.sum_nonneg (fun U _ => Finset.prod_nonneg (fun p _ => by positivity))
  have e1 : ∑ p ∈ Q, 4 / (p:ℝ) * 1 = 4 * ∑ p ∈ Q, 1 / (p:ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro p _; ring
  have e2 : ∑ p ∈ Q, 4 / (p:ℝ) * Real.log (p:ℝ) = 4 * ∑ p ∈ Q, Real.log (p:ℝ) / p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro p _; ring
  rw [e1] at k1
  rw [e2] at k2
  have hA : ∑ U ∈ Q.powerset, (∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, (1:ℝ))
      ≤ (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) * (4 * Real.log L) :=
    le_trans k1 (mul_le_mul_of_nonneg_left (by linarith) hSn)
  have hB : ∑ U ∈ Q.powerset, (∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, Real.log (p:ℝ))
      ≤ (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) * (4 * L) :=
    le_trans k2 (mul_le_mul_of_nonneg_left (by linarith) hSn)
  have uniq : ∀ (y : ℝ), 0 ≤ y → ∀ j : ℕ, (j:ℝ) * η ≤ y → y < ((j:ℝ) + 1) * η →
      j = ⌊y / η⌋₊ := by
    intro y hy j hj1 hj2
    exact ((Nat.floor_eq_iff (div_nonneg hy hη.le)).mpr
      ⟨(le_div_iff₀ hη).mpr hj1, (div_lt_iff₀ hη).mpr hj2⟩).symm
  rw [Finset.sum_comm, hS]
  constructor
  · have hlow : (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) / 2 ≤
        ∑ U ∈ Q.powerset, ((∏ p ∈ U, 4 / (p:ℝ))
          - ((∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, (1:ℝ))) / (100 * Real.log L)
          - ((∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, Real.log (p:ℝ))) / (98 * L)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
      have a1 : (∑ U ∈ Q.powerset, (∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, (1:ℝ))) / (100 * Real.log L)
          ≤ (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) / 25 := by
        rw [div_le_iff₀ (by positivity)]
        have : (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) / 25 * (100 * Real.log L)
            = (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) * (4 * Real.log L) := by ring
        linarith
      have a2 : (∑ U ∈ Q.powerset, (∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, Real.log (p:ℝ))) / (98 * L)
          ≤ (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) * 4 / 98 := by
        rw [div_le_iff₀ (by positivity)]
        have : (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) * 4 / 98 * (98 * L)
            = (∑ U ∈ Q.powerset, ∏ p ∈ U, 4 / (p:ℝ)) * (4 * L) := by field_simp
        linarith
      linarith
    refine le_trans hlow (Finset.sum_le_sum ?_)
    intro U hU
    have hw : 0 ≤ ∏ p ∈ U, 4 / (p:ℝ) := Finset.prod_nonneg (fun p _ => by positivity)
    have hT : 0 ≤ ∑ p ∈ U, Real.log (p:ℝ) :=
      Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
    have hA' : 0 ≤ ((∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, (1:ℝ))) / (100 * Real.log L) := by
      positivity
    have hB' : 0 ≤ ((∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, Real.log (p:ℝ))) / (98 * L) := by
      positivity
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const (∏ p ∈ U, 4 / (p:ℝ)), nsmul_eq_mul]
    by_cases hg : ((U.card:ℝ) ≤ 100 * Real.log L ∧ ∑ p ∈ U, Real.log (p:ℝ) ≤ 98 * L)
    · refine le_trans ?_ (le_mul_of_one_le_left hw ?_)
      · linarith
      rw [Nat.one_le_cast, Finset.one_le_card]
      have hy : 0 ≤ c + ∑ p ∈ U, Real.log (p:ℝ) := by linarith
      have hz : 0 ≤ (c + ∑ p ∈ U, Real.log (p:ℝ)) / η := div_nonneg hy hη.le
      refine ⟨⌊(c + ∑ p ∈ U, Real.log (p:ℝ)) / η⌋₊, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.zero_le _, ?_⟩, hg.1, ?_, ?_⟩
      · apply Nat.floor_le_floor
        rw [div_le_div_iff_of_pos_right hη]
        linarith
      · exact (le_div_iff₀ hη).mp (Nat.floor_le hz)
      · exact (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
    · refine le_trans ?_ (mul_nonneg (Nat.cast_nonneg _) hw)
      rcases not_and_or.mp hg with h | h
      · have : ∏ p ∈ U, 4 / (p:ℝ) ≤
            ((∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, (1:ℝ))) / (100 * Real.log L) := by
          rw [le_div_iff₀ (by positivity), ← Finset.cast_card]
          exact mul_le_mul_of_nonneg_left (by linarith) hw
        linarith
      · have : ∏ p ∈ U, 4 / (p:ℝ) ≤
            ((∏ p ∈ U, 4 / (p:ℝ)) * (∑ p ∈ U, Real.log (p:ℝ))) / (98 * L) := by
          rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (by linarith) hw
        linarith
  · refine Finset.sum_le_sum ?_
    intro U hU
    have hw : 0 ≤ ∏ p ∈ U, 4 / (p:ℝ) := Finset.prod_nonneg (fun p _ => by positivity)
    have hT : 0 ≤ ∑ p ∈ U, Real.log (p:ℝ) :=
      Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
    have hy : 0 ≤ c + ∑ p ∈ U, Real.log (p:ℝ) := by linarith
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const (∏ p ∈ U, 4 / (p:ℝ)), nsmul_eq_mul]
    refine mul_le_of_le_one_left hw ?_
    rw [Nat.cast_le_one]
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    rw [uniq _ hy a ha.2.2.1 ha.2.2.2, uniq _ hy b hb.2.2.1 hb.2.2.2]

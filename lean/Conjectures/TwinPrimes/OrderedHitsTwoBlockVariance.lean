import Mathlib

theorem Conjectures.TwinPrimes.OrderedHitsTwoBlockVariance : (by
  classical
  exact
    ∀ (n : Fin 2 → ℕ) (m : Fin 2 → ℕ → ℕ) (a : Fin 2 → ℕ → ℕ → ℝ),
    (∀ i, 0 < n i) → (∀ i, ∀ q < n i, 0 < m i q ∧ ∀ h < m i q, 0 ≤ a i q h) →
    let R := fun i => Finset.range (n i)
    let H := fun i q => Finset.range (m i q)
    let W := fun i => ∑ q ∈ R i, (m i q:ℝ)
    let T := fun i => ∑ q ∈ R i, ∑ h ∈ H i q, a i q h
    let P := fun i => ∑ q ∈ R i, (∑ h ∈ H i q, ∑ k ∈ (H i q).erase h, a i q h * a i q k) / m i q
    let D := fun i => ∑ q ∈ R i, (∑ h ∈ H i q, a i q h ^ 2) / m i q
    let U := fun i => P i + D i
    let b := ∑ i, Real.sqrt (W i * U i)
    (∑ i, T i) ≤ b ∧
    ((∑ i, T i) = b ↔ ∀ i, ∃ c : ℝ, ∀ q ∈ R i, (∑ h ∈ H i q, a i q h) / m i q = c) ∧
    (b < Real.sqrt ((∑ i, W i)*(∑ i, U i)) ↔ U 0/W 0 ≠ U 1/W 1) ∧
    ∀ c : Fin 2 → ℝ, (∑ i, (U i-2*c i*T i+c i^2*W i)) =
     ∑ i, ∑ q ∈ R i, (m i q:ℝ)*((∑ h ∈ H i q, a i q h)/m i q-c i)^2) := by
  classical
  intro n m a hn ha R H W T P D U b
  let S := fun i q => ∑ h ∈ H i q, a i q h
  have hm (i : Fin 2) (q : ℕ) (hq : q ∈ R i) : 0 < (m i q : ℝ) := by
    exact_mod_cast (ha i q (Finset.mem_range.mp hq)).1
  have hw (i : Fin 2) : 0 < W i := by
    exact Finset.sum_pos (hm i) ⟨0, Finset.mem_range.mpr (hn i)⟩
  have ht (i : Fin 2) : 0 ≤ T i := by
    apply Finset.sum_nonneg
    intro q hq
    exact Finset.sum_nonneg fun h hh =>
      (ha i q (Finset.mem_range.mp hq)).2 h (Finset.mem_range.mp hh)
  have hu (i : Fin 2) : U i = ∑ q ∈ R i, (S i q)^2 / (m i q : ℝ) := by
    unfold U P D
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    unfold S
    rw [sq (∑ h ∈ H i q, a i q h), Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [sq, Finset.mul_sum]
    exact Finset.sum_erase_add _ (fun k => a i q h * a i q k) hh
  have hvar (i : Fin 2) (c : ℝ) :
      U i - 2*c*T i + c^2*W i =
        ∑ q ∈ R i, (m i q : ℝ) * (S i q / (m i q : ℝ) - c)^2 := by
    rw [hu]
    change (∑ q ∈ R i, (S i q)^2 / (m i q : ℝ)) -
      2*c*(∑ q ∈ R i, S i q) + c^2*(∑ q ∈ R i, (m i q : ℝ)) = _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h := (hm i q hq).ne'
    field_simp
    ring
  have hv (i : Fin 2) (c : ℝ) : 0 ≤ U i - 2*c*T i + c^2*W i := by
    rw [hvar]
    exact Finset.sum_nonneg fun q hq => mul_nonneg (hm i q hq).le (sq_nonneg _)
  have hU (i : Fin 2) : 0 ≤ U i := by simpa using hv i 0
  have hmean (i : Fin 2) :
      W i * (U i - 2*(T i/W i)*T i + (T i/W i)^2*W i) = W i*U i - (T i)^2 := by
    have h := (hw i).ne'
    field_simp
    ring
  have hsq (i : Fin 2) : (T i)^2 ≤ W i * U i := by
    apply sub_nonneg.mp
    rw [← hmean]
    exact mul_nonneg (hw i).le (hv i _)
  have hs (i j : Fin 2) : Real.sqrt (W i * U j)^2 = W i * U j :=
    Real.sq_sqrt (mul_nonneg (hw i).le (hU j))
  have hle (i : Fin 2) : T i ≤ Real.sqrt (W i * U i) := by
    by_contra! h
    have hh := mul_self_lt_mul_self (Real.sqrt_nonneg (W i * U i)) h
    nlinarith only [hh, hs i i, hsq i]
  have heq (i : Fin 2) : T i = Real.sqrt (W i * U i) ↔
      ∃ c : ℝ, ∀ q ∈ R i, S i q / (m i q : ℝ) = c := by
    constructor
    · intro e
      let c := T i / W i
      refine ⟨c, ?_⟩
      have hz : U i - 2*c*T i + c^2*W i = 0 := by
        have hmz : W i * (U i - 2*c*T i + c^2*W i) = 0 :=
          (hmean i).trans (by rw [e, hs, sub_self])
        exact (mul_eq_zero.mp hmz).resolve_left (hw i).ne'
      rw [hvar] at hz
      intro q hq
      have hzq := (Finset.sum_eq_zero_iff_of_nonneg
        (fun q hq => mul_nonneg (hm i q hq).le
          (sq_nonneg (S i q / (m i q : ℝ) - c)))).mp hz q hq
      have hzero := (mul_eq_zero.mp hzq).resolve_left (hm i q hq).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    · rintro ⟨c, hc⟩
      have hz : U i - 2*c*T i + c^2*W i = 0 := by
        rw [hvar]
        exact Finset.sum_eq_zero fun q hq => by rw [hc q hq, sub_self]; ring
      have he : W i * U i = (T i)^2 := by
        have hmul : W i * (U i - 2*c*T i + c^2*W i) = 0 := by rw [hz, mul_zero]
        nlinarith only [hmul, sq_nonneg (T i - c*W i), hsq i]
      rw [he, Real.sqrt_sq (ht i)]
  refine ⟨Finset.sum_le_sum (fun i _ => hle i), ?_, ?_, ?_⟩
  · constructor
    · intro e i
      apply (heq i).mp
      have hz : (∑ j, (Real.sqrt (W j * U j) - T j)) = 0 := by
        rw [Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr e.symm
      exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (hle j))).mp hz i (Finset.mem_univ i))).symm
    · intro h
      exact Finset.sum_congr rfl fun i _ => (heq i).mpr (h i)
  · unfold b
    simp only [Fin.sum_univ_two]
    have hcross : Real.sqrt (W 0 * U 0) * Real.sqrt (W 1 * U 1) =
        Real.sqrt (W 1 * U 0) * Real.sqrt (W 0 * U 1) := by
      rw [← Real.sqrt_mul (mul_nonneg (hw 0).le (hU 0)),
        ← Real.sqrt_mul (mul_nonneg (hw 1).le (hU 0))]
      congr 1
      ring
    have hd : (W 0 + W 1)*(U 0 + U 1) -
        (Real.sqrt (W 0 * U 0) + Real.sqrt (W 1 * U 1))^2 =
        (Real.sqrt (W 1 * U 0) - Real.sqrt (W 0 * U 1))^2 := by
      nlinarith only [hs 0 0, hs 1 1, hs 1 0, hs 0 1, hcross]
    have hr : U 0 / W 0 = U 1 / W 1 ↔
        Real.sqrt (W 1 * U 0) = Real.sqrt (W 0 * U 1) := by
      rw [div_eq_div_iff (hw 0).ne' (hw 1).ne']
      constructor
      · intro h
        exact congrArg Real.sqrt (by linarith)
      · intro h
        have e : Real.sqrt (W 1 * U 0)^2 = Real.sqrt (W 0 * U 1)^2 := by rw [h]
        rw [hs, hs] at e
        linarith
    have hp := Real.sq_sqrt (mul_nonneg (add_pos (hw 0) (hw 1)).le
      (add_nonneg (hU 0) (hU 1)))
    have hb := add_nonneg (Real.sqrt_nonneg (W 0 * U 0)) (Real.sqrt_nonneg (W 1 * U 1))
    constructor
    · intro h e
      rw [hr.mp e, sub_self] at hd
      nlinarith only [hd, hp, mul_self_lt_mul_self hb h]
    · intro h
      have hnz := sub_ne_zero.mpr (mt hr.mpr h)
      by_contra! hbad
      have hh := mul_self_le_mul_self (Real.sqrt_nonneg _) hbad
      nlinarith only [hd, hp, hh, sq_pos_of_ne_zero hnz]
  · intro c
    exact Finset.sum_congr rfl fun i _ => hvar i (c i)

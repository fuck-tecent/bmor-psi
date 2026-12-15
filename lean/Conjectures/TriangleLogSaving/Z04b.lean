import Mathlib

theorem Conjectures.TriangleLogSaving.Z04b : (∀ (a b x : ℝ) (k : ℕ), 0 < a → a ≤ b → b ≤ 16384*a → 0 < x →
 let u := fun i : ℕ => x / 2^i
 let lo := ∑ i ∈ (Finset.range k).filter (fun i => u i < a), Real.sqrt (u i / a)
 let hi := ∑ i ∈ (Finset.range k).filter (fun i => b < u i), b / u i
 lo < 342/100 ∧ hi < 2 ∧ ((∃ i < k, u i = a) → lo < 242/100)) := by
  intro a b x k ha hab _ hx
  let u := fun i : ℕ => x / 2^i
  let t := fun i : ℕ => Real.sqrt (u i / a)
  let v := fun i : ℕ => b / u i
  let L := (Finset.range k).filter fun i => u i < a
  let H := (Finset.range k).filter fun i => b < u i
  have hb := ha.trans_le hab
  have hu (i : ℕ) : 0 < u i := by unfold u; positivity
  have half (i : ℕ) : u (i+1) = u i / 2 := by unfold u; rw [pow_succ]; ring
  have sq (i : ℕ) : t i ^ 2 = u i / a := Real.sq_sqrt (div_pos (hu _) ha).le
  have ht (i : ℕ) : 0 ≤ t i := Real.sqrt_nonneg _
  have hv (i : ℕ) : 0 ≤ v i := (div_pos hb (hu _)).le
  have vt (i : ℕ) : v (i+1) = 2*v i := by unfold v; rw [half]; ring
  have hhigh : (∑ i ∈ H, v i) < 2 := by
    by_cases e : H.Nonempty
    · let m := H.max' e
      have hm := (Finset.mem_filter.mp (H.max'_mem e)).2
      have hm' : v m < 1 := (div_lt_one (hu m)).mpr hm
      calc
        _ ≤ ∑ i ∈ Finset.Ico 0 (m+1), v i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact fun i hi => Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le (H.le_max' i hi)⟩
          · exact fun i _ _ => hv i
        _ = ∑ i ∈ Finset.Ico 0 (m+1), (v (i+1) - v i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [vt]
          ring
        _ = v (m+1) - v 0 := Finset.sum_Ico_sub v (by omega)
        _ < 2 := by rw [vt]; linarith [hv 0]
    · rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.sum_empty]
      norm_num
  have htwo : Real.sqrt 2 < 142/100 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  let W := fun i => (2 + Real.sqrt 2) * t i
  have hw (i : ℕ) : 0 ≤ W i := mul_nonneg (by positivity) (ht i)
  have recT (i : ℕ) : t i = Real.sqrt 2 * t (i+1) := by
    have eq : t i ^ 2 = (Real.sqrt 2 * t (i+1))^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq, sq, half]
      ring
    exact (sq_eq_sq₀ (ht i) (mul_nonneg (by positivity) (ht _))).mp eq
  have telesc (i : ℕ) : t i = W i - W (i+1) := by
    unfold W
    rw [recT i]
    nlinarith [congrArg (fun z => z * t (i+1)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  have tail : ∀ j : ℕ, (∀ i ∈ L, j ≤ i) → (∑ i ∈ L, t i) ≤ W j := by
    intro j hj
    calc
      _ ≤ ∑ i ∈ Finset.Ico j (max j k), t i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact Finset.mem_Ico.mpr ⟨hj i hi, lt_of_lt_of_le
            (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (le_max_right _ _)⟩
        · exact fun i _ _ => ht i
      _ = ∑ i ∈ Finset.Ico j (max j k), (W i - W (i+1)) :=
        Finset.sum_congr rfl fun i _ => telesc i
      _ = W j - W (max j k) := by
        simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun i => -W i) (le_max_left j k)
      _ ≤ _ := sub_le_self _ (hw _)
  refine ⟨?_, hhigh, ?_⟩
  · by_cases e : L.Nonempty
    · let m := L.min' e
      have hm : u m < a := (Finset.mem_filter.mp (L.min'_mem e)).2
      have ht1 : t m ≤ 1 := by
        nlinarith [sq m, (div_lt_one ha).mpr hm]
      apply lt_of_le_of_lt (tail m fun i hi => L.min'_le i hi)
      exact (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2+Real.sqrt 2) ht1).trans_lt
        (by linarith)
    · change (∑ i ∈ L, t i) < _
      rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.sum_empty]
      norm_num
  · rintro ⟨j, _, hj⟩
    change u j = a at hj
    have hl : ∀ i ∈ L, j+1 ≤ i := by
      intro i hi
      by_contra! h
      have hle : u j ≤ u i := div_le_div_of_nonneg_left hx.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (not_lt_of_ge (hj ▸ hle : a ≤ u i)) (Finset.mem_filter.mp hi).2
    have eq : t j = 1 := by unfold t; rw [hj, div_self ha.ne', Real.sqrt_one]
    have ht2 : W j = 2 + Real.sqrt 2 := by unfold W; rw [eq, mul_one]
    apply lt_of_le_of_lt (tail (j+1) hl)
    linarith [telesc j]

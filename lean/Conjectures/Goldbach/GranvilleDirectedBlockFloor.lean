import Mathlib

open scoped BigOperators
open Finset

/-- Granville directed block floor: one-sided two-copy block counting with exact
floor loss. -/
theorem Conjectures.Goldbach.GranvilleDirectedBlockFloor : (by
  classical
  exact ∀ (j M R : ℕ) (T D : ℝ) (r : Fin j → ℕ) (a : Fin j → ℕ → ℂ),
    0 < M → 1 ≤ T → 0 ≤ D → (∀ e, r e ≤ R) →
    (∀ n : ℕ, 0 < n → ∑ e, ‖a e n‖ ≤ D) →
    let N := ⌊T⌋₊
    let A := ∑ t ∈ Finset.range N, ∑ i ∈ Finset.range M,
      ∑ e, if i + r e < M then a e (t + i + 1) else 0
    let C := ∑ n ∈ Finset.Icc 1 N, ∑ e, a e n
    ‖A / ((M : ℂ) * (N : ℂ)) - C / (T : ℂ)‖ ≤
      D * ((R : ℝ) / M + ((M : ℝ) - 1) / N + (T - N) / T)) := by
  classical
  intro j M R T D r a hM hT hD hRr hrow
  dsimp only
  set N : ℕ := ⌊T⌋₊ with hN
  set A : ℂ := ∑ t ∈ Finset.range N, ∑ i ∈ Finset.range M,
    ∑ e, if i + r e < M then a e (t + i + 1) else 0 with hA
  set C : ℂ := ∑ n ∈ Finset.Icc 1 N, ∑ e, a e n with hC
  let b : ℕ → ℂ := fun n => ∑ e, a e n
  let Ai : ℕ → ℂ := fun i =>
    ∑ n ∈ Finset.Ico (i + 1) (i + 1 + N), ∑ e, if i + r e < M then a e n else 0
  let Yi : ℕ → ℂ := fun i => ∑ n ∈ Finset.Ico (i + 1) (i + 1 + N), b n
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact Nat.le_floor (by exact_mod_cast hT)
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN1
  have hNleT : (N : ℝ) ≤ T := by
    rw [hN]
    exact Nat.floor_le (by linarith)
  have hb : ∀ n : ℕ, b n = ∑ e, a e n := fun n => rfl
  have hbD : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ D := by
    intro n hn
    calc ‖b n‖ = ‖∑ e, a e n‖ := by rw [hb]
      _ ≤ ∑ e, ‖a e n‖ := norm_sum_le _ _
      _ ≤ D := hrow n hn
  -- range forms of the two cell sums
  have hYi_range (i : ℕ) : Yi i = ∑ t ∈ Finset.range N, b (t + i + 1) := by
    dsimp only [Yi]
    rw [Finset.sum_Ico_eq_sum_range b (i + 1) (i + 1 + N)]
    have hidx : i + 1 + N - (i + 1) = N := by omega
    rw [hidx]
    apply Finset.sum_congr rfl
    intro t _
    rw [show i + 1 + t = t + i + 1 by omega]
  have hAi_range (i : ℕ) :
      Ai i = ∑ t ∈ Finset.range N, ∑ e, if i + r e < M then a e (t + i + 1) else 0 := by
    dsimp only [Ai]
    rw [Finset.sum_Ico_eq_sum_range
      (fun n => ∑ e, if i + r e < M then a e n else 0) (i + 1) (i + 1 + N)]
    have hidx : i + 1 + N - (i + 1) = N := by omega
    rw [hidx]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro e _
    rw [show i + 1 + t = t + i + 1 by omega]
  -- A as a sum over i of Ai
  have hAeq : A = ∑ i ∈ Finset.range M, Ai i := by
    rw [hA, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hAi_range]
  -- C in Ico form
  have hCeq : C = ∑ n ∈ Finset.Ico 1 (N + 1), b n := by
    rw [hC]
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega]
  -- pointwise difference bound
  have hpt (i t : ℕ) :
      ‖(∑ e, if i + r e < M then a e (t + i + 1) else 0) - b (t + i + 1)‖ ≤ D := by
    have hid : (∑ e, if i + r e < M then a e (t + i + 1) else 0) - b (t + i + 1)
        = ∑ e, ((if i + r e < M then a e (t + i + 1) else 0) - a e (t + i + 1)) := by
      rw [hb, Finset.sum_sub_distrib]
    rw [hid]
    calc ‖∑ e, ((if i + r e < M then a e (t + i + 1) else 0) - a e (t + i + 1))‖
        ≤ ∑ e, ‖(if i + r e < M then a e (t + i + 1) else 0) - a e (t + i + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ e, ‖a e (t + i + 1)‖ := by
          apply Finset.sum_le_sum
          intro e _
          split_ifs with hc <;> simp
      _ ≤ D := hrow (t + i + 1) (by omega)
  have hAiYi (i : ℕ) : ‖Ai i - Yi i‖ ≤ (N : ℝ) * D := by
    rw [hAi_range i, hYi_range i, ← Finset.sum_sub_distrib]
    calc ‖∑ t ∈ Finset.range N,
          ((∑ e, if i + r e < M then a e (t + i + 1) else 0) - b (t + i + 1))‖
        ≤ ∑ t ∈ Finset.range N,
          ‖(∑ e, if i + r e < M then a e (t + i + 1) else 0) - b (t + i + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.range N, D := Finset.sum_le_sum (fun t _ => hpt i t)
      _ = (N : ℝ) * D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hAiYi_zero (i : ℕ) (hi : i + R < M) : ‖Ai i - Yi i‖ = 0 := by
    have hEq : Ai i = Yi i := by
      rw [hAi_range i, hYi_range i]
      apply Finset.sum_congr rfl
      intro t _
      have hall : (∑ e, if i + r e < M then a e (t + i + 1) else 0) = b (t + i + 1) := by
        rw [hb]
        apply Finset.sum_congr rfl
        intro e _
        have hlt : i + r e < M := lt_of_le_of_lt (Nat.add_le_add_left (hRr e) i) hi
        simp [hlt]
      rw [hall]
    rw [hEq, sub_self, norm_zero]
  -- cardinality of the bad offset set
  have hcard : ((Finset.range M).filter (fun i => ¬ i + R < M)).card ≤ R := by
    by_cases hRM : R ≤ M
    · have hsub : (Finset.range M).filter (fun i => ¬ i + R < M) ⊆ Finset.Ico (M - R) M := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
        omega
      calc ((Finset.range M).filter (fun i => ¬ i + R < M)).card
          ≤ (Finset.Ico (M - R) M).card := Finset.card_le_card hsub
        _ = M - (M - R) := Nat.card_Ico _ _
        _ = R := by omega
    · push_neg at hRM
      calc ((Finset.range M).filter (fun i => ¬ i + R < M)).card
          ≤ (Finset.range M).card := Finset.card_filter_le _ _
        _ = M := Finset.card_range M
        _ ≤ R := Nat.le_of_lt hRM
  -- sum of the Ai - Yi differences
  have hsumAiYi : ∑ i ∈ Finset.range M, ‖Ai i - Yi i‖ ≤ (R : ℝ) * (N : ℝ) * D := by
    have heq : ∑ i ∈ Finset.range M, ‖Ai i - Yi i‖
        = ∑ i ∈ (Finset.range M).filter (fun i => ¬ i + R < M), ‖Ai i - Yi i‖ := by
      refine (Finset.sum_subset (Finset.filter_subset (fun i => ¬ i + R < M) (Finset.range M)) ?_).symm
      intro i hiM hiNot
      have hlt : i + R < M := by
        by_contra hcon
        exact hiNot (Finset.mem_filter.mpr ⟨hiM, hcon⟩)
      exact hAiYi_zero i hlt
    rw [heq]
    calc ∑ i ∈ (Finset.range M).filter (fun i => ¬ i + R < M), ‖Ai i - Yi i‖
        ≤ ∑ _i ∈ (Finset.range M).filter (fun i => ¬ i + R < M), (N : ℝ) * D :=
          Finset.sum_le_sum (fun i _ => hAiYi i)
      _ = (((Finset.range M).filter (fun i => ¬ i + R < M)).card : ℝ) * ((N : ℝ) * D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * ((N : ℝ) * D) := by
          have hc : (((Finset.range M).filter (fun i => ¬ i + R < M)).card : ℝ) ≤ (R : ℝ) := by
            exact_mod_cast hcard
          have hND : 0 ≤ (N : ℝ) * D := by positivity
          nlinarith
      _ = (R : ℝ) * (N : ℝ) * D := by ring
  -- short interval bound
  have hshort (i : ℕ) (a1 c1 : ℕ) (hc : c1 = a1 + i) (ha1 : 1 ≤ a1) :
      ‖∑ n ∈ Finset.Ico a1 c1, b n‖ ≤ (i : ℝ) * D := by
    calc ‖∑ n ∈ Finset.Ico a1 c1, b n‖ ≤ ∑ n ∈ Finset.Ico a1 c1, ‖b n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico a1 c1, D := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 : 0 < n := lt_of_lt_of_le (Nat.zero_lt_of_lt ha1) (Finset.mem_Ico.mp hn).1
          exact hbD n hn1
      _ = ((Finset.Ico a1 c1).card : ℝ) * D := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (i : ℝ) * D := by
          rw [Nat.card_Ico]
          have hsub : c1 - a1 = i := by omega
          rw [hsub]
  -- the Yi - C difference
  have hYiC (i : ℕ) : ‖Yi i - C‖ ≤ 2 * (i : ℝ) * D := by
    have hYi : Yi i = ∑ n ∈ Finset.Ico (i + 1) (i + 1 + N), b n := rfl
    have hCi : C = ∑ n ∈ Finset.Ico 1 (N + 1), b n := hCeq
    have hT1 : (∑ n ∈ Finset.Ico 1 (i + 1), b n)
          + (∑ n ∈ Finset.Ico (i + 1) (i + 1 + N), b n)
        = (∑ n ∈ Finset.Ico 1 (i + 1 + N), b n) :=
      Finset.sum_Ico_consecutive (f := b) (m := 1) (n := i + 1) (k := i + 1 + N) (by omega) (by omega)
    have hT2 : (∑ n ∈ Finset.Ico 1 (N + 1), b n)
          + (∑ n ∈ Finset.Ico (N + 1) (i + 1 + N), b n)
        = (∑ n ∈ Finset.Ico 1 (i + 1 + N), b n) :=
      Finset.sum_Ico_consecutive (f := b) (m := 1) (n := N + 1) (k := i + 1 + N) (by omega) (by omega)
    have h1 := hshort i (N + 1) (i + 1 + N) (by omega) (by omega)
    have h2 := hshort i 1 (i + 1) (by omega) (by omega)
    have hdiff : Yi i - C
        = (∑ n ∈ Finset.Ico (N + 1) (i + 1 + N), b n)
          - (∑ n ∈ Finset.Ico 1 (i + 1), b n) := by
      rw [hYi, hCi]
      linear_combination hT1 - hT2
    rw [hdiff]
    calc ‖(∑ n ∈ Finset.Ico (N + 1) (i + 1 + N), b n)
          - (∑ n ∈ Finset.Ico 1 (i + 1), b n)‖
        ≤ ‖∑ n ∈ Finset.Ico (N + 1) (i + 1 + N), b n‖
          + ‖∑ n ∈ Finset.Ico 1 (i + 1), b n‖ := norm_sub_le _ _
      _ ≤ (i : ℝ) * D + (i : ℝ) * D := add_le_add h1 h2
      _ = 2 * (i : ℝ) * D := by ring
  -- sum of the Yi - C bounds
  have hsumYiC : ∑ i ∈ Finset.range M, ‖Yi i - C‖ ≤ (M : ℝ) * ((M : ℝ) - 1) * D := by
    calc ∑ i ∈ Finset.range M, ‖Yi i - C‖
        ≤ ∑ i ∈ Finset.range M, 2 * (i : ℝ) * D :=
          Finset.sum_le_sum (fun i _ => hYiC i)
      _ = 2 * D * (∑ i ∈ Finset.range M, (i : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (M : ℝ) * ((M : ℝ) - 1) * D := by
          have hsum : (∑ i ∈ Finset.range M, (i : ℝ)) * 2 = (M : ℝ) * ((M : ℝ) - 1) := by
            rcases Nat.eq_zero_or_pos M with h0 | hpos
            · subst h0
              simp
            · have hM1 : 1 ≤ M := hpos
              have h := Finset.sum_range_id_mul_two M
              have h' : (((∑ i ∈ Finset.range M, i : ℕ) * 2 : ℕ) : ℝ)
                  = (M : ℝ) * ((M : ℝ) - 1) := by
                rw [h, Nat.cast_mul, Nat.cast_sub hM1]
                push_cast
                ring
              push_cast at h'
              linarith [h']
          have h2 : (M : ℝ) * ((M : ℝ) - 1) = (∑ i ∈ Finset.range M, (i : ℝ)) * 2 :=
            hsum.symm
          rw [h2]
          ring
  -- bound C
  have hCn : ‖C‖ ≤ (N : ℝ) * D := by
    rw [hCeq]
    calc ‖∑ n ∈ Finset.Ico 1 (N + 1), b n‖
        ≤ ∑ n ∈ Finset.Ico 1 (N + 1), ‖b n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico 1 (N + 1), D := by
          apply Finset.sum_le_sum
          intro n hn
          exact hbD n (by have := (Finset.mem_Ico.mp hn).1; omega)
      _ = ((Finset.Ico 1 (N + 1)).card : ℝ) * D := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * D := by
          rw [Nat.card_Ico]
          norm_num
  -- combine
  have hAMC : ‖A - (M : ℂ) * C‖
      ≤ (R : ℝ) * (N : ℝ) * D + (M : ℝ) * ((M : ℝ) - 1) * D := by
    rw [hAeq]
    have hMC : (M : ℂ) * C = ∑ _i ∈ Finset.range M, C := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hMC, ← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ Finset.range M, (Ai i - C)‖
        ≤ ∑ i ∈ Finset.range M, ‖Ai i - C‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range M, (‖Ai i - Yi i‖ + ‖Yi i - C‖) := by
          apply Finset.sum_le_sum
          intro i _
          have hsplit : Ai i - C = (Ai i - Yi i) + (Yi i - C) := by ring
          rw [hsplit]
          exact norm_add_le _ _
      _ = (∑ i ∈ Finset.range M, ‖Ai i - Yi i‖)
            + ∑ i ∈ Finset.range M, ‖Yi i - C‖ := Finset.sum_add_distrib
      _ ≤ (R : ℝ) * (N : ℝ) * D + (M : ℝ) * ((M : ℝ) - 1) * D := by
          linarith [hsumAiYi, hsumYiC]
  -- final arithmetic
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hTpos : (0 : ℝ) < T := by linarith
  have hMne : ((M : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
  have hNne : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNpos)
  have hTne : ((T : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hTpos)
  have hkey : A / ((M : ℂ) * (N : ℂ)) - C / (T : ℂ)
      = ((T : ℂ) * (A - (M : ℂ) * C) + (M : ℂ) * C * ((T : ℂ) - (N : ℂ)))
          / ((M : ℂ) * (N : ℂ) * (T : ℂ)) := by
    field_simp
    ring
  have hTnorm : ‖(T : ℂ)‖ = T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hTpos)]
  have hMnorm : ‖(M : ℂ)‖ = (M : ℝ) := Complex.norm_natCast M
  have hNnorm : ‖(N : ℂ)‖ = (N : ℝ) := Complex.norm_natCast N
  have hTNnorm : ‖(T : ℂ) - (N : ℂ)‖ = T - (N : ℝ) := by
    have heq : (T : ℂ) - (N : ℂ) = ((T - (N : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hden : ‖((M : ℂ) * (N : ℂ) * (T : ℂ))‖ = (M : ℝ) * (N : ℝ) * T := by
    rw [norm_mul, norm_mul, hMnorm, hNnorm, hTnorm]
  have hnum : ‖(T : ℂ) * (A - (M : ℂ) * C) + (M : ℂ) * C * ((T : ℂ) - (N : ℂ))‖
      ≤ T * ((R : ℝ) * (N : ℝ) * D + (M : ℝ) * ((M : ℝ) - 1) * D)
        + (M : ℝ) * ((N : ℝ) * D) * (T - (N : ℝ)) := by
    calc ‖(T : ℂ) * (A - (M : ℂ) * C) + (M : ℂ) * C * ((T : ℂ) - (N : ℂ))‖
        ≤ ‖(T : ℂ) * (A - (M : ℂ) * C)‖ + ‖(M : ℂ) * C * ((T : ℂ) - (N : ℂ))‖ :=
          norm_add_le _ _
      _ = T * ‖A - (M : ℂ) * C‖ + (M : ℝ) * ‖C‖ * (T - (N : ℝ)) := by
          have h1 : ‖(T : ℂ) * (A - (M : ℂ) * C)‖ = T * ‖A - (M : ℂ) * C‖ := by
            rw [norm_mul, hTnorm]
          have h2 : ‖(M : ℂ) * C * ((T : ℂ) - (N : ℂ))‖
              = (M : ℝ) * ‖C‖ * (T - (N : ℝ)) := by
            rw [norm_mul, norm_mul, hMnorm, hTNnorm]
          rw [h1, h2]
      _ ≤ T * ((R : ℝ) * (N : ℝ) * D + (M : ℝ) * ((M : ℝ) - 1) * D)
            + (M : ℝ) * ((N : ℝ) * D) * (T - (N : ℝ)) := by
          have h1 : T * ‖A - (M : ℂ) * C‖
              ≤ T * ((R : ℝ) * (N : ℝ) * D + (M : ℝ) * ((M : ℝ) - 1) * D) :=
            mul_le_mul_of_nonneg_left hAMC (le_of_lt hTpos)
          have h2 : (M : ℝ) * ‖C‖ * (T - (N : ℝ))
              ≤ (M : ℝ) * ((N : ℝ) * D) * (T - (N : ℝ)) := by
            have hTN0 : 0 ≤ T - (N : ℝ) := by linarith
            have hc2 : (M : ℝ) * ‖C‖ ≤ (M : ℝ) * ((N : ℝ) * D) :=
              mul_le_mul_of_nonneg_left hCn (le_of_lt hMpos)
            exact mul_le_mul_of_nonneg_right hc2 hTN0
          linarith
  have hfinal : T * ((R : ℝ) * (N : ℝ) * D + (M : ℝ) * ((M : ℝ) - 1) * D)
        + (M : ℝ) * ((N : ℝ) * D) * (T - (N : ℝ))
      = D * ((R : ℝ) * (N : ℝ) * T + (M : ℝ) * ((M : ℝ) - 1) * T
          + (M : ℝ) * (N : ℝ) * (T - (N : ℝ))) := by
    ring
  have hfinal2 : D * ((R : ℝ) * (N : ℝ) * T + (M : ℝ) * ((M : ℝ) - 1) * T
        + (M : ℝ) * (N : ℝ) * (T - (N : ℝ))) / ((M : ℝ) * (N : ℝ) * T)
      = D * ((R : ℝ) / (M : ℝ) + ((M : ℝ) - 1) / (N : ℝ) + (T - (N : ℝ)) / T) := by
    field_simp
  rw [hkey, norm_div, hden]
  calc ‖(T : ℂ) * (A - (M : ℂ) * C) + (M : ℂ) * C * ((T : ℂ) - (N : ℂ))‖
        / ((M : ℝ) * (N : ℝ) * T)
      = (‖(T : ℂ) * (A - (M : ℂ) * C) + (M : ℂ) * C * ((T : ℂ) - (N : ℂ))‖)
        / ((M : ℝ) * (N : ℝ) * T) := rfl
    _ ≤ (T * ((R : ℝ) * (N : ℝ) * D + (M : ℝ) * ((M : ℝ) - 1) * D)
          + (M : ℝ) * ((N : ℝ) * D) * (T - (N : ℝ))) / ((M : ℝ) * (N : ℝ) * T) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = D * ((R : ℝ) * (N : ℝ) * T + (M : ℝ) * ((M : ℝ) - 1) * T
          + (M : ℝ) * (N : ℝ) * (T - (N : ℝ))) / ((M : ℝ) * (N : ℝ) * T) := by
        rw [hfinal]
    _ = D * ((R : ℝ) / (M : ℝ) + ((M : ℝ) - 1) / (N : ℝ) + (T - (N : ℝ)) / T) := hfinal2

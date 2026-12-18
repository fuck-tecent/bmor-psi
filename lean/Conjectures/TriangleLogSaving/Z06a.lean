import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity

open scoped BigOperators

theorem Conjectures.TriangleLogSaving.Z06a : ∀ (X H TmLo TmHi : ℝ) (K : ℕ),
  2 ≤ X → 1 ≤ H → H ≤ X → 0 < TmLo → TmLo ≤ TmHi →
  let T0 : ℝ := X / H
  let lowPart : ℝ :=
    H ^ 2 * (if TmLo ≤ T0 then min T0 TmHi else 0)
  let highPart : ℝ :=
    ∑ j ∈ (Finset.range K).filter
      (fun j : ℕ => 4 * TmLo ≤ 2 * ((2 : ℝ) ^ j * T0) ∧ (2 : ℝ) ^ j * T0 ≤ TmHi),
      (X ^ 2 / T0) * (1 / Real.sqrt 2) ^ j
  let beta : ℝ :=
    min (1 : ℝ) (min (Real.sqrt (T0 / TmLo)) (TmHi / T0))
  lowPart + highPart ≤ 5 * H * X * beta := by
  classical
  intro X H TmLo TmHi K hX hH hHX hTm hTmle
  dsimp only
  set T0 : ℝ := X / H with hT0def
  have hXpos : (0 : ℝ) < X := by linarith
  have hHpos : (0 : ℝ) < H := by linarith
  have hT0pos : (0 : ℝ) < T0 := by
    rw [hT0def]
    positivity
  have hT0ne : T0 ≠ 0 := hT0pos.ne'
  have hHT0 : H * T0 = X := by
    rw [hT0def]
    field_simp
  have hHXeq : H ^ 2 * T0 = H * X := by
    rw [sq]
    rw [mul_assoc, hHT0]
  have hX2eq : X ^ 2 / T0 = H * X := by
    rw [← hHT0]
    field_simp
  set beta : ℝ := min (1 : ℝ) (min (Real.sqrt (T0 / TmLo)) (TmHi / T0)) with hbetadef
  have hbetapos : (0 : ℝ) < beta := by
    rw [hbetadef]
    apply lt_min (by norm_num)
    apply lt_min
    · exact Real.sqrt_pos.mpr (div_pos hT0pos hTm)
    · exact div_pos (by linarith) hT0pos
  have hbeta_le1 : beta ≤ 1 := by
    rw [hbetadef]
    exact min_le_left _ _
  have hbeta_le_sqrt : beta ≤ Real.sqrt (T0 / TmLo) := by
    rw [hbetadef]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hbeta_le_T : beta ≤ TmHi / T0 := by
    rw [hbetadef]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- low part
  have hlow : H ^ 2 * (if TmLo ≤ T0 then min T0 TmHi else 0) ≤ H * X * beta := by
    by_cases hc : TmLo ≤ T0
    · rw [if_pos hc]
      have hs1 : (1 : ℝ) ≤ Real.sqrt (T0 / TmLo) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        rw [le_div_iff₀ hTm]
        linarith
      have hbeta_eq : beta = min 1 (TmHi / T0) := by
        rw [hbetadef]
        apply le_antisymm
        · apply le_min (min_le_left _ _)
          exact le_trans (min_le_right _ _) (min_le_right _ _)
        · apply le_min (min_le_left _ _)
          apply le_min
          · exact le_trans (min_le_left _ _) hs1
          · exact min_le_right _ _
      have hT0beta : T0 * beta = min T0 TmHi := by
        rw [hbeta_eq]
        by_cases hM : TmHi / T0 ≤ 1
        · have hTM : TmHi ≤ T0 := by
            have hEq : TmHi = (TmHi / T0) * T0 := by field_simp
            nlinarith [hM, hT0pos]
          rw [min_eq_right hM, min_eq_right hTM]
          field_simp
        · have hM1 : 1 ≤ TmHi / T0 := le_of_not_ge hM
          have hTM : T0 ≤ TmHi := by
            have hEq : TmHi = (TmHi / T0) * T0 := by field_simp
            nlinarith [hM1, hT0pos]
          rw [min_eq_left hM1, min_eq_left hTM, mul_one]
      rw [← hT0beta]
      exact le_of_eq (by calc H ^ 2 * (T0 * beta) = (H ^ 2 * T0) * beta := by ring
        _ = H * X * beta := by rw [hHXeq])
    · rw [if_neg hc]
      rw [mul_zero]
      exact mul_nonneg (mul_nonneg hHpos.le hXpos.le) hbetapos.le
  -- q facts
  set q : ℝ := 1 / Real.sqrt 2 with hqdef
  have hqpos : (0 : ℝ) < q := by
    rw [hqdef]
    positivity
  have hq_nonneg : (0 : ℝ) ≤ q := hqpos.le
  have hq_sq : q ^ 2 = 1 / 2 := by
    rw [hqdef]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, one_pow, hsq2]
  have hq_le34 : q ≤ 3 / 4 := by
    rw [hqdef]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsqrt : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith [hsqrt]
  have hq_le1 : q ≤ 1 := by linarith
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, q ^ j ≤ 4 := by
    intro m
    have hg := geom_sum_mul_neg q m
    have hq4 : (1 : ℝ) / 4 ≤ 1 - q := by linarith [hq_le34]
    have hsum_nonneg : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, q ^ j :=
      Finset.sum_nonneg (fun j _ => pow_nonneg hq_nonneg j)
    have hqm : (0 : ℝ) ≤ q ^ m := pow_nonneg hq_nonneg m
    have hle1 : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) ≤ 1 := by
      rw [hg]
      linarith [hqm]
    have hle2 : (∑ j ∈ Finset.range m, q ^ j) * (1 / 4) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hq4 hsum_nonneg) hle1
    linarith [hle2]
  -- define S
  set S : Finset ℕ := (Finset.range K).filter
      (fun j : ℕ => 4 * TmLo ≤ 2 * ((2 : ℝ) ^ j * T0) ∧ (2 : ℝ) ^ j * T0 ≤ TmHi) with hSdef
  -- high part bound
  have hhigh : ∑ j ∈ S, (X ^ 2 / T0) * q ^ j ≤ 4 * H * X * beta := by
    by_cases hSempty : S = ∅
    · rw [hSempty]
      simp only [Finset.sum_empty]
      have h0 : (0 : ℝ) ≤ H * X * beta := mul_nonneg (mul_nonneg hHpos.le hXpos.le) hbetapos.le
      linarith
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      set j0 := S.min' hne with hj0def
      have hj0mem : j0 ∈ S := Finset.min'_mem S hne
      have hj0le : ∀ j ∈ S, j0 ≤ j := fun j hj => Finset.min'_le S j hj
      have hj0prop : 4 * TmLo ≤ 2 * ((2 : ℝ) ^ j0 * T0) ∧ (2 : ℝ) ^ j0 * T0 ≤ TmHi :=
        (Finset.mem_filter.mp hj0mem).2
      have hj0lo : 4 * TmLo ≤ 2 * ((2 : ℝ) ^ j0 * T0) := hj0prop.1
      have hj0hi : (2 : ℝ) ^ j0 * T0 ≤ TmHi := hj0prop.2
      have hTmle2 : TmLo ≤ (2 : ℝ) ^ j0 * T0 := by linarith [hj0lo]
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j0 := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le j0)
        simpa using h
      have hqj0_le : q ^ j0 ≤ beta := by
        apply le_min
        · exact pow_le_one₀ hq_nonneg hq_le1
        · apply le_min
          · rw [Real.le_sqrt (pow_nonneg hq_nonneg j0) (div_pos hT0pos hTm).le]
            have hsq : (q ^ j0) ^ 2 = (1 / 2 : ℝ) ^ j0 := by
              calc (q ^ j0) ^ 2 = (q ^ 2) ^ j0 := by rw [← pow_mul]; ring_nf
                _ = (1 / 2 : ℝ) ^ j0 := by rw [hq_sq]
            rw [hsq]
            have hhalf : (1 / 2 : ℝ) ^ j0 = 1 / (2 : ℝ) ^ j0 := by
              rw [div_pow, one_pow]
            rw [hhalf, div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j0) hTm]
            linarith [hTmle2]
          · have hqle1 : q ^ j0 ≤ 1 := pow_le_one₀ hq_nonneg hq_le1
            have hdiv : (2 : ℝ) ^ j0 ≤ TmHi / T0 := by
              rw [le_div_iff₀ hT0pos]
              linarith [hj0hi]
            exact le_trans (le_trans hqle1 hpow_ge1) hdiv
      have hsub : S ⊆ Finset.Ico j0 K := by
        intro j hj
        have hjK : j < K := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        exact Finset.mem_Ico.mpr ⟨hj0le j hj, hjK⟩
      have hsum_le : ∑ j ∈ S, q ^ j ≤ ∑ j ∈ Finset.Ico j0 K, q ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro x hx hxn
        exact pow_nonneg hq_nonneg x
      have hIco : ∑ j ∈ Finset.Ico j0 K, q ^ j
          = q ^ j0 * ∑ t ∈ Finset.range (K - j0), q ^ t := by
        rw [Finset.sum_Ico_eq_sum_range]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [pow_add]
      have hsum_bound : ∑ j ∈ S, q ^ j ≤ 4 * beta := by
        rw [hIco] at hsum_le
        have h1 : q ^ j0 * ∑ t ∈ Finset.range (K - j0), q ^ t ≤ q ^ j0 * 4 :=
          mul_le_mul_of_nonneg_left (hgeom (K - j0)) (pow_nonneg hq_nonneg j0)
        have h2 : q ^ j0 * 4 ≤ beta * 4 :=
          mul_le_mul_of_nonneg_right hqj0_le (by norm_num)
        linarith [hsum_le, h1, h2]
      have hfactor : ∑ j ∈ S, (X ^ 2 / T0) * q ^ j = (X ^ 2 / T0) * ∑ j ∈ S, q ^ j := by
        rw [Finset.mul_sum]
      rw [hfactor, hX2eq]
      have hnonneg : (0 : ℝ) ≤ H * X := by positivity
      calc (H * X) * ∑ j ∈ S, q ^ j ≤ (H * X) * (4 * beta) :=
            mul_le_mul_of_nonneg_left hsum_bound hnonneg
        _ = 4 * H * X * beta := by ring
  have hbeta_nonneg : (0 : ℝ) ≤ beta := hbetapos.le
  have h1 : H * X * beta ≤ 5 * H * X * beta := by
    have hnonneg : (0 : ℝ) ≤ H * X * beta :=
      mul_nonneg (mul_nonneg hHpos.le hXpos.le) hbeta_nonneg
    linarith
  linarith [hlow, hhigh, h1]

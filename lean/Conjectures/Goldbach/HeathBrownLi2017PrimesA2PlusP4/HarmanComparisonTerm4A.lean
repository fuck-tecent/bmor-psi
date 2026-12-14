import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanComparisonTerm4Aux

/-!
# Harman Comparison Term 4A Assembly: `p * q <= floor(X^(1/2 - δ))`

Combines the 2-coordinate `q`-binning, 3-zone prime-pair density bound, boundary Type I error,
and dyadic Type II semiprime bounds from `HarmanComparisonTerm4Aux` to prove `harman_term4A_bound`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

section Term4AAssembly

/-- Odd prime pairs `(p, q)` in Part 4A (`1 <= p <= z₂ - 1`, `3 <= q <= p - 1`,
    `min p (z₂ / p) <= q`) satisfy `z₂ < 2 * (p * q)`. -/
lemma term4A_odd_pair_product_lower {p q z₂ : ℕ}
    (hp1 : 1 ≤ p) (hpz₂ : p ≤ z₂ - 1) (hq3 : 3 ≤ q) (hqp : q ≤ p - 1)
    (hq_min : min p (z₂ / p) ≤ q) :
    z₂ < 2 * (p * q) := by
  have hp_lt_z₂ : p < z₂ := by omega
  have hdiv_le_q : z₂ / p ≤ q := by
    by_cases h : p ≤ z₂ / p
    · rw [min_eq_left h] at hq_min; omega
    · rw [min_eq_right (by omega)] at hq_min; exact hq_min
  have hdiv_mod := Nat.div_add_mod z₂ p
  have hmod_lt : z₂ % p < p := Nat.mod_lt z₂ (by omega)
  by_cases hdiv2 : 2 ≤ z₂ / p
  · have h1 : p * 2 ≤ p * (z₂ / p) := Nat.mul_le_mul_left p hdiv2
    have h2 : p * (z₂ / p) ≤ p * q := Nat.mul_le_mul_left p hdiv_le_q
    nlinarith
  · have h1 : z₂ / p ≤ 1 := by omega
    have h2 : p * (z₂ / p) ≤ p * 1 := Nat.mul_le_mul_left p h1
    nlinarith

/-- Decomposition of Part 4A into the boundary difference across `(k, t)` bins plus
    at most `(Nat.log 2 (Nat.sqrt z_strip) + 1) * (2 * B_step + 2) * (Nat.log 2 z_strip + 1)`
    dyadic Type II semiprime blocks of error `E` each. -/
lemma term4A_bin_dyadic_decomp {X z₀ H z₁ z₂ z_strip s_min B_step : ℕ} {E : ℝ}
    (hX100 : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hz₁ : 3 ≤ z₁)
    (hs_min_pos : 1 ≤ s_min) (h2s_le_z₂ : 2 * s_min ≤ z₂)
    (hB : 1 ≤ B_step) (h2z_lt_pow4 : 2 * z_strip < (boxP1 X) ^ 4)
    (hE_nn : 0 ≤ E)
    (hdyad : ∀ M : ℕ, s_min ≤ M → M ≤ z_strip →
      ∀ (α β : ℕ → ℝ),
        (∀ m, |α m| ≤ 1) → (∀ r, |β r| ≤ 1) →
        (∀ n ∈ Finset.Icc 2 X,
          ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤
            100 * (Nat.log 2 X + 1) ^ 2) →
        (∀ n ∈ Finset.Icc 2 X,
          ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
            400 * (Nat.log 2 X + 1) ^ 2) →
        |∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
          if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * harmanDiff X z₀ H (m * r) else 0| ≤ E) :
    let K_set := Finset.range (Nat.log 2 (Nat.sqrt z_strip) + 1)
    let T_set := Finset.range (2 * B_step + 2)
    let P_set := (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime
    |∑ p ∈ P_set,
      ∑ q ∈ ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
          (fun q => p * q ≤ z_strip),
        ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m))| ≤
    (∑ kt ∈ K_set ×ˢ T_set,
      ∑ p ∈ P_set,
        ∑ q ∈ (qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2).filter
            (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
          |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
           ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
             harmanDiff X z₀ H (p * (q * m))|) +
    ((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) *
      ((2 * B_step + 2 : ℕ) : ℝ) *
      ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) * E := by
  dsimp only
  set upper := Nat.sqrt z_strip
  set K_set := Finset.range (Nat.log 2 upper + 1)
  set T_set := Finset.range (2 * B_step + 2)
  set I_set := Finset.range (Nat.log 2 z_strip + 1)
  set P_set := (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime
  -- Step 1: Rewrite Part 4A across (k, t) bins after dropping q = 2 (where 2 | p * (2 * m))
  have hpart_eq_bins :
      (∑ p ∈ P_set,
        ∑ q ∈ ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
            (fun q => p * q ≤ z_strip),
          ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m))) =
      ∑ kt ∈ K_set ×ˢ T_set,
        ∑ p ∈ P_set,
          ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
              (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
            ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, _⟩
    have hp_ge3 : 3 ≤ p := le_trans hz₁ (Finset.mem_Icc.mp hpIcc).1
    set Q_all := ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
      (fun q => p * q ≤ z_strip)
    set Q_odd := ((Finset.Icc 3 upper).filter Nat.Prime).filter
      (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip)
    have hsub_odd : Q_odd ⊆ Q_all := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hlo, hhi, hpq⟩
      rcases Finset.mem_filter.mp hqI with ⟨_, hqp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hqp⟩, hpq⟩
    have hdrop_two :
        (∑ q ∈ Q_all, ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m))) =
        ∑ q ∈ Q_odd, ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) := by
      symm
      apply Finset.sum_subset hsub_odd
      intro q hq_all hq_not
      rcases Finset.mem_filter.mp hq_all with ⟨hqI, hpq_le⟩
      rcases Finset.mem_filter.mp hqI with ⟨hqIcc, hqp⟩
      rcases Finset.mem_Icc.mp hqIcc with ⟨hlo, hhi⟩
      have hq2 : q = 2 := by
        by_contra hne2
        have hq3 : 3 ≤ q := by have := hqp.two_le; omega
        have hqp_lt : q < p := by omega
        have hq_up : q ≤ upper :=
          Nat.le_sqrt.mpr (le_trans (Nat.mul_le_mul_right q hqp_lt.le) hpq_le)
        exact hq_not (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hq_up⟩, hqp⟩, hlo, hhi, hpq_le⟩)
      subst hq2
      apply Finset.sum_eq_zero
      intro m _
      have heven : 2 ∣ p * (2 * m) := ⟨p * m, by ring⟩
      unfold harmanDiff
      rw [boxPrimeCount_eq_zero_of_even hX100 heven,
          boxRoughSeqPiecewise_eq_zero_of_even hz₀ heven]
      simp
    rw [hdrop_two]
    have hQ_biU : Q_odd = (K_set ×ˢ T_set).biUnion (fun kt =>
        (qBinPrimes B_step upper kt.1 kt.2).filter
          (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip)) := by
      dsimp only [Q_odd]
      rw [← biUnion_qBinPrimes_eq hB, Finset.filter_biUnion]
    rw [hQ_biU, Finset.sum_biUnion]
    intro kt₁ h1 kt₂ h2 hne
    dsimp only [Function.onFun]
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (qBinPrimes_pairwiseDisjoint B_step upper h1 h2 hne)
  rw [hpart_eq_bins]
  -- Step 2: Add and subtract the bin-approximated inner sum
  have hsplit_bin :
      |∑ kt ∈ K_set ×ˢ T_set,
        ∑ p ∈ P_set,
          ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
              (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
            ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m))| ≤
      (∑ kt ∈ K_set ×ˢ T_set,
        ∑ p ∈ P_set,
          ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
              (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
            |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
             ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
               harmanDiff X z₀ H (p * (q * m))|) +
      ∑ kt ∈ K_set ×ˢ T_set,
        |∑ p ∈ P_set,
          ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
              (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
            ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
              harmanDiff X z₀ H (p * (q * m))| := by
    calc |∑ kt ∈ K_set ×ˢ T_set, _|
        ≤ ∑ kt ∈ K_set ×ˢ T_set,
            |∑ p ∈ P_set,
              ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
                  (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
                ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ kt ∈ K_set ×ˢ T_set,
            ((∑ p ∈ P_set,
                ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
                    (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
                  |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
                   ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
                     harmanDiff X z₀ H (p * (q * m))|) +
             |∑ p ∈ P_set,
                ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
                    (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
                  ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
                    harmanDiff X z₀ H (p * (q * m))|) := by
          apply Finset.sum_le_sum
          intro kt _
          set A := ∑ p ∈ P_set,
            ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
                (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
              ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m))
          set B := ∑ p ∈ P_set,
            ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
                (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
              ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
                harmanDiff X z₀ H (p * (q * m))
          have hAB : |A| ≤ |A - B| + |B| := by
            have := abs_add_le (A - B) B
            simpa using this
          have hdiff_le : |A - B| ≤
              ∑ p ∈ P_set,
                ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
                    (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
                  |∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m)) -
                   ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
                     harmanDiff X z₀ H (p * (q * m))| := by
            dsimp only [A, B]
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun p _ => ?_))
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
          linarith
      _ = _ := Finset.sum_add_distrib
  -- Step 3: Bound each bin's decoupled bilinear sum by (#I_set) * E via dyadic partitioning of p * q
  have hper_bin_dyad : ∀ kt ∈ K_set ×ˢ T_set,
      |∑ p ∈ P_set,
        ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
            (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
          ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
            harmanDiff X z₀ H (p * (q * m))| ≤
      ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) * E := by
    intro ⟨k, t⟩ _
    dsimp only
    set Q_lo := max 3 (qBinLeft B_step k t)
    set Pairs := (P_set ×ˢ qBinPrimes B_step upper k t).filter
      (fun pq => max 2 (min pq.1 (z₂ / pq.1)) ≤ pq.2 ∧ pq.2 ≤ pq.1 - 1 ∧ pq.1 * pq.2 ≤ z_strip)
    have hpair_eq :
        (∑ p ∈ P_set,
          ∑ q ∈ (qBinPrimes B_step upper k t).filter
              (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
            ∑ m ∈ roughSet ((X / p) / q) Q_lo, harmanDiff X z₀ H (p * (q * m))) =
        ∑ pq ∈ Pairs, ∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo,
          harmanDiff X z₀ H (pq.1 * (pq.2 * m)) := by
      symm
      dsimp only [Pairs]
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      split_ifs with h
      · rw [Nat.div_div_eq_div_mul]
      · rfl
    rw [hpair_eq]
    set Pairs_i : ℕ → Finset (ℕ × ℕ) := fun i =>
      Pairs.filter (fun pq => s_min * 2 ^ i ≤ pq.1 * pq.2 ∧ pq.1 * pq.2 < s_min * 2 ^ (i + 1))
    have hPairs_biU : Pairs = I_set.biUnion Pairs_i := by
      ext pq
      simp only [Finset.mem_biUnion, Finset.mem_range, Pairs_i, Finset.mem_filter, I_set]
      constructor
      · intro hpq
        rcases Finset.mem_filter.mp hpq with ⟨hprod, hmin_q, hq_lt, hpq_hi⟩
        rcases Finset.mem_product.mp hprod with ⟨hpP, hqB⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1 with ⟨hpz₁, hpz₂⟩
        have hq3 := (mem_qBinPrimes_iff.mp hqB).1
        have hp1 : 1 ≤ pq.1 := by omega
        have h2pq : z₂ < 2 * (pq.1 * pq.2) :=
          term4A_odd_pair_product_lower hp1 hpz₂ hq3 hq_lt (le_trans (le_max_right 2 _) hmin_q)
        have hs_le : s_min ≤ pq.1 * pq.2 := by omega
        set d_q := (pq.1 * pq.2) / s_min
        have hd_pos : 1 ≤ d_q := (Nat.le_div_iff_mul_le hs_min_pos).mpr (by linarith)
        have hd_hi : d_q ≤ z_strip := le_trans (Nat.div_le_self _ _) hpq_hi
        set i := Nat.log 2 d_q
        have hi_lt : i < Nat.log 2 z_strip + 1 :=
          Nat.lt_succ_of_le (Nat.log_mono_right hd_hi)
        have h2i_le : 2 ^ i ≤ d_q := Nat.pow_log_le_self 2 (by omega)
        have hd_lt_2i1 : d_q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) d_q
        have hlo : s_min * 2 ^ i ≤ pq.1 * pq.2 := by
          have := (Nat.le_div_iff_mul_le hs_min_pos).mp h2i_le; linarith
        have hhi : pq.1 * pq.2 < s_min * 2 ^ (i + 1) := by
          have := (Nat.div_lt_iff_lt_mul hs_min_pos).mp hd_lt_2i1; linarith
        exact ⟨i, hi_lt, hpq, hlo, hhi⟩
      · rintro ⟨i, _, hpq, _, _⟩
        exact hpq
    have hPairs_disj : Set.PairwiseDisjoint (I_set : Set ℕ) Pairs_i := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun, Pairs_i]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hlo1, hhi1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hlo2, hhi2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (i₁ + 1) ≤ 2 ^ i₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.mul_le_mul_left s_min hpow; omega
      · have hpow : 2 ^ (i₂ + 1) ≤ 2 ^ i₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.mul_le_mul_left s_min hpow; omega
    rw [hPairs_biU, Finset.sum_biUnion hPairs_disj]
    calc |∑ i ∈ I_set, ∑ pq ∈ Pairs_i i,
            ∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo, harmanDiff X z₀ H (pq.1 * (pq.2 * m))|
        ≤ ∑ i ∈ I_set, |∑ pq ∈ Pairs_i i,
            ∑ m ∈ roughSet (X / (pq.1 * pq.2)) Q_lo, harmanDiff X z₀ H (pq.1 * (pq.2 * m))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I_set, E := by
          apply Finset.sum_le_sum
          intro i _
          rcases (Pairs_i i).eq_empty_or_nonempty with hempty | ⟨pq₀, hpq₀⟩
          · rw [hempty, Finset.sum_empty, abs_zero]; exact hE_nn
          · rcases Finset.mem_filter.mp hpq₀ with ⟨hpq₀_P, hlo₀, _⟩
            have hpq₀_hi : pq₀.1 * pq₀.2 ≤ z_strip := (Finset.mem_filter.mp hpq₀_P).2.2.2
            set M := s_min * 2 ^ i
            have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
            have hs_le_M : s_min ≤ M := by
              calc s_min = s_min * 1 := (mul_one s_min).symm
                _ ≤ s_min * 2 ^ i := Nat.mul_le_mul_left s_min h2i_pos
            have hM_le_z : M ≤ z_strip := le_trans hlo₀ hpq₀_hi
            have hM_pos : 1 ≤ M := le_trans hs_min_pos hs_le_M
            have h2M_lt : 2 * M < (boxP1 X) ^ 4 :=
              lt_of_le_of_lt (Nat.mul_le_mul_left 2 hM_le_z) h2z_lt_pow4
            refine dyadic_semiprime_block_typeII_le hX100 hM_pos h2M_lt
              (hdyad M hs_le_M hM_le_z) (Pairs_i i) (fun pq hpq => ?_)
            rcases Finset.mem_filter.mp hpq with ⟨hpq_P, hlo, hhi⟩
            rcases Finset.mem_filter.mp hpq_P with ⟨hprod, _, hq_le_p1, _⟩
            rcases Finset.mem_product.mp hprod with ⟨hpP, hqB⟩
            have hpp := (Finset.mem_filter.mp hpP).2
            have hp_ge3 : 3 ≤ pq.1 := le_trans hz₁ (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
            have hqp := (mem_qBinPrimes_iff.mp hqB).2.2.2
            have hhi_2M : pq.1 * pq.2 ≤ 2 * M := by
              have : s_min * 2 ^ (i + 1) = 2 * M := by dsimp [M]; ring
              omega
            exact ⟨hpp, hqp, by omega, hlo, hhi_2M⟩
      _ = ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) * E := by
          simp only [I_set, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_dyad :
      (∑ kt ∈ K_set ×ˢ T_set,
        |∑ p ∈ P_set,
          ∑ q ∈ (qBinPrimes B_step upper kt.1 kt.2).filter
              (fun q => max 2 (min p (z₂ / p)) ≤ q ∧ q ≤ p - 1 ∧ p * q ≤ z_strip),
            ∑ m ∈ roughSet ((X / p) / q) (max 3 (qBinLeft B_step kt.1 kt.2)),
              harmanDiff X z₀ H (p * (q * m))|) ≤
      ((Nat.log 2 upper + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
        ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) * E := by
    calc ∑ kt ∈ K_set ×ˢ T_set, |_|
        ≤ ∑ _kt ∈ K_set ×ˢ T_set, (((Nat.log 2 z_strip + 1 : ℕ) : ℝ) * E) :=
          Finset.sum_le_sum hper_bin_dyad
      _ = ((Nat.log 2 upper + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
            ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) * E := by
          simp only [K_set, T_set, Finset.sum_const, Finset.card_product, Finset.card_range,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  linarith

/-- Elementary inequality `Real.log u <= 4 * u ^ (1 / 4)` for all `0 < u`. -/
lemma log_le_four_mul_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have hu4_pos : 0 < u ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hu _
  have hlog_pow : Real.log (u ^ ((1 : ℝ) / 4)) = ((1 : ℝ) / 4) * Real.log u :=
    Real.log_rpow hu _
  have hle : Real.log (u ^ ((1 : ℝ) / 4)) ≤ u ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos hu4_pos
  linarith

/-- Common `log₂` upper bound `Nat.log 2 n + 1 <= 3 * Real.log X` for `n <= X` and `100000 <= X`. -/
lemma nat_log2_le_three_log {n X : ℕ} (hX100 : 100000 ≤ X) (hn : n ≤ X) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
  have hlog_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hl : Nat.log 2 n ≤ Nat.log 2 X := Nat.log_mono_right hn
  have hpow2 : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hlog_pow := Real.log_le_log (by positivity) hpow2
  rw [Real.log_pow] at hlog_pow
  have hlog2_half : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
  have hnat_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    nlinarith only [hlog_pow, hlog2_half, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
  have hn_le : (Nat.log 2 n : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast hl
  have hcast : ((Nat.log 2 n + 1 : ℕ) : ℝ) = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring
  linarith only [hcast, hn_le, hnat_le, hlog_ge10]

/-- Atomic Piece 1 bound: bilinear Type II sum over `(k, t, i)` blocks is at most `(1 / 4000) * Target`. -/
lemma term4A_piece1_le {X z_strip B_step : ℕ} {c₁ Target : ℝ}
    (hX100 : 100000 ≤ X) (hc₁_pos : 0 < c₁) (hz_le_X : z_strip ≤ X)
    (hB_le : (B_step : ℝ) ≤ Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)))
    (hlog_sq : (4352000000 / c₁) ^ 2 ≤ Real.log (X : ℝ))
    (hTarget_ge_rpow : (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) ≤ Target) :
    ((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) *
      ((2 * B_step + 2 : ℕ) : ℝ) *
      ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) *
      ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) ≤
    ((1 : ℝ) / 4000) * Target := by
  have hlog_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog_ge10]
  have hsqrt_ge3 : 3 ≤ Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith only [hlog_ge10])
  have hK_le := nat_log2_le_three_log hX100 (le_trans (Nat.sqrt_le_self z_strip) hz_le_X)
  have hI_le := nat_log2_le_three_log hX100 hz_le_X
  have hT_le : ((2 * B_step + 2 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
    have h2 : (2 : ℝ) ≤ Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
      nlinarith only [hlog_ge10, hsqrt_ge3]
    have hcast : ((2 * B_step + 2 : ℕ) : ℝ) = 2 * (B_step : ℝ) + 2 := by push_cast; ring
    linarith only [hcast, hB_le, h2]
  have hprod_le :
      ((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) *
        ((2 * B_step + 2 : ℕ) : ℝ) *
        ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) ≤
      27 * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (Real.log (X : ℝ)) := by
    have h1 := mul_le_mul hK_le hT_le (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hI_le (by positivity) (by positivity)
    have heq : (3 * Real.log (X : ℝ)) * (3 * Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) *
        (3 * Real.log (X : ℝ)) = 27 * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (Real.log (X : ℝ)) := by ring
    linarith only [h2, heq]
  have hsqrt_big : 4352000000 / c₁ ≤ Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4352000000 / c₁)]
    exact Real.sqrt_le_sqrt hlog_sq
  set E := (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6
  have hratio :
      27 * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (Real.log (X : ℝ)) * E =
      (27 / Real.sqrt (Real.log (X : ℝ))) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) := by
    dsimp only [E]
    have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
      Real.mul_self_sqrt hlog_pos.le
    have hsqrt_ne : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := by positivity
    field_simp [hlog_pos.ne', hsqrt_ne]
    nlinarith only [hsq]
  have hcoeff : 27 / Real.sqrt (Real.log (X : ℝ)) ≤ (1 / 4000) * (c₁ / 128) := by
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hsqrt_big (by positivity : (0 : ℝ) ≤ (1 / 4000) * (c₁ / 128))
    have hsimp : (1 / 4000) * (c₁ / 128) * (4352000000 / c₁) = (8500 : ℝ) := by
      field_simp [hc₁_pos.ne']; ring
    linarith only [hm, hsimp]
  calc ((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) *
          ((Nat.log 2 z_strip + 1 : ℕ) : ℝ) * E
      ≤ (27 * (Real.log (X : ℝ)) ^ 3 * Real.sqrt (Real.log (X : ℝ))) * E :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = (27 / Real.sqrt (Real.log (X : ℝ))) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) := hratio
    _ ≤ ((1 / 4000) * (c₁ / 128)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = ((1 : ℝ) / 4000) * ((c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) := by ring
    _ ≤ ((1 : ℝ) / 4000) * Target := mul_le_mul_of_nonneg_left hTarget_ge_rpow (by positivity)

/-- Atomic Piece 2 bound: `200 * boxMainTerm X` times the 3-zone pair density sum is at most `(1 / 4000) * Target`. -/
lemma term4A_piece2_le {X z_strip : ℕ} {C_m c₁ Target : ℝ}
    (hX100 : 100000 ≤ X) (hCm_pos : 0 < C_m) (hc₁_pos : 0 < c₁)
    (hbox_nn : 0 ≤ boxMainTerm X) (hz_le_X : z_strip ≤ X)
    (hlog_ge10k : 10000 ≤ Real.log (X : ℝ))
    (hlog_pow4 : (8000000000 / c₁) ^ 4 ≤ Real.log (X : ℝ))
    (hlog_Cm : 32400 * C_m ^ 2 * 4000 / c₁ ≤ Real.log (X : ℝ))
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      |(∑ p ∈ (Finset.Icc y (z - 1)).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) -
        Real.log (Real.log (z : ℝ) / Real.log (y : ℝ))| ≤
        C_m * (y : ℝ) ^ (-(7 : ℝ) / 32))
    (hTarget_ge_div : (c₁ / Real.log (X : ℝ)) * boxMainTerm X ≤ Target) :
    let B_step := Nat.floor (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)))
    200 * boxMainTerm X *
      (∑ kt ∈ Finset.range (Nat.log 2 (Nat.sqrt z_strip) + 1) ×ˢ Finset.range (2 * B_step + 2),
        ∑ rq ∈ (qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2 ×ˢ
            qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2).filter (fun rq => rq.1 < rq.2),
          (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) ≤
    ((1 : ℝ) / 4000) * Target := by
  dsimp only
  set B_step := Nat.floor (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)))
  set B_big : ℝ := (Real.log (X : ℝ)) ^ 16
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog_ge10k]
  have hsqrt_ge100 : 100 ≤ Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hlog_ge10k])
  have hB_ge1 : 1 ≤ B_step := by
    have h100 : 100 ≤ B_step := Nat.le_floor (by
      have : ((100 : ℕ) : ℝ) ≤ Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
        push_cast; nlinarith only [hlog_ge10k, hsqrt_ge100]
      exact this)
    omega
  by_cases hup3 : 3 ≤ Nat.sqrt z_strip
  · have hBbig5 : (5 : ℝ) ≤ B_big := by
      dsimp only [B_big]
      have h1 : (10000 : ℝ) ^ 16 ≤ (Real.log (X : ℝ)) ^ 16 :=
        pow_le_pow_left₀ (by norm_num) hlog_ge10k 16
      have h2 : (5 : ℝ) ≤ (10000 : ℝ) ^ 16 := by norm_num
      linarith only [h1, h2]
    have h3z := total_qBin_pair_density_bound (B_big := B_big) (B_step := B_step)
      (upper := Nat.sqrt z_strip) hB_ge1 hup3 hBbig5 hCm_pos.le hmert
    dsimp only at h3z
    set K_mid := (Finset.range (Nat.log 2 (Nat.sqrt z_strip) + 1)).filter
      (fun k => B_step ≤ 2 ^ k ∧ ((2 ^ k : ℕ) : ℝ) < B_big)
    have hKmid_card : (K_mid.card : ℝ) ≤ 130 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
      set K_cap := Nat.floor (128 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) + 1
      have hsub : K_mid ⊆ Finset.range K_cap := by
        intro k hk
        have hk_lt_big : ((2 ^ k : ℕ) : ℝ) < B_big := (Finset.mem_filter.mp hk).2.2
        have hlog_2k := Real.log_le_log (by positivity) hk_lt_big.le
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_2k
        have hlog_Bbig : Real.log B_big ≤ 64 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
          dsimp only [B_big]
          rw [Real.log_pow]
          push_cast
          have hq := log_le_four_mul_rpow_quarter hlog_pos
          linarith only [hq]
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
        have hk_r : (k : ℝ) ≤ 128 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
          nlinarith only [hlog_2k, hlog_Bbig, hlog2, Nat.cast_nonneg (α := ℝ) k]
        have hk_fl : k ≤ Nat.floor (128 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) :=
          Nat.le_floor hk_r
        exact Finset.mem_range.mpr (by omega)
      have hcard_le : (K_mid.card : ℝ) ≤ (K_cap : ℝ) := by
        have hc : K_mid.card ≤ K_cap := by simpa using Finset.card_le_card hsub
        exact_mod_cast hc
      have hcap_le : (K_cap : ℝ) ≤ 128 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) + 1 := by
        have hfl := Nat.floor_le (by positivity : 0 ≤ 128 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4))
        have hcast : (K_cap : ℝ) = (Nat.floor (128 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) : ℝ) + 1 := by
          dsimp only [K_cap]; push_cast; ring
        linarith only [hfl, hcast]
      have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (by linarith only [hlog_ge10k]) (by norm_num)
      linarith only [hcard_le, hcap_le, hr1]
    have hB_ge_half : ((1 : ℝ) / 2) * (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ))) ≤ (B_step : ℝ) := by
      have hfl : Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) - 1 < (B_step : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
        nlinarith only [hlog_ge10k, hsqrt_ge100]
      linarith only [hfl, h2]
    have hrpow_quarter_big : 8000000000 / c₁ ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
      have hr := Real.rpow_le_rpow (by positivity) hlog_pow4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      have hpow_r : ((8000000000 / c₁) ^ 4) ^ ((1 : ℝ) / 4) = 8000000000 / c₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hpow_r] at hr
    have hz2_dens :
        (16 * (K_mid.card : ℝ) + 64) / (B_step : ℝ) ≤
        c₁ / (1600000 * Real.log (X : ℝ)) := by
      have hr1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (by linarith only [hlog_ge10k]) (by norm_num)
      have hnum : 16 * (K_mid.card : ℝ) + 64 ≤ 2200 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
        linarith only [hKmid_card, hr1]
      have hB_rpow : ((1 : ℝ) / 2) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) *
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * Real.log (X : ℝ)) ≤ (B_step : ℝ) := by
        have hq2 : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) =
            Real.sqrt (Real.log (X : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog_pos]; norm_num
        have heq : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) *
            Real.log (X : ℝ) = Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
          rw [hq2]; ring
        linarith only [hB_ge_half, heq]
      calc (16 * (K_mid.card : ℝ) + 64) / (B_step : ℝ)
          ≤ (2200 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) /
              (((1 : ℝ) / 2) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) *
                (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * Real.log (X : ℝ))) :=
            div_le_div₀ (by positivity) hnum (by positivity) hB_rpow
        _ = 4400 / ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * Real.log (X : ℝ)) := by
            have hq_ne : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
            field_simp [hq_ne, hlog_pos.ne']; ring
        _ ≤ 4400 / ((8000000000 / c₁) * Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_right hrpow_quarter_big hlog_pos.le)
        _ ≤ c₁ / (1600000 * Real.log (X : ℝ)) := by
            have hrew : 4400 / ((8000000000 / c₁) * Real.log (X : ℝ)) =
                (4400 / 8000000000) * (c₁ / Real.log (X : ℝ)) := by
              field_simp [hc₁_pos.ne', hlog_pos.ne']
            have hrew2 : c₁ / (1600000 * Real.log (X : ℝ)) =
                (1 / 1600000) * (c₁ / Real.log (X : ℝ)) := by
              field_simp [hlog_pos.ne']
            rw [hrew, hrew2]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hz3_dens :
        2 * C_m ^ 2 * ((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) *
          ((2 * B_step + 2 : ℕ) : ℝ) * B_big ^ (-(7 : ℝ) / 16) ≤
        c₁ / (1600000 * Real.log (X : ℝ)) := by
      have hBbig_pow : B_big ^ (-(7 : ℝ) / 16) = 1 / (Real.log (X : ℝ)) ^ 7 := by
        dsimp only [B_big]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
        have hexp : ((16 : ℕ) : ℝ) * (-(7 : ℝ) / 16) = -(7 : ℝ) := by norm_num
        rw [hexp, show (-(7 : ℝ)) = -((7 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hlog_pos.le, Real.rpow_natCast, one_div]
      have hK_le := nat_log2_le_three_log hX100 (le_trans (Nat.sqrt_le_self z_strip) hz_le_X)
      have hT_le2 : ((2 * B_step + 2 : ℕ) : ℝ) ≤ 3 * (Real.log (X : ℝ)) ^ 2 := by
        have h1 : (B_step : ℝ) ≤ Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) :=
          Nat.floor_le (by positivity)
        have h2 : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
          calc Real.sqrt (Real.log (X : ℝ))
              ≤ Real.sqrt ((Real.log (X : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hlog_ge10k])
            _ = Real.log (X : ℝ) := Real.sqrt_sq hlog_pos.le
        have hB_le2 : (B_step : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by
          nlinarith only [h1, h2, hlog_pos]
        have h2_sq : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog_ge10k]
        have hcast : ((2 * B_step + 2 : ℕ) : ℝ) = 2 * (B_step : ℝ) + 2 := by push_cast; ring
        linarith only [hcast, hB_le2, h2_sq]
      have hprod_KT :
          ((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) * ((2 * B_step + 2 : ℕ) : ℝ) ≤
          9 * (Real.log (X : ℝ)) ^ 3 := by
        have hm := mul_le_mul hK_le hT_le2 (by positivity) (by positivity)
        have heq : (3 * Real.log (X : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2) =
            9 * (Real.log (X : ℝ)) ^ 3 := by ring
        linarith only [hm, heq]
      have hlog4_ge : 28800000 * C_m ^ 2 / c₁ ≤ (Real.log (X : ℝ)) ^ 3 := by
        have h1_le_sq : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog_ge10k]
        have hlog_le_cub : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
          have hm := mul_le_mul_of_nonneg_right h1_le_sq hlog_pos.le
          have hcub : (Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 3 := by ring
          linarith only [hm, hcub]
        have hcoeff_le : 28800000 * C_m ^ 2 / c₁ ≤ 32400 * C_m ^ 2 * 4000 / c₁ := by
          have hnn : 0 ≤ C_m ^ 2 / c₁ := by positivity
          have heq1 : 28800000 * C_m ^ 2 / c₁ = 28800000 * (C_m ^ 2 / c₁) := by ring
          have heq2 : 32400 * C_m ^ 2 * 4000 / c₁ = 129600000 * (C_m ^ 2 / c₁) := by ring
          linarith only [hnn, heq1, heq2]
        exact le_trans hcoeff_le (le_trans hlog_Cm hlog_le_cub)
      rw [hBbig_pow]
      calc 2 * C_m ^ 2 * ((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) *
              ((2 * B_step + 2 : ℕ) : ℝ) * (1 / (Real.log (X : ℝ)) ^ 7)
          = 2 * C_m ^ 2 * (((Nat.log 2 (Nat.sqrt z_strip) + 1 : ℕ) : ℝ) *
              ((2 * B_step + 2 : ℕ) : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 7) := by ring
        _ ≤ 2 * C_m ^ 2 * (9 * (Real.log (X : ℝ)) ^ 3) * (1 / (Real.log (X : ℝ)) ^ 7) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_KT (by positivity)) (by positivity)
        _ = (18 * C_m ^ 2 / (Real.log (X : ℝ)) ^ 3) * (1 / Real.log (X : ℝ)) := by
            field_simp [hlog_pos.ne']; ring
        _ ≤ (c₁ / 1600000) * (1 / Real.log (X : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hm := mul_le_mul_of_nonneg_right hlog4_ge hc₁_pos.le
            have hsimp : 28800000 * C_m ^ 2 / c₁ * c₁ = 18 * C_m ^ 2 * 1600000 := by
              field_simp [hc₁_pos.ne']; ring
            linarith only [hm, hsimp]
        _ = c₁ / (1600000 * Real.log (X : ℝ)) := by field_simp [hlog_pos.ne']
    have htot_dens :
        (∑ kt ∈ Finset.range (Nat.log 2 (Nat.sqrt z_strip) + 1) ×ˢ Finset.range (2 * B_step + 2),
          ∑ rq ∈ (qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2 ×ˢ
              qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2).filter (fun rq => rq.1 < rq.2),
            (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) ≤
        c₁ / (800000 * Real.log (X : ℝ)) := by
      have hsum2 : c₁ / (1600000 * Real.log (X : ℝ)) + c₁ / (1600000 * Real.log (X : ℝ)) =
          c₁ / (800000 * Real.log (X : ℝ)) := by field_simp [hlog_pos.ne']; ring
      linarith only [h3z, hz2_dens, hz3_dens, hsum2]
    calc 200 * boxMainTerm X * _
        ≤ 200 * boxMainTerm X * (c₁ / (800000 * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left htot_dens (by positivity)
      _ = ((1 : ℝ) / 4000) * ((c₁ / Real.log (X : ℝ)) * boxMainTerm X) := by
          field_simp [hlog_pos.ne']; ring
      _ ≤ ((1 : ℝ) / 4000) * Target :=
          mul_le_mul_of_nonneg_left hTarget_ge_div (by positivity)
  · have hempty_all : ∀ k t, qBinPrimes B_step (Nat.sqrt z_strip) k t = ∅ := by
      intro k t
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases mem_qBinPrimes_iff.mp hq with ⟨hq3, _, hq_hi, _⟩
      have : q < Nat.sqrt z_strip + 1 := lt_of_lt_of_le hq_hi (min_le_left _ _)
      omega
    have hzero :
        (∑ kt ∈ Finset.range (Nat.log 2 (Nat.sqrt z_strip) + 1) ×ˢ Finset.range (2 * B_step + 2),
          ∑ rq ∈ (qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2 ×ˢ
              qBinPrimes B_step (Nat.sqrt z_strip) kt.1 kt.2).filter (fun rq => rq.1 < rq.2),
            (rho (rq.2 * rq.1) : ℝ) / ((rq.2 * rq.1 : ℕ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro kt _
      rw [hempty_all, Finset.empty_product, Finset.filter_empty, Finset.sum_empty]
    rw [hzero, mul_zero]
    have hT_nn : 0 ≤ Target :=
      le_trans (mul_nonneg (div_nonneg hc₁_pos.le hlog_pos.le) hbox_nn) hTarget_ge_div
    positivity

/-- Main Part 4A bound: for any `0 < δ <= 1 / 1000`, the comparison difference across the
    semiprime range `p in [z₁, z₂ - 1]`, `q in [z'(p), p - 1]`, `p * q <= floor(X^(1/2 - δ))`
    is at most `(1 / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X` for sufficiently large `X`. -/
theorem harman_term4A_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      let z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
      |∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ q ∈ ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
            (fun q => p * q ≤ z_strip),
          ∑ m ∈ roughSet ((X / p) / q) q,
            ((boxPrimeCount X (p * (q * m)) : ℝ) - boxRoughSeqPiecewise X z₀ H (p * (q * m)))| ≤
      ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
  rcases harman_typeII_dyadic_bound δ hδ hδ_le with ⟨X₁, hX₁, htypeII⟩
  rcases boxPrimeCount_typeI_extended with ⟨X₂, hX₂, htypeI_A⟩
  rcases sum_rho_div_p_asymptotic with ⟨C_m, hCm_pos, hmert⟩
  rcases sieveProd_global_bounds with ⟨c₁, _c₂, hc₁_pos, _, hsieve⟩
  rcases boxMainTerm_lower with ⟨X₃, hX₃, hbox_lo⟩
  rcases eventually_rpow_three_quarters_lt_boxP1_pow4 with ⟨X₄, hX₄, hpow4_gt⟩
  rcases eventually_mul_log_add_one_pow_le_rpow 16 0 (by norm_num : (0 : ℝ) < (1 : ℝ) / 10000) with
    ⟨X₅, hX₅, hgap_ev⟩
  rcases eventually_mul_log_add_one_pow_le_rpow (51200000 / c₁) 3
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 100) with ⟨X₆, hX₆, hA_ev⟩
  rcases boxRoughSeqPiecewise_typeI_subhalf_bound δ δ ((1 : ℝ) / 400000)
      hδ (by linarith only [hδ_le]) hδ (by norm_num) with ⟨X₇, hX₇, htypeI_B⟩
  set L_req : ℝ := max 10000
    (max ((4352000000 / c₁) ^ 2)
      (max ((8000000000 / c₁) ^ 4)
        (32400 * C_m ^ 2 * 4000 / c₁)))
  have hlog_ev : ∀ᶠ x : ℝ in Filter.atTop, L_req ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop L_req
  rcases Filter.eventually_atTop.mp hlog_ev with ⟨R₈, hR₈⟩
  set X₈ := max 100000 (Nat.ceil R₈)
  refine ⟨max X₁ (max X₂ (max X₃ (max X₄ (max X₅ (max X₆ (max X₇ X₈)))))),
    le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge3 : X₃ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_ge4 : X₄ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hX_ge5 : X₅ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hX
  have hX_ge6 : X₆ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hX
  have hX_ge7 : X₇ ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))))) hX
  have hX_ge8 : X₈ ≤ X :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))))) hX
  have hX100 : 100000 ≤ X := le_trans hX₁ hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hL_ge : L_req ≤ Real.log (X : ℝ) := by
    apply hR₈ (X : ℝ)
    calc R₈ ≤ (Nat.ceil R₈ : ℝ) := Nat.le_ceil R₈
      _ ≤ (X₈ : ℝ) := by exact_mod_cast le_max_right 100000 (Nat.ceil R₈)
      _ ≤ (X : ℝ) := by exact_mod_cast hX_ge8
  have hlog_ge_10000 : 10000 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL_ge
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog_ge_10000]
  have h16_rpow : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := by
    simpa using hgap_ev X hX_ge5
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  set z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set s_min := Nat.floor ((X : ℝ) ^ ((2504 : ℝ) / 10000))
  set B_step := Nat.floor (Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)))
  have hz₀_ge3 : 3 ≤ z₀ := by
    apply Nat.le_floor
    have h1 : (10000 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 :=
      pow_le_pow_left₀ (by norm_num) hlog_ge_10000 30
    have h2 : ((3 : ℕ) : ℝ) ≤ (10000 : ℝ) ^ 30 := by norm_num
    linarith only [h1, h2]
  have hz₁_ge3 : 3 ≤ z₁ := by
    apply Nat.le_floor
    calc ((3 : ℕ) : ℝ) ≤ 16 := by norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := h16_rpow
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)
  have hpow101 : X < z₁ ^ 101 := by
    have h2_rpow : (2 : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 100000) := by
      have hsq : ((X : ℝ) ^ ((5 : ℝ) / 100000)) ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 10000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have hnn := Real.rpow_nonneg hX_pos.le ((5 : ℝ) / 100000)
      nlinarith only [hsq, h16_rpow, hnn]
    have hz₁_gt : (X : ℝ) ^ ((995 : ℝ) / 100000) < (z₁ : ℝ) := by
      have hfl : (X : ℝ) ^ ((1 : ℝ) / 100) - 1 < (z₁ : ℝ) := Nat.sub_one_lt_floor _
      have hmul : (2 : ℝ) * (X : ℝ) ^ ((995 : ℝ) / 100000) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (2 : ℝ) * (X : ℝ) ^ ((995 : ℝ) / 100000)
            ≤ (X : ℝ) ^ ((5 : ℝ) / 100000) * (X : ℝ) ^ ((995 : ℝ) / 100000) :=
              mul_le_mul_of_nonneg_right h2_rpow (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((995 : ℝ) / 100000) :=
        Real.one_le_rpow hX_ge1_r (by norm_num)
      linarith only [hfl, hmul, hge1]
    have hrpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg hX_pos.le _) hz₁_gt (by norm_num : (0 : ℝ) < 101)
    have hlhs : (X : ℝ) ≤ ((X : ℝ) ^ ((995 : ℝ) / 100000)) ^ (101 : ℝ) := by
      rw [← Real.rpow_mul hX_pos.le]
      calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (X : ℝ) ^ (((995 : ℝ) / 100000) * 101) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)
    have hrhs : (z₁ : ℝ) ^ (101 : ℝ) = ((z₁ ^ 101 : ℕ) : ℝ) := by
      rw [show (101 : ℝ) = ((101 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    have hX_lt_r : (X : ℝ) < ((z₁ ^ 101 : ℕ) : ℝ) := by linarith only [hlhs, hrpow_lt, hrhs]
    exact_mod_cast hX_lt_r
  have hs_min_pos : 1 ≤ s_min :=
    Nat.le_floor (Real.one_le_rpow hX_ge1_r (by norm_num))
  have h2s_le_z₂ : 2 * s_min ≤ z₂ := by
    have hs_le : (s_min : ℝ) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) := Nat.floor_le (by positivity)
    have hgap : 4 * (X : ℝ) ^ ((2504 : ℝ) / 10000) ≤ (X : ℝ) ^ ((2505 : ℝ) / 10000) := by
      calc 4 * (X : ℝ) ^ ((2504 : ℝ) / 10000)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
            mul_le_mul_of_nonneg_right (by linarith only [h16_rpow]) (by positivity)
        _ = (X : ℝ) ^ ((2505 : ℝ) / 10000) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) := Real.one_le_rpow hX_ge1_r (by norm_num)
    have hfl : (X : ℝ) ^ ((2505 : ℝ) / 10000) - 1 < (z₂ : ℝ) := Nat.sub_one_lt_floor _
    have hlt : ((2 * s_min : ℕ) : ℝ) < (z₂ : ℝ) := by
      have hcast : ((2 * s_min : ℕ) : ℝ) = 2 * (s_min : ℝ) := by push_cast; ring
      linarith only [hcast, hs_le, hgap, hge1, hfl]
    exact (Nat.cast_lt.mp hlt).le
  have hB_ge1 : 1 ≤ B_step := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlog_ge_10000])
    apply Nat.le_floor
    have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1]
    nlinarith only [hlog_ge_10000, hsqrt_ge1]
  have h2z_lt_pow4 : 2 * z_strip < (boxP1 X) ^ 4 := by
    have hz_le : (z_strip : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      le_trans (Nat.floor_le (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith only [hδ]))
    have h2_le : (2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right
              (le_trans (by linarith only [h16_rpow])
                (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num : (1 : ℝ) / 10000 ≤ 1 / 4)))
              (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hfl_34 : 2 * z_strip ≤ Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) := by
      apply Nat.le_floor
      have hcast : ((2 * z_strip : ℕ) : ℝ) = 2 * (z_strip : ℝ) := by push_cast; ring
      linarith only [hcast, hz_le, h2_le]
    exact lt_of_le_of_lt hfl_34 (hpow4_gt X hX_ge4)
  set E := (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6
  have hdecomp := term4A_bin_dyadic_decomp (z₀ := z₀) (H := H) (z₁ := z₁) (z₂ := z₂)
    (z_strip := z_strip) (s_min := s_min) (B_step := B_step) (E := E)
    hX100 hz₀_ge3 hz₁_ge3 hs_min_pos h2s_le_z₂ hB_ge1 h2z_lt_pow4 (by positivity)
    (fun M hsM hMz α β hα hβ hdiv hgauss =>
      htypeII X hX_ge1 M α β hsM hMz hα hβ hdiv hgauss)
  have hbdry := term4A_boundary_diff_bound (X := X) (z₀ := z₀) (H := H)
    (z₁ := z₁) (z₂ := z₂) (z_strip := z_strip) (B_step := B_step)
    (by omega : 2 ≤ z₁) hpow101
  have hsqrt_ge5 : 5 ≤ Nat.sqrt X + 1 := by
    have : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    omega
  have hsieve_lo : c₁ / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1) := by
    have h1 := (hsieve (Nat.sqrt X + 1) hsqrt_ge5).1
    have hsqrt_le_X : Nat.sqrt X + 1 ≤ X := by
      have hsq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      have hge10 : 10 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
      nlinarith
    have hlog_le : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hsqrt_le_X)
    exact le_trans (div_le_div_of_nonneg_left hc₁_pos.le
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt X + 1))) hlog_le) h1
  have hbox_pos : 0 < boxMainTerm X :=
    lt_of_lt_of_le (by positivity) (hbox_lo X hX_ge3)
  set Target := sieveProd (Nat.sqrt X + 1) * boxMainTerm X
  have hTarget_ge_div : (c₁ / Real.log (X : ℝ)) * boxMainTerm X ≤ Target :=
    mul_le_mul_of_nonneg_right hsieve_lo hbox_pos.le
  have hTarget_ge_rpow :
      (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) ≤ Target := by
    have hm := mul_le_mul_of_nonneg_left (hbox_lo X hX_ge3) (by positivity : 0 ≤ c₁ / Real.log (X : ℝ))
    have hrew : (c₁ / Real.log (X : ℝ)) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) =
        (c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) := by
      field_simp [hlog_pos.ne']
    linarith only [hTarget_ge_div, hm, hrew]
  have hz_strip_le_X : z_strip ≤ X := by
    have h1 : (z_strip : ℝ) ≤ (X : ℝ) :=
      le_trans (Nat.floor_le (by positivity))
        (le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith only [hδ] : (1 : ℝ) / 2 - δ ≤ 1))
          (by rw [Real.rpow_one]))
    exact_mod_cast h1
  have hpiece1 := term4A_piece1_le (X := X) (z_strip := z_strip) (B_step := B_step)
    hX100 hc₁_pos hz_strip_le_X (Nat.floor_le (by positivity))
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge) hTarget_ge_rpow
  have hpiece2 := term4A_piece2_le (X := X) (z_strip := z_strip)
    hX100 hCm_pos hc₁_pos hbox_pos.le hz_strip_le_X hlog_ge_10000
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge)
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge)
    hmert hTarget_ge_div
  have hz_strip_pos : 1 ≤ z_strip :=
    Nat.le_floor (Real.one_le_rpow hX_ge1_r (by linarith only [hδ_le]))
  have hpiece3 :
      100 *
        (∑ d ∈ oddSqfModuli z_strip,
          |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      ((1 : ℝ) / 4000) * Target := by
    have hz_le_56 : z_strip ≤ Nat.floor ((X : ℝ) ^ ((56 : ℝ) / 100)) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by linarith only [hδ]))
    have hA := htypeI_A X hX_ge2 z_strip hz_strip_pos hz_le_56
    have hlog3_le : (51200000 / c₁) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1 := hA_ev X hX_ge6
      have hle : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 3 := by
        calc (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 2 :=
              pow_le_pow_left₀ hlog_pos.le (by linarith only [hlog_pos]) 2
          _ ≤ (Real.log (X : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith only [hlog_pos]) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 51200000 / c₁)
      linarith only [h1, hm]
    have h100_le :
        100 * (X : ℝ) ^ ((74 : ℝ) / 100) ≤
        ((1 : ℝ) / 4000) * ((c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) := by
      have hrew_rhs :
          ((1 : ℝ) / 4000) * ((c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) =
          (((1 : ℝ) / 4000) * (c₁ / 128) * (X : ℝ) ^ ((3 : ℝ) / 4)) / (Real.log (X : ℝ)) ^ 2 := by ring
      rw [hrew_rhs, le_div_iff₀ (by positivity : 0 < (Real.log (X : ℝ)) ^ 2)]
      have hsplit : (X : ℝ) ^ ((3 : ℝ) / 4) = (X : ℝ) ^ ((74 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [← Real.rpow_add hX_pos]; congr 1; norm_num
      rw [hsplit]
      have hm := mul_le_mul_of_nonneg_left hlog3_le
        (by positivity : 0 ≤ ((1 : ℝ) / 4000) * (c₁ / 128) * (X : ℝ) ^ ((74 : ℝ) / 100))
      have hsimp : ((1 : ℝ) / 4000) * (c₁ / 128) * ((X : ℝ) ^ ((74 : ℝ) / 100) *
          ((51200000 / c₁) * (Real.log (X : ℝ)) ^ 2)) =
          100 * (X : ℝ) ^ ((74 : ℝ) / 100) * (Real.log (X : ℝ)) ^ 2 := by
        field_simp [hc₁_pos.ne']; ring
      have hm' : ((1 : ℝ) / 4000) * (c₁ / 128) * ((X : ℝ) ^ ((74 : ℝ) / 100) *
          ((51200000 / c₁) * (Real.log (X : ℝ)) ^ 2)) ≤
          ((1 : ℝ) / 4000) * (c₁ / 128) * ((X : ℝ) ^ ((74 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100)) := by
        linarith only [hm]
      linarith only [hm', hsimp]
    calc 100 * (∑ d ∈ oddSqfModuli z_strip, _)
        ≤ 100 * (X : ℝ) ^ ((74 : ℝ) / 100) := mul_le_mul_of_nonneg_left hA (by norm_num)
      _ ≤ ((1 : ℝ) / 4000) * ((c₁ / 128) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) := h100_le
      _ ≤ ((1 : ℝ) / 4000) * Target := mul_le_mul_of_nonneg_left hTarget_ge_rpow (by positivity)
  have hpiece4 :
      100 *
        (∑ d ∈ oddSqfModuli z_strip,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeqPiecewise X z₀ H n) -
            ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      ((1 : ℝ) / 4000) * Target := by
    have hB := htypeI_B X hX_ge7 z_strip hz_strip_pos (le_refl _)
    have hm := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 100)
    have hrew : (100 : ℝ) * (((1 : ℝ) / 400000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X) =
        ((1 : ℝ) / 4000) * Target := by dsimp [Target]; ring
    linarith only [hm, hrew]
  have hT_assoc : ((1 : ℝ) / 1000) * Target = ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
    dsimp [Target]; ring
  change |∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
    ∑ q ∈ ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
        (fun q => p * q ≤ z_strip),
      ∑ m ∈ roughSet ((X / p) / q) q, harmanDiff X z₀ H (p * (q * m))| ≤
    ((1 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X
  dsimp only [E] at hdecomp
  dsimp only at hpiece2
  linarith only [hdecomp, hbdry, hpiece1, hpiece2, hpiece3, hpiece4, hT_assoc]

end Term4AAssembly

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

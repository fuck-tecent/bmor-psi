import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs

-- Adapted from lean/Conjectures/Goldbach/KcTargetThm26BilinearV2/Assembly.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-! Bump lemmas (by TV) and the assembly of Theorem 2.6 from the blocks (Section 3). -/

namespace KcThm26

open Finset Complex

theorem rho_eq_zero {y : ℝ} (hy : y ≤ 1) : rho y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem rho_eq_one {y : ℝ} (hy : 2 ≤ y) : rho y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rho_mono : Monotone rho := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem isBump_bump0 : IsBump bump0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) rho :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => rho (y / 2)) :=
      h1.comp (contDiff_id.div_const 2)
    exact h1.sub h2
  · intro u hu
    rcases hu with hu | hu
    · simp only [bump0, rho_eq_zero hu, rho_eq_zero (show u / 2 ≤ 1 by linarith), sub_self]
    · simp only [bump0, rho_eq_one (show 2 ≤ u by linarith),
        rho_eq_one (show 2 ≤ u / 2 by linarith), sub_self]
  · intro u
    have hle1 : rho u ≤ 1 := Real.smoothTransition.le_one _
    have hge0 : 0 ≤ rho (u / 2) := Real.smoothTransition.nonneg _
    refine ⟨?_, by simp only [bump0]; linarith⟩
    by_cases hu : u ≤ 1
    · simp only [bump0, rho_eq_zero hu, rho_eq_zero (show u / 2 ≤ 1 by linarith), sub_self,
        le_refl]
    · have : rho (u / 2) ≤ rho u := rho_mono (by linarith)
      simp only [bump0]; linarith

theorem isCutoff_cutoff0 : IsCutoff cutoff0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub (contDiff_id.pow 2))).div_const 9)
  · intro u hu
    have h2 : u ^ 2 ≤ 16 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  · intro u hu
    have h2 : 25 ≤ u ^ 2 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.zero_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
  · intro u
    simp only [cutoff0, neg_sq]
  · intro u
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Partition of unity on the dyadic scales `Y = 2^j`, `j < J`. -/
theorem sum_bump0_eq_one {J a : ℕ} (ha : 2 ≤ a) (haJ : a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 1 := by
  have hstep : ∀ j : ℕ, bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) =
      rho ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) - rho ((a : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
    intro j
    simp only [bump0]
    congr 2
    push_cast
    rw [pow_succ, div_div]
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_range_sub']
  have h0 : rho ((a : ℝ) / ((2 ^ 0 : ℕ) : ℝ)) = 1 := by
    apply rho_eq_one
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    simpa using this
  have hJ : rho ((a : ℝ) / ((2 ^ J : ℕ) : ℝ)) = 0 := by
    apply rho_eq_zero
    have hpos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast haJ
  rw [h0, hJ, sub_zero]

/-- The `q`-sum against the indicator of `u = a q`. -/
theorem sum_q_ite (N u a : ℕ) (hu1 : 1 ≤ u) (huN : u ≤ N) (f : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 N, (if u = a * q then f q else 0) = if a ∣ u then f (u / a) else 0 := by
  classical
  by_cases ha : a ∣ u
  · obtain ⟨q₀, hq₀⟩ := ha
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; omega
      · exact h
    have hq₀1 : 1 ≤ q₀ := by
      rcases Nat.eq_zero_or_pos q₀ with h | h
      · subst h; omega
      · exact h
    have hq₀N : q₀ ≤ N := le_trans (Nat.le_mul_of_pos_left q₀ ha0) (hq₀ ▸ huN)
    have hdiv : u / a = q₀ := by rw [hq₀, Nat.mul_div_cancel_left _ ha0]
    rw [if_pos ⟨q₀, hq₀⟩, hdiv]
    rw [Finset.sum_eq_single q₀]
    · rw [if_pos hq₀]
    · intro q _ hq
      rw [if_neg]
      intro h
      apply hq
      rw [hq₀] at h
      exact (Nat.eq_of_mul_eq_mul_left ha0 h).symm
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨hq₀1, hq₀N⟩) h
  · rw [if_neg ha]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    rw [if_neg]
    intro h
    exact ha ⟨q, h⟩

/-- The per-`(m,n)` identity: summing the scales and the cofactors recovers the divisor sum. -/
theorem inner_eq (N k : ℕ) (lam : ℕ → ℝ) (J u : ℕ) (hu1 : 1 ≤ u) (huN : u ≤ N) (f : ℕ → ℂ)
    (Aset : Finset ℕ) (hAset : ∀ a, a ∈ Aset ↔ (a ∈ Finset.Icc 1 N ∧ InA N k lam a ∧ a ∣ u))
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j),
        (if u = a * q then f q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ Aset, f (u / a) := by
  classical
  set AN := (Finset.Icc 1 N).filter (InA N k lam) with hAN
  -- step 1: do the q-sum
  have h1 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j),
        (if u = a * q then f q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ AN, (if a ∣ u then f (u / a) else 0) *
        ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro j
    rw [Finset.sum_comm]
    have hq : ∀ a, ∑ q ∈ Finset.Icc 1 N,
        (if u = a * q then f q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        (if a ∣ u then f (u / a) else 0) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro a
      rw [sum_q_ite N u a hu1 huN (fun q => f q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ))]
      split_ifs <;> simp
    simp only [hq]
    -- both sums equal the sum over the intersection
    set g := fun a : ℕ => (if a ∣ u then f (u / a) else 0) *
      ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) with hg
    have hl : ∑ a ∈ AY N k lam (2 ^ j), g a = ∑ a ∈ AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun a ha hna => ?_)
      have hInA : InA N k lam a := (Finset.mem_filter.mp ha).2
      have hnot : ¬ a ≤ N := by
        intro haN
        apply hna
        refine Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, haN⟩, hInA⟩⟩
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        omega
      have hndvd : ¬ a ∣ u := fun hd => hnot (le_trans (Nat.le_of_dvd (by omega) hd) huN)
      simp [hg, hndvd]
    have hr : ∑ a ∈ AN, g a = ∑ a ∈ AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right (fun a ha hna => ?_)
      have hInA : InA N k lam a := (Finset.mem_filter.mp ha).2
      have hnot : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := by
        intro h
        exact hna (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hInA⟩, ha⟩)
      have hb : bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
        apply isBump_bump0.2.1
        have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rcases not_and_or.mp hnot with h | h
        · left
          rw [div_le_one hY]
          exact_mod_cast (Nat.lt_of_not_le h).le
        · right
          rw [le_div_iff₀ hY]
          exact_mod_cast (Nat.lt_of_not_le h).le
      simp only [hg]
      rw [hb, Complex.ofReal_zero, mul_zero]
    rw [hl, hr]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a ∈ AN, ∑ j ∈ Finset.range J, (if a ∣ u then f (u / a) else 0) *
      ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = if a ∣ u then f (u / a) else 0 := by
    intro a ha
    rw [← Finset.mul_sum]
    have hm := Finset.mem_filter.mp ha
    have hb := hA a (Finset.mem_Icc.mp hm.1).1 (Finset.mem_Icc.mp hm.1).2 hm.2
    have hs := sum_bump0_eq_one (J := J) hb.1 hb.2
    have : ∑ j ∈ Finset.range J, ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
    rw [this, mul_one]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext a
  rw [hAset a, Finset.mem_filter, Finset.mem_filter, and_assoc]

/-- Regrouping by cofactor and scale, Section 3.1 (stated for an arbitrary decidable presentation
of the divisor sets, so that it applies to the frozen `G`). -/
theorem decomp (N k : ℕ) (lam : ℕ → ℝ) (J : ℕ) (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ)
    (Aset : ℕ → Finset ℕ)
    (hAset : ∀ u a, a ∈ Aset u ↔ (a ∈ Finset.Icc 1 N ∧ InA N k lam a ∧ a ∣ u))
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, m * n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * ∑ a ∈ Aset (N - m * n), c ((N - m * n) / a) =
      ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SY N k lam bump0 I₁ I₂ α β (2 ^ j) q := by
  classical
  set F := fun (j q a m n : ℕ) =>
    (if N - m * n = a * q then c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) *
      (α m * β n) with hF
  have e1 : ∀ j q, c q * SY N k lam bump0 I₁ I₂ α β (2 ^ j) q =
      ∑ a ∈ AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [SY, Finset.mul_sum, Finset.sum_filter, hF]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m _ =>
      Finset.sum_congr rfl (fun n _ => ?_)))
    split_ifs <;> ring
  simp only [e1]
  -- move m, n outside
  have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j), F j q a m n := by
    intro j
    have : ∀ q, ∑ a ∈ AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ AY N k lam (2 ^ j), F j q a m n := by
      intro q
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
    simp only [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
  simp only [e2]
  rw [Finset.sum_comm (s := Finset.range J)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.sum_comm (s := Finset.range J)]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hlt := hmn m hm n hn
  have hin := inner_eq N k lam J (N - m * n) (by omega) (Nat.sub_le _ _) c (Aset (N - m * n))
    (hAset (N - m * n)) hA
  have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j), F j q a m n =
      (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j),
        (if N - m * n = a * q then c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)) *
        (α m * β n) := by
    simp only [Finset.sum_mul, hF]
  rw [e3, hin]
  ring

/-- Cauchy's inequality (3.2): only `q ≤ N / Y` contribute. -/
theorem cauchy_scale (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ)
    (hc : ∀ u, ‖c u‖ ≤ 1) (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, m * n < N) (Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ q ∈ Finset.Icc 1 N, c q * SY N k lam η I₁ I₂ α β Y q‖ ^ 2 ≤
      ((N : ℝ) / (Y : ℝ)) * QY N k lam η I₁ I₂ α β Y := by
  classical
  set S := fun q => SY N k lam η I₁ I₂ α β Y q with hSdef
  set T := (Finset.Icc 1 N).filter (fun q => q * Y ≤ N) with hTdef
  have hvan : ∀ q, ¬ (q * Y ≤ N) → S q = 0 := by
    intro q hq
    simp only [hSdef, SY]
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero ?_))
    intro n hn
    exfalso
    rw [Finset.mem_filter] at hn
    have haY : Y ≤ a := by
      simp only [AY, Finset.mem_filter, Finset.mem_Icc] at ha
      exact ha.1.1
    have h1 : a * q ≤ N := by rw [← hn.2]; exact Nat.sub_le _ _
    have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
    exact hq (le_trans h2 h1)
  have hsplit : ∑ q ∈ Finset.Icc 1 N, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QY N k lam η I₁ I₂ α β Y = ∑ q ∈ Finset.Icc 1 N, ‖S q‖ ^ 2 := rfl
  have hTsub : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hcard : (T.card : ℝ) ≤ (N : ℝ) / (Y : ℝ) := by
    have hT' : T ⊆ Finset.Icc 1 (N / Y) := by
      intro q hq
      rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq
      rw [Finset.mem_Icc]
      exact ⟨hq.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr hq.2⟩
    have h1 := Finset.card_le_card hT'
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : ((N / Y : ℕ) : ℝ) ≤ (N : ℝ) / (Y : ℝ) := Nat.cast_div_le
    exact le_trans (by exact_mod_cast h1) h2
  have hnorm : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖S q‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q _ => ?_))
    rw [norm_mul]
    have := hc q
    have h0 := norm_nonneg (S q)
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun q => ‖S q‖)
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ ∑ q ∈ Finset.Icc 1 N, ‖S q‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)
  rw [hsplit, hQ]
  have hsum0 : 0 ≤ ∑ q ∈ T, ‖S q‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ‖∑ q ∈ T, c q * S q‖ ^ 2 ≤ (∑ q ∈ T, ‖S q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (T.card : ℝ) * ∑ q ∈ T, ‖S q‖ ^ 2 := hcs
    _ ≤ ((N : ℝ) / (Y : ℝ)) * ∑ q ∈ Finset.Icc 1 N, ‖S q‖ ^ 2 :=
        mul_le_mul hcard hsub hsum0 (by positivity)

theorem SY_empty (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ)
    (h : ¬ (AY N k lam Y).Nonempty) : SY N k lam η I₁ I₂ α β Y q = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [SY, h]

theorem log_ge_three {N : ℕ} (hN : 100 ≤ N) : 3 ≤ Real.log (N : ℝ) := by
  have h100 : (100 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 3 < 27 := by
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith [pow_lt_pow_left₀ he h0 (by norm_num : (3 : ℕ) ≠ 0)]
  linarith

theorem natLog_le {N : ℕ} (hN : 1 ≤ N) : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 : ((Nat.log 2 N : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at this
  have h4 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The assembly: Theorem 2.6 from the blocks. -/
theorem thm26_of_blocks (h33 : Prop33Stmt) (h34 : Prop34Stmt) (hV : VLowerStmt) :
    Thm26Stmt := by
  intro hZF θ₂ ζ ι ϱ hθ₂ hθ₂' hζ hζ' hι hϱ hϱ' C A hC hA
  set E : ℝ := 2 * A + 4 with hEdef
  have hE : 0 < E := by linarith
  obtain ⟨A₀, hA₀, k₀, hk₀, h34a⟩ := h34 θ₂ ζ ι ϱ hθ₂ hθ₂' hζ hζ' hι hϱ hϱ' C E hC hE bump0 cutoff0
    isBump_bump0 isCutoff_cutoff0
  obtain ⟨A₁, hA₁, h33a⟩ := h33 θ₂ ζ hθ₂ hθ₂' hζ hζ' C E A₀ hC hE hA₀ bump0 cutoff0
    isBump_bump0 isCutoff_cutoff0
  refine ⟨A₀, A₁, hA₀, hA₁, k₀, hk₀, ?_⟩
  intro k hk
  obtain ⟨B₁, h34b⟩ := h34a k hk
  set B₀ : ℝ := max (max 2 (A₁ + 2)) B₁ with hB₀def
  have hB₀2 : 2 ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB₀A : A₁ + 2 ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB₀B : B₁ ≤ B₀ := le_max_right _ _
  refine ⟨B₀, hB₀2, ?_⟩
  intro δ ηc hδ hδ' hη hη'
  obtain ⟨C3, hC3, N3, h33c⟩ := h33a k (le_trans hk₀ hk) B₀ hB₀2 hB₀A δ ηc hδ hδ' hη hη'
  obtain ⟨C4, hC4, N4, h34c⟩ := h34b B₀ hB₀2 hB₀B δ ηc hδ hδ' hη hη'
  obtain ⟨NV, hVN⟩ := hV hZF θ₂ hθ₂ hθ₂'
  refine ⟨2 ^ k * Real.sqrt (C3 + C4) + 1, by positivity, max (max N3 N4) (max NV 100), ?_⟩
  intro N _ hN L z lam hlam1 hlamk hlamsep P inA V G M₁ M₂ hM₁ hM₂ hX1 hX2 a b haM hbM c₂ d₂
    hcM hdM hc α β hα hβ hαs hβs hd hP c hcb
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNV : NV ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN100 : 100 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hL3 : 3 ≤ L := log_ge_three hN100
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by have : (100 : ℝ) ≤ N := by exact_mod_cast hN100
                                 linarith
  have hfam : Family N k lam B₀ θ₂ := ⟨hlam1, hlamk, hlamsep⟩
  have hran : Ranges N δ ηc M₁ M₂ a b c₂ d₂ := ⟨hM₁, hM₂, hX1, hX2, haM, hbM, hcM, hdM, hc⟩
  have hco : Coeffs N C ζ a b c₂ d₂ α β := ⟨hα, hβ, hαs, hβs⟩
  have hmn : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, m * n < N := by
    intro m hm n hn
    have h1 := hc m hm n hn
    have h2 : ((m * n : ℕ) : ℝ) < N := by push_cast; nlinarith
    exact_mod_cast h2
  -- V ≥ 2^{-k}
  have hloglog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hfam2 : Family N k lam 2 θ₂ := ⟨le_trans (by nlinarith) hlam1, hlamk, hlamsep⟩
  have hVi := hVN N hNV k lam hfam2
  have hVlow : ((1 : ℝ) / 2) ^ k ≤ V := by
    have : ∏ _i : Fin k, ((1 : ℝ) / 2) ≤ V :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => by have := hVi i; exact this)
    simpa using this
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVlow
  have hinvV : ‖(1 / (V : ℂ))‖ ≤ 2 ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le]
    rw [div_le_iff₀ hVpos]
    have : (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
  -- the decomposition
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = Nat.log 2 N + 1 := ⟨_, rfl⟩
  have hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a ha1 haN hInA
    refine ⟨?_, le_trans haN (hJdef ▸ (Nat.lt_pow_succ_log_self (by norm_num) N).le)⟩
    by_contra h2
    have ha : a = 1 := by omega
    have hk1 : 1 ≤ k := le_trans hk₀ hk
    have := hInA.2.1
    rw [ha, Nat.primeFactors_one, Finset.card_empty] at this
    omega
  have hdec := decomp N k lam J (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c
    (fun u => (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ u))
    (fun u a => by simp only [Finset.mem_filter]; rfl) hmn hA
  have hsum : (∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, α m * β n * G c (N - m * n)) =
      (1 / (V : ℂ)) * ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) q := by
    rw [← hdec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [G]
    ring
  -- per-scale bound
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Real.sqrt (C3 + C4) * N * L ^ (-(A + 2)) := ⟨_, rfl⟩
  have hLE : L ^ (-E) = (L ^ (-(A + 2))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; rw [hEdef]; push_cast; ring
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 N,
      c q * SY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤ K := by
    intro j _
    have hK0 : 0 ≤ K := by rw [hKdef]; positivity
    by_cases hne : (AY N k lam (2 ^ j)).Nonempty
    · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hQ3 := h33c N hN3 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hd hP (2 ^ j) hY1 hne
      have hQ4 := h34c N hN4 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco (2 ^ j) hY1 hne
      set Q := QY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
      set Qm := QmajY N k lam bump0 cutoff0 A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
      have hQle : Q ≤ (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by
        have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact le_abs_self Q
        have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
          have := norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
          simpa using this
        have : (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) =
          C4 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) +
          C3 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by ring
        rw [this]; linarith
      have hC := cauchy_scale N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c hcb hmn
        (2 ^ j) hY1
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsq : ‖∑ q ∈ Finset.Icc 1 N,
          c q * SY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ^ 2 ≤ K ^ 2 := by
        refine le_trans hC ?_
        have hX : (M₁ : ℝ) * (M₂ : ℝ) ≤ N := hX2
        have hLp : 0 ≤ L ^ (-E) := by positivity
        have hCC : 0 ≤ C3 + C4 := by linarith
        calc ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * Q
            ≤ ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              ((C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E)) :=
              mul_le_mul_of_nonneg_left hQle (by positivity)
          _ = (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * N * L ^ (-E) := by field_simp
          _ ≤ (C3 + C4) * N * N * L ^ (-E) := by
              have := mul_le_mul_of_nonneg_left hX hCC
              have := mul_le_mul_of_nonneg_right this hNpos.le
              exact mul_le_mul_of_nonneg_right (by linarith) hLp
          _ = K ^ 2 := by
              rw [hKdef, hLE, mul_pow, mul_pow, Real.sq_sqrt hCC]; ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hK0 two_ne_zero).mp hsq
    · have : ∀ q, SY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) q = 0 :=
        fun q => SY_empty _ _ _ _ _ _ _ _ _ _ hne
      simp [this, hK0]
  -- total
  have hJL : (J : ℝ) ≤ L ^ (2 : ℝ) := by
    have h1 := natLog_le (N := N) (by omega)
    rw [hJdef]; push_cast
    rw [Real.rpow_two]
    have h3L : 3 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL3 hL0.le
    linarith
  rw [hsum]
  calc ‖(1 / (V : ℂ)) * ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖
      ≤ 2 ^ k * (J * K) := by
        have hS : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
            c q * SY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤ J * K := by
          refine le_trans (norm_sum_le _ _) ?_
          calc ∑ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 N,
                c q * SY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖
              ≤ ∑ _j ∈ Finset.range J, K := Finset.sum_le_sum hT
            _ = J * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [norm_mul]
        have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
        exact mul_le_mul hinvV hS (norm_nonneg _) h2k
    _ ≤ 2 ^ k * (L ^ (2 : ℝ) * K) := by
        have hK0 : 0 ≤ K := by rw [hKdef]; positivity
        gcongr
    _ = 2 ^ k * Real.sqrt (C3 + C4) * N * L ^ (-A) := by
        rw [hKdef]
        have : L ^ (2 : ℝ) * L ^ (-(A + 2)) = L ^ (-A) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        calc 2 ^ k * (L ^ (2 : ℝ) * (Real.sqrt (C3 + C4) * N * L ^ (-(A + 2))))
            = 2 ^ k * Real.sqrt (C3 + C4) * N * (L ^ (2 : ℝ) * L ^ (-(A + 2))) := by ring
          _ = _ := by rw [this]
    _ ≤ (2 ^ k * Real.sqrt (C3 + C4) + 1) * N * L ^ (-A) := by
        have : 0 ≤ (N : ℝ) * L ^ (-A) := by positivity
        nlinarith

end KcThm26

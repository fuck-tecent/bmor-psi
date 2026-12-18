import Conjectures.TriangleLogSaving.SZ5.Helpers

open MeasureTheory Finset Real Set Filter
open scoped BigOperators

namespace TriangleLogSavingSZ5

private lemma two_mul_h_mul_LF_eq {N h : ℕ} (hh : 1 ≤ h) (h2h : 2 * h ≤ N) :
    2 * (h : ℝ) * LF N h = ∑ u ∈ Finset.Icc 2 N, Dplus (u - 1) h * Dplus (N + 1 - u) h := by
  have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  -- Express LHS as double sum over n, m ∈ Icc 1 N
  have hLHS : 2 * (h : ℝ) * LF N h =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        if n + m ≤ N ∧ N + 1 - (n + m) ≤ 2 * h then
          (min (N + 1 - (n + m)) (2 * h - (N + 1 - (n + m))) : ℝ) * (zF n * zF m)
        else 0 := by
    unfold LF RF
    rw [Finset.mul_sum]
    have hcancel : ∀ t ∈ Finset.Icc 1 (2 * h),
        2 * (h : ℝ) * ((min t (2 * h - t) : ℝ) / (2 * (h : ℝ)) *
          ∑ n ∈ Finset.Ico 1 (N + 1 - t), zF n * zF (N + 1 - t - n)) =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          if n + m + t = N + 1 then (min t (2 * h - t) : ℝ) * (zF n * zF m) else 0 := by
      intro t ht
      simp only [Finset.mem_Icc] at ht
      rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hh_ne), Finset.mul_sum]
      have hinner : ∀ n ∈ Finset.Icc 1 N,
          ∑ m ∈ Finset.Icc 1 N, (if n + m + t = N + 1 then (min t (2 * h - t) : ℝ) * (zF n * zF m) else 0) =
          if n ∈ Finset.Ico 1 (N + 1 - t) then
            (min t (2 * h - t) : ℝ) * (zF n * zF (N + 1 - t - n)) else 0 := by
        intro n hn
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢
        by_cases hlt : n < N + 1 - t
        · simp only [hn.1, hlt, and_self, ↓reduceIte]
          have hmem : N + 1 - t - n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [Finset.sum_eq_single (N + 1 - t - n)]
          · simp only [show n + (N + 1 - t - n) + t = N + 1 by omega, ↓reduceIte]
          · intro m hm hne; simp only [show ¬ (n + m + t = N + 1) by omega, ↓reduceIte]
          · intro hnot; exact absurd hmem hnot
        · simp only [show ¬ (1 ≤ n ∧ n < N + 1 - t) by omega, ↓reduceIte]
          apply Finset.sum_eq_zero; intro m hm
          simp only [Finset.mem_Icc] at hm
          simp only [show ¬ (n + m + t = N + 1) by omega, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [Finset.sum_congr rfl hcancel, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_Icc] at hn hm
    by_cases hcond : n + m ≤ N ∧ N + 1 - (n + m) ≤ 2 * h
    · simp only [hcond, and_self, ↓reduceIte]
      have htmem : N + 1 - (n + m) ∈ Finset.Icc 1 (2 * h) := Finset.mem_Icc.mpr ⟨by omega, hcond.2⟩
      rw [Finset.sum_eq_single (N + 1 - (n + m))]
      · simp only [show n + m + (N + 1 - (n + m)) = N + 1 by omega, ↓reduceIte]
        have hcast : ((N + 1 - (n + m) : ℕ) : ℝ) = (N : ℝ) + 1 - ((n : ℝ) + (m : ℝ)) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
      · intro t ht hne; simp only [show ¬ (n + m + t = N + 1) by omega, ↓reduceIte]
      · intro hnot; exact absurd htmem hnot
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero; intro t ht
      simp only [Finset.mem_Icc] at ht
      simp only [show ¬ (n + m + t = N + 1) by omega, ↓reduceIte]
  -- Express RHS as double sum over n, m ∈ Icc 1 N
  have hRHS : ∑ u ∈ Finset.Icc 2 N, Dplus (u - 1) h * Dplus (N + 1 - u) h =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (((Finset.Icc 2 N).filter (fun u =>
          max 1 (u - h) ≤ n ∧ n ≤ u - 1 ∧
          max 1 (N + 2 - u - h) ≤ m ∧ m ≤ N + 1 - u)).card : ℝ) * (zF n * zF m) := by
    have hstep : ∀ u ∈ Finset.Icc 2 N,
        Dplus (u - 1) h * Dplus (N + 1 - u) h =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          if max 1 (u - h) ≤ n ∧ n ≤ u - 1 ∧
             max 1 (N + 2 - u - h) ≤ m ∧ m ≤ N + 1 - u
          then zF n * zF m else 0 := by
      intro u hu
      simp only [Finset.mem_Icc] at hu
      unfold Dplus
      have hsub1 : Finset.Icc (max 1 (u - 1 + 1 - h)) (u - 1) ⊆ Finset.Icc 1 N := by
        intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      have hsub2 : Finset.Icc (max 1 (N + 1 - u + 1 - h)) (N + 1 - u) ⊆ Finset.Icc 1 N := by
        intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      have ha : ∑ n ∈ Finset.Icc (max 1 (u - 1 + 1 - h)) (u - 1), zF n =
          ∑ n ∈ Finset.Icc 1 N, if max 1 (u - h) ≤ n ∧ n ≤ u - 1 then zF n else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hb : ∑ m ∈ Finset.Icc (max 1 (N + 1 - u + 1 - h)) (N + 1 - u), zF m =
          ∑ m ∈ Finset.Icc 1 N, if max 1 (N + 2 - u - h) ≤ m ∧ m ≤ N + 1 - u then zF m else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [ha, hb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases p1 : max 1 (u - h) ≤ n ∧ n ≤ u - 1
      · by_cases p2 : max 1 (N + 2 - u - h) ≤ m ∧ m ≤ N + 1 - u
        · simp only [p1, p2, and_self, ↓reduceIte]
        · simp only [p1, p2, and_false, ↓reduceIte, mul_zero]
      · have hp1' : ¬(max 1 (u - h) ≤ n ∧ n ≤ u - 1 ∧ max 1 (N + 2 - u - h) ≤ m ∧ m ≤ N + 1 - u) :=
          fun ⟨h1, h2, _⟩ => p1 ⟨h1, h2⟩
        simp only [p1, hp1', ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_Icc] at hn hm
  by_cases hcond : n + m ≤ N ∧ N + 1 - (n + m) ≤ 2 * h
  · simp only [hcond, and_self, ↓reduceIte]
    congr 1
    have hset : (Finset.Icc 2 N).filter (fun u =>
        max 1 (u - h) ≤ n ∧ n ≤ u - 1 ∧
        max 1 (N + 2 - u - h) ≤ m ∧ m ≤ N + 1 - u) =
        Finset.Icc (max (n + 1) (N + 2 - m - h)) (min (n + h) (N + 1 - m)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Nat.card_Icc]
    have hcast1 : (N : ℝ) + 1 - ((n : ℝ) + (m : ℝ)) = ((N + 1 - (n + m) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast2 : 2 * (h : ℝ) - ((N + 1 - (n + m) : ℕ) : ℝ) = ((2 * h - (N + 1 - (n + m)) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hcond.2]; push_cast; ring
    rw [hcast1, hcast2, ← Nat.cast_min]
    exact_mod_cast (show min (N + 1 - (n + m)) (2 * h - (N + 1 - (n + m))) =
      min (n + h) (N + 1 - m) + 1 - max (n + 1) (N + 2 - m - h) by omega)
  · simp only [hcond, ↓reduceIte]
    have hemp : (Finset.Icc 2 N).filter (fun u =>
        max 1 (u - h) ≤ n ∧ n ≤ u - 1 ∧
        max 1 (N + 2 - u - h) ≤ m ∧ m ≤ N + 1 - u) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]

private lemma abs_LF_le_sum_Dplus_sq {N h : ℕ} (hh : 1 ≤ h) (h2h : 2 * h ≤ N) :
    2 * (h : ℝ) * |LF N h| ≤ ∑ M ∈ Finset.Icc 1 (N - 1), (Dplus M h) ^ 2 := by
  have h1 : 2 * (h : ℝ) * |LF N h| = |2 * (h : ℝ) * LF N h| := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * (h : ℝ) by positivity)]
  rw [h1, two_mul_h_mul_LF_eq hh h2h]
  calc |∑ u ∈ Finset.Icc 2 N, Dplus (u - 1) h * Dplus (N + 1 - u) h|
      ≤ ∑ u ∈ Finset.Icc 2 N, |Dplus (u - 1) h * Dplus (N + 1 - u) h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Finset.Icc 2 N, ((Dplus (u - 1) h) ^ 2 / 2 + (Dplus (N + 1 - u) h) ^ 2 / 2) := by
        apply Finset.sum_le_sum; intro u _
        rw [abs_mul]
        nlinarith [sq_nonneg (|Dplus (u - 1) h| - |Dplus (N + 1 - u) h|),
          sq_abs (Dplus (u - 1) h), sq_abs (Dplus (N + 1 - u) h)]
    _ = (∑ u ∈ Finset.Icc 2 N, (Dplus (u - 1) h) ^ 2) / 2 +
        (∑ u ∈ Finset.Icc 2 N, (Dplus (N + 1 - u) h) ^ 2) / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ = ∑ M ∈ Finset.Icc 1 (N - 1), (Dplus M h) ^ 2 := by
        have hbij1 : ∑ u ∈ Finset.Icc 2 N, (Dplus (u - 1) h) ^ 2 =
            ∑ M ∈ Finset.Icc 1 (N - 1), (Dplus M h) ^ 2 := by
          apply Finset.sum_bij (fun u _ => u - 1)
          · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
          · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
          · intro M hM; simp only [Finset.mem_Icc] at hM
            exact ⟨M + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have hbij2 : ∑ u ∈ Finset.Icc 2 N, (Dplus (N + 1 - u) h) ^ 2 =
            ∑ M ∈ Finset.Icc 1 (N - 1), (Dplus M h) ^ 2 := by
          apply Finset.sum_bij (fun u _ => N + 1 - u)
          · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
          · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
          · intro M hM; simp only [Finset.mem_Icc] at hM
            exact ⟨N + 1 - M, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hbij1, hbij2]; ring

private lemma measurable_ψF : Measurable ψF := by
  change Measurable ((fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) ∘ Nat.floor)
  exact (measurable_of_countable _).comp Nat.measurable_floor

private lemma sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma sum_biUnion_le_aux {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdj : Disjoint (t a) (s.biUnion t \ t a) := Finset.disjoint_sdiff
      rw [hun, Finset.sum_union hdj]
      have hsub : ∑ b ∈ s.biUnion t \ t a, f b ≤ ∑ b ∈ s.biUnion t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun b _ _ => hf b
      linarith

private lemma JF_eq_sum_Dint_sq (X h : ℕ) :
    JF (X : ℝ) (h : ℝ) = ∑ k ∈ Finset.Ico X (2 * X), (Dint k h) ^ 2 := by
  unfold JF
  have hunit : ∀ k : ℕ, (∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), (ψF (x + (h : ℝ)) - ψF x - (h : ℝ)) ^ 2) =
      (Dint k h) ^ 2 := by
    intro k
    have hconst : ∀ x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1),
        (ψF (x + (h : ℝ)) - ψF x - (h : ℝ)) ^ 2 = (Dint k h) ^ 2 := by
      intro x hx
      have hfl : ⌊x⌋₊ = k := Nat.floor_eq_iff (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]) |>.mpr hx
      have hflh : ⌊x + (h : ℝ)⌋₊ = k + h := by
        rw [Nat.floor_add_natCast (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]), hfl]
      congr 1
      unfold ψF Dint zF
      rw [hfl, hflh, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hcard : (k + h + 1 - (k + 1) : ℕ) = h := by omega
      rw [hcard]
      have hsplit : Finset.Icc 1 (k + h) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (k + h) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (k + h)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      ring
    rw [setIntegral_congr_fun measurableSet_Ico hconst, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ico]
    have : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
    rw [this, ENNReal.toReal_ofReal zero_le_one, one_mul]
  -- Now split Icc X (2*X) =ᵐ Ico X (2*X) = ⋃_{k ∈ Ico X (2*X)} Ico k (k+1)
  have hae : Set.Icc (X : ℝ) (2 * (X : ℝ)) =ᵐ[volume] Set.Ico (X : ℝ) (2 * (X : ℝ)) :=
    Ico_ae_eq_Icc.symm
  rw [setIntegral_congr_set hae]
  have hind : ∀ n : ℕ,
      (∫ x in Set.Ico (X : ℝ) ((X + n : ℕ) : ℝ), (ψF (x + (h : ℝ)) - ψF x - (h : ℝ)) ^ 2) =
      ∑ k ∈ Finset.Ico X (X + n), (Dint k h) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hdisj : Disjoint (Set.Ico (X : ℝ) ((X + n : ℕ) : ℝ))
            (Set.Ico ((X + n : ℕ) : ℝ) ((X + (n + 1) : ℕ) : ℝ)) := by
          rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
        have hunion : Set.Ico (X : ℝ) ((X + n : ℕ) : ℝ) ∪
            Set.Ico ((X + n : ℕ) : ℝ) ((X + (n + 1) : ℕ) : ℝ) =
            Set.Ico (X : ℝ) ((X + (n + 1) : ℕ) : ℝ) := by
          apply Set.Ico_union_Ico_eq_Ico
          · exact_mod_cast Nat.le_add_right X n
          · exact_mod_cast Nat.le_succ (X + n)
        have hint_all : ∀ a b : ℕ, IntegrableOn (fun x => (ψF (x + (h : ℝ)) - ψF x - (h : ℝ)) ^ 2)
            (Set.Ico (a : ℝ) (b : ℝ)) := by
          intro a b
          have hmeas : Measurable (fun x : ℝ => (ψF (x + (h : ℝ)) - ψF x - (h : ℝ)) ^ 2) :=
            (((measurable_ψF.comp (measurable_id.add_const _)).sub measurable_ψF).sub measurable_const).pow_const 2
          have hfin : volume (Set.Ico (a : ℝ) (b : ℝ)) ≠ ⊤ := by
            rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
          refine (integrableOn_const (C := (6 * ((b + h : ℕ) : ℝ) + (h : ℝ)) ^ 2) hfin).mono'
            hmeas.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
          have h2 : 0 ≤ ψF (x + (h : ℝ)) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
          have hle1 : ψF x ≤ 6 * ((b + h : ℕ) : ℝ) := by
            refine (sum_vonMangoldt_le ⌊x⌋₊).trans ?_
            have : (⌊x⌋₊ : ℝ) ≤ (b : ℝ) := (Nat.floor_le (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) a])).trans hx.2.le
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) h]
          have hle2 : ψF (x + (h : ℝ)) ≤ 6 * ((b + h : ℕ) : ℝ) := by
            refine (sum_vonMangoldt_le ⌊x + (h : ℝ)⌋₊).trans ?_
            have : (⌊x + (h : ℝ)⌋₊ : ℝ) ≤ (b : ℝ) + (h : ℝ) :=
              (Nat.floor_le (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) h])).trans (by linarith [hx.2])
            push_cast; linarith
          have habs : |ψF (x + (h : ℝ)) - ψF x - (h : ℝ)| ≤ 6 * ((b + h : ℕ) : ℝ) + (h : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          nlinarith [sq_abs (ψF (x + (h : ℝ)) - ψF x - (h : ℝ)), abs_nonneg (ψF (x + (h : ℝ)) - ψF x - (h : ℝ))]
        rw [← hunion, setIntegral_union hdisj measurableSet_Ico (hint_all X (X + n)) (hint_all (X + n) (X + (n + 1))),
          ih]
        have hIco : Finset.Ico X (X + (n + 1)) = insert (X + n) (Finset.Ico X (X + n)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), add_comm]
        congr 1
        have hcast : ((X + (n + 1) : ℕ) : ℝ) = ((X + n : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        exact hunit (X + n)
  have h2X : ((X + X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  have h2Xn : X + X = 2 * X := by omega
  have h := hind X
  rw [h2X, h2Xn] at h
  exact h

/-! ### Trivial upper bound on `VF`, dyadic `L²` induction on `ψF x - x`, and bulk `VF` sum -/

private lemma VF_le_triv {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) :
    VF X H ≤ 4 * H * X * (Real.log (2 * X)) ^ 2 := by
  unfold VF
  dsimp only
  set l := Real.log (2 * X)
  have hl1 : 1 ≤ l := by
    have h4 : Real.log 4 ≤ l := Real.log_le_log (by norm_num) (by linarith)
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [half_le_log_two]
  have hsum_le : ∑ m ∈ idxF (2 * X), (l / (m : ℝ)) ^ 2 *
      min 1 (min (Real.sqrt (X / H / (loF X m / 4))) (2 * hiF (2 * X) m / (X / H))) ≤ l ^ 2 := by
    calc ∑ m ∈ idxF (2 * X), (l / (m : ℝ)) ^ 2 *
          min 1 (min (Real.sqrt (X / H / (loF X m / 4))) (2 * hiF (2 * X) m / (X / H)))
        ≤ ∑ m ∈ idxF (2 * X), l ^ 2 * ((1 : ℝ) / (m : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro m _
          have h1 : min 1 (min (Real.sqrt (X / H / (loF X m / 4))) (2 * hiF (2 * X) m / (X / H))) ≤ 1 :=
            min_le_left _ _
          have h2 : (l / (m : ℝ)) ^ 2 * 1 = l ^ 2 * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
          nlinarith [sq_nonneg (l / (m : ℝ))]
      _ = l ^ 2 * ∑ m ∈ idxF (2 * X), (1 : ℝ) / (m : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ l ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_one _) (sq_nonneg l)
      _ = l ^ 2 := mul_one _
  have hmin1 : l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) ≤ l ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg l) (min_le_left _ _)
  have hl_le : l ≤ l ^ 2 := by nlinarith
  have hHX : 0 ≤ H * X := by positivity
  nlinarith

private lemma boundary_psi_sq_bound {C0 : ℝ} (hC0 : 0 < C0)
    (hJ : ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X → JF X H ≤ C0 * VF X H) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ,
      (∫ x in Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (ψF x - x) ^ 2) ≤
        M * (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 := by
  have hint_psi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntegrableOn (fun x : ℝ => (ψF x - x) ^ 2) (Set.Icc a b) := by
    intro a b ha hab
    have hψm : Measurable ψF := measurable_ψF
    have hfin : volume (Set.Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
    refine (integrableOn_const (C := (7 * b + 1) ^ 2) hfin).mono'
      ((hψm.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h2 : ψF x ≤ 6 * b := by
      refine (sum_vonMangoldt_le ⌊x⌋₊).trans ?_
      have : (⌊x⌋₊ : ℝ) ≤ b := (Nat.floor_le (by linarith [hx.1])).trans hx.2
      linarith
    have habs : |ψF x - x| ≤ 7 * b + 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    nlinarith [sq_abs (ψF x - x), abs_nonneg (ψF x - x)]
  have hint_diff : ∀ a b H : ℝ, 0 ≤ a → a ≤ b → 0 ≤ H →
      IntegrableOn (fun x : ℝ => (ψF (x + H) - ψF x - H) ^ 2) (Set.Icc a b) := by
    intro a b H ha hab hH
    have hψm : Measurable ψF := measurable_ψF
    have hfin : volume (Set.Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
    refine (integrableOn_const (C := (6 * (b + H) + H + 1) ^ 2) hfin).mono'
      ((((hψm.comp (measurable_id.add_const H)).sub hψm).sub measurable_const).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ ψF (x + H) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hle1 : ψF x ≤ 6 * (b + H) := by
      refine (sum_vonMangoldt_le ⌊x⌋₊).trans ?_
      have : (⌊x⌋₊ : ℝ) ≤ b + H := (Nat.floor_le (by linarith [hx.1])).trans (by linarith [hx.2])
      linarith
    have hle2 : ψF (x + H) ≤ 6 * (b + H) := by
      refine (sum_vonMangoldt_le ⌊x + H⌋₊).trans ?_
      have : (⌊x + H⌋₊ : ℝ) ≤ b + H := (Nat.floor_le (by linarith [hx.1])).trans (by linarith [hx.2])
      linarith
    have habs : |ψF (x + H) - ψF x - H| ≤ 6 * (b + H) + H + 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs (ψF (x + H) - ψF x - H), abs_nonneg (ψF (x + H) - ψF x - H)]
  -- Base bounds for k = 0 and k = 1: trivially ≤ 1000
  have hbase : ∀ k : ℕ, k ≤ 1 →
      (∫ x in Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (ψF x - x) ^ 2) ≤ 2000 := by
    intro k hk
    have hle4 : (2 : ℝ) ^ (k + 1) ≤ 4 := by
      have : k + 1 ≤ 2 := by omega
      exact (pow_le_pow_right₀ (by norm_num) this).trans (by norm_num)
    have h1 : (∫ x in Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (ψF x - x) ^ 2) ≤
        ∫ _x in Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (25 : ℝ) ^ 2 := by
      refine setIntegral_mono_on (hint_psi _ _ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)) measurableSet_Icc fun x hx => ?_
      have hnn : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hψ4 : ψF x ≤ 24 := by
        refine (sum_vonMangoldt_le ⌊x⌋₊).trans ?_
        have : (⌊x⌋₊ : ℝ) ≤ 4 := (Nat.floor_le (by linarith [hx.1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k])).trans (hx.2.trans hle4)
        linarith
      have habs : |ψF x - x| ≤ 25 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      nlinarith [sq_abs (ψF x - x), abs_nonneg (ψF x - x)]
    have hsub_nn : 0 ≤ (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal hsub_nn] at h1
    have hlen : (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k ≤ 3 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    nlinarith
  set M : ℝ := 2000 + 250 * C0
  refine ⟨M, by positivity, fun k => ?_⟩
  induction k with
  | zero =>
      have := hbase 0 (by omega)
      simp only [pow_zero, Nat.cast_zero, zero_add, one_pow, mul_one] at this ⊢
      dsimp only [M]; linarith
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have := hbase 1 (by omega)
        have hM4 : 2000 ≤ M * (4 : ℝ) ^ 1 * ((1 : ℝ) + 1) ^ 2 := by dsimp only [M]; nlinarith
        push_cast; linarith
      · have hk1 : 1 ≤ k := by omega
        set Y : ℝ := (2 : ℝ) ^ (k + 1)
        set Z : ℝ := (2 : ℝ) ^ k
        have hZ2 : 2 ≤ Z := by
          dsimp only [Z]
          exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1)
        have hY_eq : Y = 2 * Z := by dsimp only [Y, Z]; rw [pow_succ]; ring
        have h2Y_eq : (2 : ℝ) ^ (k + 1 + 1) = 4 * Z := by rw [pow_succ, pow_succ]; dsimp only [Z]; ring
        -- Split [2Z, 4Z] = [2Z, 3Z] ∪ [3Z, 4Z] (ae disjoint)
        have hsplit : (∫ x in Set.Icc Y (2 * Y), (ψF x - x) ^ 2) =
            (∫ x in Set.Icc (2 * Z) (3 * Z), (ψF x - x) ^ 2) +
            (∫ x in Set.Icc (3 * Z) (4 * Z), (ψF x - x) ^ 2) := by
          rw [hY_eq, show 2 * (2 * Z) = 4 * Z by ring]
          have h1 : Set.Icc (2 * Z) (4 * Z) =ᵐ[volume] Set.Ico (2 * Z) (4 * Z) := Ico_ae_eq_Icc.symm
          have h2 : Set.Icc (2 * Z) (3 * Z) =ᵐ[volume] Set.Ico (2 * Z) (3 * Z) := Ico_ae_eq_Icc.symm
          have h3 : Set.Icc (3 * Z) (4 * Z) =ᵐ[volume] Set.Ico (3 * Z) (4 * Z) := Ico_ae_eq_Icc.symm
          rw [setIntegral_congr_set h1, setIntegral_congr_set h2, setIntegral_congr_set h3]
          have hunion : Set.Ico (2 * Z) (3 * Z) ∪ Set.Ico (3 * Z) (4 * Z) = Set.Ico (2 * Z) (4 * Z) :=
            Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)
          have hdisj : Disjoint (Set.Ico (2 * Z) (3 * Z)) (Set.Ico (3 * Z) (4 * Z)) := by
            rw [Set.disjoint_left]; intro x ha hb; linarith [ha.2, hb.1]
          rw [← hunion, setIntegral_union hdisj measurableSet_Ico
            ((hint_psi (2 * Z) (3 * Z) (by linarith) (by linarith)).mono_set Set.Ico_subset_Icc_self)
            ((hint_psi (3 * Z) (4 * Z) (by linarith) (by linarith)).mono_set Set.Ico_subset_Icc_self)]
        -- Helper: shift integral over Icc by c
        have hshift_Icc : ∀ (f : ℝ → ℝ) (a b c : ℝ),
            (∫ x in Set.Icc (a + c) (b + c), f x) = ∫ y in Set.Icc a b, f (y + c) := by
          intro f a b c
          rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
          rw [← MeasureTheory.integral_add_right_eq_self (μ := volume)
            (Set.indicator (Set.Icc (a + c) (b + c)) f) c]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : y ∈ Set.Icc a b
          · have hyc : y + c ∈ Set.Icc (a + c) (b + c) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
            rw [Set.indicator_of_mem hyc, Set.indicator_of_mem hy]
          · have hyc : y + c ∉ Set.Icc (a + c) (b + c) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_notMem hyc, Set.indicator_of_notMem hy]
        -- First half: shift x = y + Z, y ∈ [Z, 2Z]
        have hhalf1 : (∫ x in Set.Icc (2 * Z) (3 * Z), (ψF x - x) ^ 2) ≤
            (3 / 2 : ℝ) * (∫ y in Set.Icc Z (2 * Z), (ψF y - y) ^ 2) + 3 * JF Z Z := by
          have hsh : (∫ x in Set.Icc (2 * Z) (3 * Z), (ψF x - x) ^ 2) =
              ∫ y in Set.Icc Z (2 * Z), (ψF (y + Z) - (y + Z)) ^ 2 := by
            have h1 : 2 * Z = Z + Z := by ring
            have h2 : 3 * Z = 2 * Z + Z := by ring
            conv_lhs => rw [h1, h2]
            exact hshift_Icc (fun x => (ψF x - x) ^ 2) Z (2 * Z) Z
          rw [hsh]
          unfold JF
          have hint_a := hint_psi Z (2 * Z) (by linarith) (by linarith)
          have hint_b := hint_diff Z (2 * Z) Z (by linarith) (by linarith) (by linarith)
          have hint_lhs : IntegrableOn (fun y => (ψF (y + Z) - (y + Z)) ^ 2) (Set.Icc Z (2 * Z)) := by
            refine ((hint_a.const_mul (3 / 2 : ℝ)).add (hint_b.const_mul 3)).mono' ?_ ?_
            · have hψm : Measurable ψF := measurable_ψF
              exact (((hψm.comp (measurable_id.add_const Z)).sub (measurable_id.add_const Z)).pow_const 2).aestronglyMeasurable
            · filter_upwards with y
              dsimp only [Pi.add_apply]
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              set a := ψF y - y
              set b := ψF (y + Z) - ψF y - Z
              have hEq : ψF (y + Z) - (y + Z) = a + b := by dsimp only [a, b]; ring
              rw [hEq]
              nlinarith [sq_nonneg (a - 2 * b)]
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint_a.const_mul _) (hint_b.const_mul _)]
          refine setIntegral_mono_on hint_lhs ((hint_a.const_mul _).add (hint_b.const_mul _)) measurableSet_Icc fun y _ => ?_
          set a := ψF y - y
          set b := ψF (y + Z) - ψF y - Z
          have hEq : ψF (y + Z) - (y + Z) = a + b := by dsimp only [a, b]; ring
          rw [hEq]
          nlinarith [sq_nonneg (a - 2 * b)]
        -- Second half: shift x = y + 2Z, y ∈ [Z, 2Z], and decompose into [y, y+Z] + [y+Z, y+2Z]
        have hhalf2 : (∫ x in Set.Icc (3 * Z) (4 * Z), (ψF x - x) ^ 2) ≤
            (3 / 2 : ℝ) * (∫ y in Set.Icc Z (2 * Z), (ψF y - y) ^ 2) + 6 * JF Z Z + 6 * JF (2 * Z) Z := by
          have hsh : (∫ x in Set.Icc (3 * Z) (4 * Z), (ψF x - x) ^ 2) =
              ∫ y in Set.Icc Z (2 * Z), (ψF (y + 2 * Z) - (y + 2 * Z)) ^ 2 := by
            have h1 : 3 * Z = Z + 2 * Z := by ring
            have h2 : 4 * Z = 2 * Z + 2 * Z := by ring
            conv_lhs => rw [h1, h2]
            exact hshift_Icc (fun x => (ψF x - x) ^ 2) Z (2 * Z) (2 * Z)
          rw [hsh]
          have hsh_J : (∫ y in Set.Icc Z (2 * Z), (ψF (y + 2 * Z) - ψF (y + Z) - Z) ^ 2) ≤ JF (2 * Z) Z := by
            have h1 : (∫ y in Set.Icc Z (2 * Z), (ψF (y + 2 * Z) - ψF (y + Z) - Z) ^ 2) =
                ∫ x in Set.Icc (2 * Z) (3 * Z), (ψF (x + Z) - ψF x - Z) ^ 2 := by
              symm
              have ha : 2 * Z = Z + Z := by ring
              have hb : 3 * Z = 2 * Z + Z := by ring
              conv_lhs => rw [ha, hb]
              rw [hshift_Icc (fun x => (ψF (x + Z) - ψF x - Z) ^ 2) Z (2 * Z) Z]
              refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
              have h2 : y + Z + Z = y + 2 * Z := by ring
              rw [h2]
            rw [h1]
            unfold JF
            refine setIntegral_mono_set (hint_diff (2 * Z) (2 * (2 * Z)) Z (by linarith) (by linarith) (by linarith))
              (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
          have hint_a := hint_psi Z (2 * Z) (by linarith) (by linarith)
          have hint_b := hint_diff Z (2 * Z) Z (by linarith) (by linarith) (by linarith)
          have hint_c : IntegrableOn (fun y => (ψF (y + 2 * Z) - ψF (y + Z) - Z) ^ 2) (Set.Icc Z (2 * Z)) := by
            have hψm : Measurable ψF := measurable_ψF
            have hfin : volume (Set.Icc Z (2 * Z)) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
            refine (integrableOn_const (C := (25 * Z + 1) ^ 2) hfin).mono'
              ((((hψm.comp (measurable_id.add_const _)).sub (hψm.comp (measurable_id.add_const _))).sub measurable_const).pow_const 2).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h1 : 0 ≤ ψF (y + Z) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
            have h2 : 0 ≤ ψF (y + 2 * Z) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
            have hle1 : ψF (y + Z) ≤ 18 * Z := by
              refine (sum_vonMangoldt_le _).trans ?_
              have : (⌊y + Z⌋₊ : ℝ) ≤ 3 * Z := (Nat.floor_le (by linarith [hy.1])).trans (by linarith [hy.2])
              linarith
            have hle2 : ψF (y + 2 * Z) ≤ 24 * Z := by
              refine (sum_vonMangoldt_le _).trans ?_
              have : (⌊y + 2 * Z⌋₊ : ℝ) ≤ 4 * Z := (Nat.floor_le (by linarith [hy.1])).trans (by linarith [hy.2])
              linarith
            have habs : |ψF (y + 2 * Z) - ψF (y + Z) - Z| ≤ 25 * Z + 1 := by rw [abs_le]; constructor <;> linarith
            nlinarith [sq_abs (ψF (y + 2 * Z) - ψF (y + Z) - Z), abs_nonneg (ψF (y + 2 * Z) - ψF (y + Z) - Z)]
          have hint_lhs : IntegrableOn (fun y => (ψF (y + 2 * Z) - (y + 2 * Z)) ^ 2) (Set.Icc Z (2 * Z)) := by
            refine (((hint_a.const_mul (3 / 2 : ℝ)).add (hint_b.const_mul 6)).add (hint_c.const_mul 6)).mono' ?_ ?_
            · have hψm : Measurable ψF := measurable_ψF
              exact (((hψm.comp (measurable_id.add_const _)).sub (measurable_id.add_const _)).pow_const 2).aestronglyMeasurable
            · filter_upwards with y
              dsimp only [Pi.add_apply]
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              set a := ψF y - y
              set b := ψF (y + Z) - ψF y - Z
              set c := ψF (y + 2 * Z) - ψF (y + Z) - Z
              have hEq : ψF (y + 2 * Z) - (y + 2 * Z) = a + b + c := by dsimp only [a, b, c]; ring
              rw [hEq]
              nlinarith [sq_nonneg (a - 2 * (b + c)), sq_nonneg (b - c)]
          have hstep : (∫ y in Set.Icc Z (2 * Z), (ψF (y + 2 * Z) - (y + 2 * Z)) ^ 2) ≤
              (3 / 2 : ℝ) * (∫ y in Set.Icc Z (2 * Z), (ψF y - y) ^ 2) +
              6 * JF Z Z + 6 * (∫ y in Set.Icc Z (2 * Z), (ψF (y + 2 * Z) - ψF (y + Z) - Z) ^ 2) := by
            unfold JF
            have hint_ab : IntegrableOn (fun y => (3 / 2 : ℝ) * (ψF y - y) ^ 2 + 6 * (ψF (y + Z) - ψF y - Z) ^ 2)
                (Set.Icc Z (2 * Z)) := (hint_a.const_mul _).add (hint_b.const_mul _)
            rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
              ← integral_add (hint_a.const_mul _) (hint_b.const_mul _),
              ← integral_add hint_ab (hint_c.const_mul _)]
            refine setIntegral_mono_on hint_lhs (hint_ab.add (hint_c.const_mul _))
              measurableSet_Icc fun y _ => ?_
            set a := ψF y - y
            set b := ψF (y + Z) - ψF y - Z
            set c := ψF (y + 2 * Z) - ψF (y + Z) - Z
            have hEq : ψF (y + 2 * Z) - (y + 2 * Z) = a + b + c := by dsimp only [a, b, c]; ring
            rw [hEq]
            nlinarith [sq_nonneg (a - 2 * (b + c)), sq_nonneg (b - c)]
          linarith
        -- Bound JF Z Z and JF (2Z) Z via hJ and VF_le_triv
        have hJ1 : JF Z Z ≤ C0 * (4 * Z * Z * (Real.log (2 * Z)) ^ 2) :=
          (hJ Z Z hZ2 (by linarith) le_rfl).trans
            (mul_le_mul_of_nonneg_left (VF_le_triv hZ2 (by linarith)) hC0.le)
        have hJ2 : JF (2 * Z) Z ≤ C0 * (4 * Z * (2 * Z) * (Real.log (2 * (2 * Z))) ^ 2) :=
          (hJ (2 * Z) Z (by linarith) (by linarith) (by linarith)).trans
            (mul_le_mul_of_nonneg_left (VF_le_triv (by linarith) (by linarith)) hC0.le)
        have hlog1 : Real.log (2 * Z) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
          have hEq : 2 * Z = (2 : ℝ) ^ (k + 1) := by dsimp only [Z]; rw [pow_succ]; ring
          rw [hEq, Real.log_pow]
          nlinarith [log_two_le_one, Nat.cast_nonneg (α := ℝ) (k + 1)]
        have hlog2 : Real.log (2 * (2 * Z)) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
          have hEq : 2 * (2 * Z) = (2 : ℝ) ^ (k + 2) := by dsimp only [Z]; rw [pow_succ, pow_succ]; ring
          rw [hEq, Real.log_pow]
          push_cast
          nlinarith [log_two_le_one, Nat.cast_nonneg (α := ℝ) k]
        have hZsq : Z * Z = (4 : ℝ) ^ k := by
          dsimp only [Z]; rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
        have h4k1 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
        have hlog1_sq : (Real.log (2 * Z)) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog1 2
        have hlog2_sq : (Real.log (2 * (2 * Z))) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2 2
        have hJ1' : JF Z Z ≤ 4 * C0 * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have h0 : 0 ≤ 4 * C0 * (Z * Z) := by positivity
          calc JF Z Z ≤ 4 * C0 * (Z * Z) * (Real.log (2 * Z)) ^ 2 := hJ1.trans_eq (by ring)
            _ ≤ 4 * C0 * (Z * Z) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hlog1_sq h0
            _ = 4 * C0 * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by rw [hZsq]
        have hJ2' : JF (2 * Z) Z ≤ 8 * C0 * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have h0 : 0 ≤ 8 * C0 * (Z * Z) := by positivity
          calc JF (2 * Z) Z ≤ 8 * C0 * (Z * Z) * (Real.log (2 * (2 * Z))) ^ 2 := hJ2.trans_eq (by ring)
            _ ≤ 8 * C0 * (Z * Z) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hlog2_sq h0
            _ = 8 * C0 * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by rw [hZsq]
        have hk_mon : ((k : ℝ) + 1) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith only) 2
        have hI_prev : (∫ y in Set.Icc Z (2 * Z), (ψF y - y) ^ 2) ≤
            M * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          rw [hY_eq] at ih
          exact ih.trans (mul_le_mul_of_nonneg_left hk_mon
            (mul_nonneg (by dsimp only [M]; positivity) (pow_nonneg (by norm_num) k)))
        have hgoal_eq : (2 : ℝ) ^ (k + 1 + 1) = 2 * Y := by rw [pow_succ]; dsimp only [Y]; ring
        rw [hgoal_eq]
        have hcomb : (∫ x in Set.Icc Y (2 * Y), (ψF x - x) ^ 2) ≤
            (3 * M + 84 * C0) * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          linarith only [hsplit, hhalf1, hhalf2, hI_prev, hJ1', hJ2']
        have hM_step : 3 * M + 84 * C0 ≤ 4 * M := by dsimp only [M]; linarith only [hC0]
        have hfinal : (3 * M + 84 * C0) * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            M * (4 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          rw [h4k1]
          have hfac : 0 ≤ (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
          calc (3 * M + 84 * C0) * (4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2
              = (3 * M + 84 * C0) * ((4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by ring
            _ ≤ (4 * M) * ((4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_right hM_step hfac
            _ = M * (4 * (4 : ℝ) ^ k) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by ring
        exact hcomb.trans hfinal

private lemma sum_psi_sub_id_sq_le {C0 : ℝ} (hC0 : 0 < C0)
    (hJ : ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X → JF X H ≤ C0 * VF X H) :
    ∃ M1 : ℝ, 0 < M1 ∧ ∀ H : ℕ, 1 ≤ H →
      ∑ m ∈ Finset.Icc 1 H, (ψF (m : ℝ) - (m : ℝ)) ^ 2 ≤
        M1 * (H : ℝ) ^ 2 * (Real.log (2 * (H : ℝ))) ^ 2 := by
  obtain ⟨M, hM_pos, hI⟩ := boundary_psi_sq_bound hC0 hJ
  refine ⟨128 * M + 10, by positivity, fun H hH => ?_⟩
  have hunit : ∀ m : ℕ, (ψF (m : ℝ) - (m : ℝ)) ^ 2 ≤
      2 * (∫ x in Set.Ico (m : ℝ) ((m : ℝ) + 1), (ψF x - x) ^ 2) + 2 := by
    intro m
    have hint : IntegrableOn (fun x : ℝ => (ψF x - x) ^ 2) (Set.Ico (m : ℝ) ((m : ℝ) + 1)) := by
      have hψm : Measurable ψF := measurable_ψF
      have hfin : volume (Set.Ico (m : ℝ) ((m : ℝ) + 1)) ≠ ⊤ := by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
      refine (integrableOn_const (C := (7 * ((m : ℝ) + 1) + 1) ^ 2) hfin).mono'
        ((hψm.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have h2 : ψF x ≤ 6 * ((m : ℝ) + 1) := by
        refine (sum_vonMangoldt_le _).trans ?_
        have : (⌊x⌋₊ : ℝ) ≤ (m : ℝ) + 1 := (Nat.floor_le (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m])).trans hx.2.le
        linarith
      have habs : |ψF x - x| ≤ 7 * ((m : ℝ) + 1) + 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, Nat.cast_nonneg (α := ℝ) m]
      nlinarith [sq_abs (ψF x - x), abs_nonneg (ψF x - x)]
    have hpt : ∀ x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1),
        (ψF (m : ℝ) - (m : ℝ)) ^ 2 ≤ 2 * (ψF x - x) ^ 2 + 2 := by
      intro x hx
      have hfl : ⌊x⌋₊ = m := (Nat.floor_eq_iff (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m])).mpr hx
      have hψeq : ψF x = ψF (m : ℝ) := by unfold ψF; rw [hfl, Nat.floor_natCast]
      rw [hψeq]
      have hdx : (x - (m : ℝ)) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hEq : ψF (m : ℝ) - (m : ℝ) = (ψF (m : ℝ) - x) + (x - (m : ℝ)) := by ring
      rw [hEq]
      nlinarith [sq_nonneg ((ψF (m : ℝ) - x) - (x - (m : ℝ)))]
    have hfin : volume (Set.Ico (m : ℝ) ((m : ℝ) + 1)) ≠ ⊤ := by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
    have hmono := setIntegral_mono_on (integrableOn_const hfin)
      ((hint.const_mul 2).add (integrableOn_const hfin)) measurableSet_Ico hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hint.const_mul 2) (integrableOn_const hfin), integral_const_mul,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
      Real.volume_Ico, show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, ENNReal.toReal_ofReal zero_le_one,
      one_mul, one_mul] at hmono
    exact hmono
  -- Sum over m ∈ Icc 1 H and compare to ∫_1^(2^(K+1)) (ψF x - x)^2
  set K : ℕ := Nat.log 2 H
  have h2K_le : (2 : ℝ) ^ K ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hH_lt : H < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) H
  have hsum_int : ∀ n : ℕ,
      ∑ m ∈ Finset.Icc 1 n, (∫ x in Set.Ico (m : ℝ) ((m : ℝ) + 1), (ψF x - x) ^ 2) =
      ∫ x in Set.Ico (1 : ℝ) ((n + 1 : ℕ) : ℝ), (ψF x - x) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, add_comm]
        have hunion : Set.Ico (1 : ℝ) ((n + 1 : ℕ) : ℝ) ∪
            Set.Ico ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) =
            Set.Ico (1 : ℝ) ((n + 1 + 1 : ℕ) : ℝ) := by
          have h1 : (((n + 1 : ℕ) : ℝ) + 1) = ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h1]
          exact Set.Ico_union_Ico_eq_Ico (by exact_mod_cast (by omega : 1 ≤ n + 1))
            (by exact_mod_cast (by omega : n + 1 ≤ n + 1 + 1))
        have hdisj : Disjoint (Set.Ico (1 : ℝ) ((n + 1 : ℕ) : ℝ))
            (Set.Ico ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)) := by
          rw [Set.disjoint_left]; intro x ha hb; linarith [ha.2, hb.1]
        have hint_ab : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntegrableOn (fun x : ℝ => (ψF x - x) ^ 2) (Set.Ico a b) := by
          intro a b ha hab
          have hψm : Measurable ψF := measurable_ψF
          have hfin : volume (Set.Ico a b) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
          refine (integrableOn_const (C := (7 * b + 1) ^ 2) hfin).mono'
            ((hψm.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
          have h2 : ψF x ≤ 6 * b := by
            refine (sum_vonMangoldt_le _).trans ?_
            have : (⌊x⌋₊ : ℝ) ≤ b := (Nat.floor_le (by linarith [hx.1])).trans hx.2.le
            linarith
          have habs : |ψF x - x| ≤ 7 * b + 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          nlinarith [sq_abs (ψF x - x), abs_nonneg (ψF x - x)]
        rw [← hunion, setIntegral_union hdisj measurableSet_Ico
          (hint_ab 1 ((n + 1 : ℕ) : ℝ) zero_le_one (by exact_mod_cast (by omega : 1 ≤ n + 1)))
          (hint_ab ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) (by positivity) (by linarith))]
  have hdyad_sum : ∀ r : ℕ,
      (∫ x in Set.Ico (1 : ℝ) ((2 : ℝ) ^ r), (ψF x - x) ^ 2) =
      ∑ k ∈ Finset.range r, ∫ x in Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), (ψF x - x) ^ 2 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hunion : Set.Ico (1 : ℝ) ((2 : ℝ) ^ r) ∪ Set.Ico ((2 : ℝ) ^ r) ((2 : ℝ) ^ (r + 1)) =
            Set.Ico (1 : ℝ) ((2 : ℝ) ^ (r + 1)) :=
          Set.Ico_union_Ico_eq_Ico (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r))
        have hdisj : Disjoint (Set.Ico (1 : ℝ) ((2 : ℝ) ^ r)) (Set.Ico ((2 : ℝ) ^ r) ((2 : ℝ) ^ (r + 1))) := by
          rw [Set.disjoint_left]; intro x ha hb; linarith [ha.2, hb.1]
        have hint_ab : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntegrableOn (fun x : ℝ => (ψF x - x) ^ 2) (Set.Ico a b) := by
          intro a b ha hab
          have hψm : Measurable ψF := measurable_ψF
          have hfin : volume (Set.Ico a b) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
          refine (integrableOn_const (C := (7 * b + 1) ^ 2) hfin).mono'
            ((hψm.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
          have h2 : ψF x ≤ 6 * b := by
            refine (sum_vonMangoldt_le _).trans ?_
            have : (⌊x⌋₊ : ℝ) ≤ b := (Nat.floor_le (by linarith [hx.1])).trans hx.2.le
            linarith
          have habs : |ψF x - x| ≤ 7 * b + 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          nlinarith [sq_abs (ψF x - x), abs_nonneg (ψF x - x)]
        rw [← hunion, setIntegral_union hdisj measurableSet_Ico
          (hint_ab 1 ((2 : ℝ) ^ r) zero_le_one (one_le_pow₀ (by norm_num)))
          (hint_ab ((2 : ℝ) ^ r) ((2 : ℝ) ^ (r + 1)) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)))]
        congr 1
        exact setIntegral_congr_set Ico_ae_eq_Icc
  have hmain_int : (∫ x in Set.Ico (1 : ℝ) ((H + 1 : ℕ) : ℝ), (ψF x - x) ^ 2) ≤
      (∫ x in Set.Ico (1 : ℝ) ((2 : ℝ) ^ (K + 1)), (ψF x - x) ^ 2) := by
    have hint : IntegrableOn (fun x : ℝ => (ψF x - x) ^ 2) (Set.Ico (1 : ℝ) ((2 : ℝ) ^ (K + 1))) := by
      have hψm : Measurable ψF := measurable_ψF
      have hfin : volume (Set.Ico (1 : ℝ) ((2 : ℝ) ^ (K + 1))) ≠ ⊤ := by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne
      refine (integrableOn_const (C := (7 * (2 : ℝ) ^ (K + 1) + 1) ^ 2) hfin).mono'
        ((hψm.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ ψF x := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have h2 : ψF x ≤ 6 * (2 : ℝ) ^ (K + 1) := by
        refine (sum_vonMangoldt_le _).trans ?_
        have : (⌊x⌋₊ : ℝ) ≤ (2 : ℝ) ^ (K + 1) := (Nat.floor_le (by linarith [hx.1])).trans hx.2.le
        linarith
      have habs : |ψF x - x| ≤ 7 * (2 : ℝ) ^ (K + 1) + 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      nlinarith [sq_abs (ψF x - x), abs_nonneg (ψF x - x)]
    refine setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall ?_)
    intro x hx
    have hH1 : ((H + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by exact_mod_cast hH_lt
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hH1⟩
  have hsum_dyad_le : (∑ k ∈ Finset.range (K + 1), M * (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2) ≤
      64 * M * (H : ℝ) ^ 2 * (Real.log (2 * (H : ℝ))) ^ 2 := by
    have h1 : ∑ k ∈ Finset.range (K + 1), M * (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 ≤
        M * ((K : ℝ) + 1) ^ 2 * ∑ k ∈ Finset.range (K + 1), (4 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k hk
      have hkle : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k ≤ K by simp only [Finset.mem_range] at hk; omega)
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h0 : 0 ≤ M * (4 : ℝ) ^ k := by positivity
      calc M * (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 ≤ M * (4 : ℝ) ^ k * ((K : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq h0
        _ = M * ((K : ℝ) + 1) ^ 2 * (4 : ℝ) ^ k := by ring
    have hgeom : ∑ k ∈ Finset.range (K + 1), (4 : ℝ) ^ k ≤ 2 * (4 : ℝ) ^ K := by
      have := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) (K + 1)
      rw [pow_succ] at this
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) K]
    have h4K : (4 : ℝ) ^ K ≤ (H : ℝ) ^ 2 := by
      have hEq : (4 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hEq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
    have hK1 : (K : ℝ) + 1 ≤ 4 * Real.log (2 * (H : ℝ)) := by
      have h2K1 : (2 : ℝ) ^ (K + 1) ≤ 2 * (H : ℝ) := by rw [pow_succ]; linarith
      have hlog1 : Real.log ((2 : ℝ) ^ (K + 1)) ≤ Real.log (2 * (H : ℝ)) :=
        Real.log_le_log (by positivity) h2K1
      rw [Real.log_pow] at hlog1; push_cast at hlog1
      nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) K]
    have hK1_sq : ((K : ℝ) + 1) ^ 2 ≤ 16 * (Real.log (2 * (H : ℝ))) ^ 2 := by
      have : 0 ≤ (K : ℝ) + 1 := by positivity
      have : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH])
      nlinarith
    have h0 : 0 ≤ M * (2 * (H : ℝ) ^ 2) := by positivity
    calc ∑ k ∈ Finset.range (K + 1), M * (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2
        ≤ M * ((K : ℝ) + 1) ^ 2 * (2 * (H : ℝ) ^ 2) := by
          have : 0 ≤ M * ((K : ℝ) + 1) ^ 2 := by positivity
          nlinarith
      _ = M * (2 * (H : ℝ) ^ 2) * ((K : ℝ) + 1) ^ 2 := by ring
      _ ≤ M * (2 * (H : ℝ) ^ 2) * (16 * (Real.log (2 * (H : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hK1_sq h0
      _ ≤ 64 * M * (H : ℝ) ^ 2 * (Real.log (2 * (H : ℝ))) ^ 2 := by
          have : 0 ≤ M * (H : ℝ) ^ 2 * (Real.log (2 * (H : ℝ))) ^ 2 := by positivity
          linarith
  calc ∑ m ∈ Finset.Icc 1 H, (ψF (m : ℝ) - (m : ℝ)) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 H, (2 * (∫ x in Set.Ico (m : ℝ) ((m : ℝ) + 1), (ψF x - x) ^ 2) + 2) :=
        Finset.sum_le_sum fun m _ => hunit m
    _ = 2 * (∫ x in Set.Ico (1 : ℝ) ((H + 1 : ℕ) : ℝ), (ψF x - x) ^ 2) + 2 * (H : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_int, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul, show H + 1 - 1 = H by omega]; ring
    _ ≤ 2 * (64 * M * (H : ℝ) ^ 2 * (Real.log (2 * (H : ℝ))) ^ 2) + 2 * (H : ℝ) := by
        have hstep1 : (∫ x in Set.Ico (1 : ℝ) ((H + 1 : ℕ) : ℝ), (ψF x - x) ^ 2) ≤
            ∑ k ∈ Finset.range (K + 1), M * (4 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 := by
          refine hmain_int.trans ?_
          rw [hdyad_sum (K + 1)]
          exact Finset.sum_le_sum fun k _ => hI k
        linarith
    _ ≤ (128 * M + 10) * (H : ℝ) ^ 2 * (Real.log (2 * (H : ℝ))) ^ 2 := by
        have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
        have hl : (1 / 2 : ℝ) ≤ Real.log (2 * (H : ℝ)) := by
          have : Real.log 2 ≤ Real.log (2 * (H : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
          linarith [half_le_log_two]
        have hsq : (1 / 4 : ℝ) ≤ (Real.log (2 * (H : ℝ))) ^ 2 := by nlinarith
        nlinarith

/-! ### Bulk `VF` sum bound over dyadic `i` for fixed `X = 2^j` -/

private lemma sum_VF_over_i_le {N j : ℕ} (hN : 2 ≤ N) (hj1 : 1 ≤ j) (hjN : 2 ^ j < N) :
    let lN := Real.log (2 * (N : ℝ))
    ∑ i ∈ (Finset.range (j + 1)).filter (fun i : ℕ => lN ^ 2 < (2 : ℝ) ^ i),
      VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) ≤
      16 * (2 : ℝ) ^ j * lN ^ 2 := by
  dsimp only
  set lN : ℝ := Real.log (2 * (N : ℝ))
  set X : ℝ := (2 : ℝ) ^ j
  set l : ℝ := Real.log (2 * X)
  set S_i := (Finset.range (j + 1)).filter (fun i : ℕ => lN ^ 2 < (2 : ℝ) ^ i)
  have hXpos : 0 < X := by dsimp only [X]; positivity
  have hX2 : 2 ≤ X := by
    dsimp only [X]
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1)
  have hl_le_lN : l ≤ lN := by
    apply Real.log_le_log (by positivity)
    have : X ≤ (N : ℝ) := by dsimp only [X]; exact_mod_cast hjN.le
    linarith
  have hl_nn : 0 ≤ l := Real.log_nonneg (by linarith)
  have hlN1 : 1 ≤ lN := by
    have h4 : Real.log 4 ≤ lN := Real.log_le_log (by norm_num) (by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [half_le_log_two]
  -- Simplify VF X (2^i) / (2 * 2^i)
  have hsimp : ∀ i : ℕ, VF X ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) =
      (X / 2) * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / (2 : ℝ) ^ i)) +
        ∑ m ∈ idxF (2 * X), (l / (m : ℝ)) ^ 2 *
          min 1 (min (Real.sqrt ((X / (2 : ℝ) ^ i) / (loF X m / 4)))
            (2 * hiF (2 * X) m / (X / (2 : ℝ) ^ i)))) := by
    intro i; unfold VF; dsimp only [l]
    have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
    field_simp [h2i]
  simp_rw [hsimp, ← Finset.mul_sum, Finset.sum_add_distrib]
  -- Piece 1: ∑_{i ∈ S_i} l ≤ 3 * lN^2
  have hp1 : ∑ _i ∈ S_i, l ≤ 3 * lN ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : S_i.card ≤ j + 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hj_le : (j : ℝ) ≤ 2 * lN := by
      have h1 : Real.log ((2 : ℝ) ^ j) ≤ lN := Real.log_le_log (by positivity) (by
        have : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast hjN.le
        linarith)
      rw [Real.log_pow] at h1
      nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) j]
    have hcR : (S_i.card : ℝ) ≤ 3 * lN := by
      have : (S_i.card : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    nlinarith
  -- Piece 2: ∑_{i ∈ S_i} l^2 * min 1 (√(l^2 / 2^i)) ≤ 4 * lN^2
  have hp2 : ∑ i ∈ S_i, l ^ 2 * min 1 (Real.sqrt (l ^ 2 / (2 : ℝ) ^ i)) ≤ 4 * lN ^ 2 := by
    by_cases hne : S_i.Nonempty
    · set i0 := S_i.min' hne
      have hi0_mem := Finset.min'_mem S_i hne
      have hi0_gt : lN ^ 2 < (2 : ℝ) ^ i0 := (Finset.mem_filter.mp hi0_mem).2
      rw [← Finset.mul_sum]
      have hsum_sqrt : ∑ i ∈ S_i, min 1 (Real.sqrt (l ^ 2 / (2 : ℝ) ^ i)) ≤ 4 := by
        have hterm : ∀ i ∈ S_i, min 1 (Real.sqrt (l ^ 2 / (2 : ℝ) ^ i)) ≤ (1 / Real.sqrt 2) ^ (i - i0) := by
          intro i hi
          have hge : i0 ≤ i := Finset.min'_le S_i i hi
          refine (min_le_right _ _).trans ?_
          have hpow : (2 : ℝ) ^ i = (2 : ℝ) ^ i0 * (2 : ℝ) ^ (i - i0) := by
            rw [← pow_add, Nat.add_sub_cancel' hge]
          rw [hpow, Real.sqrt_div (sq_nonneg l), Real.sqrt_sq hl_nn, Real.sqrt_mul (by positivity)]
          have hl_lt : l ≤ Real.sqrt ((2 : ℝ) ^ i0) := by
            have : l ^ 2 ≤ (2 : ℝ) ^ i0 := by nlinarith
            exact (Real.le_sqrt hl_nn (by positivity)).mpr this
          have hdiv : l / (Real.sqrt ((2 : ℝ) ^ i0) * Real.sqrt ((2 : ℝ) ^ (i - i0))) ≤
              1 / Real.sqrt ((2 : ℝ) ^ (i - i0)) := by
            rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
              (Real.sqrt_pos.mpr (by positivity))]
            nlinarith [Real.sqrt_pos.mpr (show 0 < (2 : ℝ) ^ (i - i0) by positivity)]
          refine hdiv.trans_eq ?_
          rw [one_div, one_div, inv_pow, sqrt_two_pow]
        have h1 : ∑ i ∈ S_i, min 1 (Real.sqrt (l ^ 2 / (2 : ℝ) ^ i)) ≤
            ∑ i ∈ S_i, (1 / Real.sqrt 2) ^ (i - i0) := Finset.sum_le_sum hterm
        have h2 : ∑ i ∈ S_i, (1 / Real.sqrt 2) ^ (i - i0) ≤
            ∑ k ∈ Finset.range (j + 1), (1 / Real.sqrt 2) ^ k := by
          have hinj : Set.InjOn (fun i => i - i0) (S_i : Set ℕ) := by
            intro a ha b hb h
            dsimp only at h
            have ha0 : i0 ≤ a := Finset.min'_le S_i a ha
            have hb0 : i0 ≤ b := Finset.min'_le S_i b hb
            omega
          have hmaps : S_i.image (fun i => i - i0) ⊆ Finset.range (j + 1) := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
            have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
        exact (h1.trans h2).trans (sum_geom_inv_sqrt2_le (j + 1))
      nlinarith [sq_nonneg l]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  -- Piece 3: swap m outside, bound inner sum over i by 25 for each m ∈ idxF (2 * X)
  have hp3 : ∑ i ∈ S_i, ∑ m ∈ idxF (2 * X), (l / (m : ℝ)) ^ 2 *
      min 1 (min (Real.sqrt ((X / (2 : ℝ) ^ i) / (loF X m / 4)))
        (2 * hiF (2 * X) m / (X / (2 : ℝ) ^ i))) ≤ 25 * lN ^ 2 := by
    rw [Finset.sum_comm]
    have hinner_m : ∀ m ∈ idxF (2 * X),
        ∑ i ∈ S_i, min 1 (min (Real.sqrt ((X / (2 : ℝ) ^ i) / (loF X m / 4)))
          (2 * hiF (2 * X) m / (X / (2 : ℝ) ^ i))) ≤ 25 := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      set A : ℝ := loF X m / 4
      set B : ℝ := 2 * hiF (2 * X) m
      have hA_pos : 0 < A := by dsimp only [A, loF]; positivity
      have hB_pos : 0 < B := by dsimp only [B, hiF]; positivity
      -- Ratio B / A ≤ 2^17
      have hBA_le : B / A ≤ (2 : ℝ) ^ 17 := by
        have hlo_ge : 2 * Real.pi * Real.exp (-1) * X ^ (1 / (m : ℝ)) ≤ loF X m := by
          unfold loF
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXpos.le _)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have h1 : (3 / 10 : ℝ) / (m : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        have hhi_le : hiF (2 * X) m ≤ 512 * Real.pi * Real.exp 1 * 2 * X ^ (1 / (m : ℝ)) := by
          unfold hiF
          rw [Real.mul_rpow (by norm_num) hXpos.le]
          have h2m : (2 : ℝ) ^ (1 / (m : ℝ)) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / (m : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one (by linarith)]; linarith)
              _ = 2 := Real.rpow_one 2
          have hexp : Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) ≤ Real.exp 1 := by
            apply Real.exp_le_exp.mpr
            rw [div_le_one (by linarith)]
            linarith [log_two_le_one]
          have hmul1 : 512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) ≤
              512 * Real.pi * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          have hmul2 : 512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * (2 : ℝ) ^ (1 / (m : ℝ)) ≤
              512 * Real.pi * Real.exp 1 * 2 :=
            mul_le_mul hmul1 h2m (by positivity) (by positivity)
          calc 512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * ((2 : ℝ) ^ (1 / (m : ℝ)) * X ^ (1 / (m : ℝ)))
              = (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * (2 : ℝ) ^ (1 / (m : ℝ))) * X ^ (1 / (m : ℝ)) := by ring
            _ ≤ (512 * Real.pi * Real.exp 1 * 2) * X ^ (1 / (m : ℝ)) :=
                mul_le_mul_of_nonneg_right hmul2 (Real.rpow_nonneg hXpos.le _)
        have hXr_pos : 0 < X ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hXpos _
        have hA_ge : Real.pi * Real.exp (-1) * X ^ (1 / (m : ℝ)) / 2 ≤ A := by dsimp only [A]; linarith
        have hB_le : B ≤ 2048 * Real.pi * Real.exp 1 * X ^ (1 / (m : ℝ)) := by dsimp only [B]; linarith
        have hdiv : B / A ≤ (2048 * Real.pi * Real.exp 1 * X ^ (1 / (m : ℝ))) /
            (Real.pi * Real.exp (-1) * X ^ (1 / (m : ℝ)) / 2) :=
          div_le_div₀ (by positivity) hB_le (by positivity) hA_ge
        refine hdiv.trans ?_
        have hsimp_r : (2048 * Real.pi * Real.exp 1 * X ^ (1 / (m : ℝ))) /
            (Real.pi * Real.exp (-1) * X ^ (1 / (m : ℝ)) / 2) = 4096 * Real.exp 1 * Real.exp 1 := by
          rw [Real.exp_neg]
          field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hXr_pos.ne']
          ring
        rw [hsimp_r]
        have he4 := exp_one_le_four
        nlinarith [Real.exp_pos 1]
      -- Split S_i into S_low (T ≤ A), S_high (B ≤ T), S_mid (A < T ∧ T < B)
      let g : ℕ → ℝ := fun i => min 1 (min (Real.sqrt ((X / (2 : ℝ) ^ i) / A)) (B / (X / (2 : ℝ) ^ i)))
      have hg_nn : ∀ i, 0 ≤ g i := fun i => by
        dsimp only [g]; exact le_min zero_le_one (le_min (Real.sqrt_nonneg _) (by positivity))
      set S_low := S_i.filter (fun i => X / (2 : ℝ) ^ i ≤ A)
      set S_high := S_i.filter (fun i => B ≤ X / (2 : ℝ) ^ i)
      set S_mid := S_i.filter (fun i => A < X / (2 : ℝ) ^ i ∧ X / (2 : ℝ) ^ i < B)
      have hcov : ∑ i ∈ S_i, g i ≤ (∑ i ∈ S_low, g i) + (∑ i ∈ S_high, g i) + (∑ i ∈ S_mid, g i) := by
        simp only [S_low, S_high, S_mid, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro i _
        by_cases h1 : X / (2 : ℝ) ^ i ≤ A
        · simp only [h1, ↓reduceIte, not_lt.mpr h1, false_and]
          split_ifs <;> linarith [hg_nn i]
        · push Not at h1
          by_cases h2 : B ≤ X / (2 : ℝ) ^ i
          · simp only [not_le.mpr h1, h2, not_lt.mpr h2, and_false, ↓reduceIte]; linarith
          · push Not at h2
            simp only [not_le.mpr h1, not_le.mpr h2, h1, h2, and_self, ↓reduceIte]; linarith
      -- Bound S_low ≤ 4
      have hlow_le : ∑ i ∈ S_low, g i ≤ 4 := by
        by_cases hne : S_low.Nonempty
        · set il := S_low.min' hne
          have hil : X / (2 : ℝ) ^ il ≤ A := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hterm : ∀ i ∈ S_low, g i ≤ (1 / Real.sqrt 2) ^ (i - il) := by
            intro i hi
            have hge : il ≤ i := Finset.min'_le _ i hi
            refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
            have hpow : (2 : ℝ) ^ i = (2 : ℝ) ^ il * (2 : ℝ) ^ (i - il) := by
              rw [← pow_add, Nat.add_sub_cancel' hge]
            have hrat : (X / (2 : ℝ) ^ i) / A ≤ 1 / (2 : ℝ) ^ (i - il) := by
              rw [hpow, show (X / ((2 : ℝ) ^ il * (2 : ℝ) ^ (i - il))) / A =
                ((X / (2 : ℝ) ^ il) / A) * (1 / (2 : ℝ) ^ (i - il)) by ring]
              exact mul_le_of_le_one_left (by positivity) ((div_le_one hA_pos).mpr hil)
            refine (Real.sqrt_le_sqrt hrat).trans_eq ?_
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, one_div, inv_pow, sqrt_two_pow]
          have hinj : Set.InjOn (fun i => i - il) (S_low : Set ℕ) := by
            intro a ha b hb h
            dsimp only at h
            have ha0 := Finset.min'_le _ a ha; have hb0 := Finset.min'_le _ b hb; omega
          have hmaps : S_low.image (fun i => i - il) ⊆ Finset.range (j + 1) := by
            intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
            have hi' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            exact Finset.mem_range.mpr (by omega)
          calc ∑ i ∈ S_low, g i ≤ ∑ i ∈ S_low, (1 / Real.sqrt 2) ^ (i - il) := Finset.sum_le_sum hterm
            _ = ∑ k ∈ S_low.image (fun i => i - il), (1 / Real.sqrt 2) ^ k :=
                (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
            _ ≤ ∑ k ∈ Finset.range (j + 1), (1 / Real.sqrt 2) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
            _ ≤ 4 := sum_geom_inv_sqrt2_le (j + 1)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
      -- Bound S_high ≤ 2
      have hhigh_le : ∑ i ∈ S_high, g i ≤ 2 := by
        by_cases hne : S_high.Nonempty
        · set ih := S_high.max' hne
          have hih : B ≤ X / (2 : ℝ) ^ ih := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          have hterm : ∀ i ∈ S_high, g i ≤ (1 / 2 : ℝ) ^ (ih - i) := by
            intro i hi
            have hle : i ≤ ih := Finset.le_max' _ i hi
            refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
            have hpow : (2 : ℝ) ^ ih = (2 : ℝ) ^ i * (2 : ℝ) ^ (ih - i) := by
              rw [← pow_add, Nat.add_sub_cancel' hle]
            have hrat : B / (X / (2 : ℝ) ^ i) = (B / (X / (2 : ℝ) ^ ih)) * (1 / 2 : ℝ) ^ (ih - i) := by
              rw [hpow, one_div, inv_pow]
              field_simp [hXpos.ne', show (2 : ℝ) ^ i ≠ 0 by positivity, show (2 : ℝ) ^ (ih - i) ≠ 0 by positivity]
            rw [hrat]
            exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hih)
          have hinj : Set.InjOn (fun i => ih - i) (S_high : Set ℕ) := by
            intro a ha b hb h
            dsimp only at h
            have ha0 := Finset.le_max' _ a ha; have hb0 := Finset.le_max' _ b hb; omega
          have hmaps : S_high.image (fun i => ih - i) ⊆ Finset.range (j + 1) := by
            intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
            have hih' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1).1
            exact Finset.mem_range.mpr (by omega)
          calc ∑ i ∈ S_high, g i ≤ ∑ i ∈ S_high, (1 / 2 : ℝ) ^ (ih - i) := Finset.sum_le_sum hterm
            _ = ∑ k ∈ S_high.image (fun i => ih - i), (1 / 2 : ℝ) ^ k :=
                (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
            _ ≤ ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
            _ ≤ 2 := sum_geom_half_le (j + 1)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
      -- Bound S_mid ≤ 18
      have hmid_le : ∑ i ∈ S_mid, g i ≤ 18 := by
        by_cases hne : S_mid.Nonempty
        · set imin := S_mid.min' hne
          set imax := S_mid.max' hne
          have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hmax_mem := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          have hle_mm : imin ≤ imax := Finset.min'_le _ imax (Finset.max'_mem _ hne)
          have hpow_lt : (2 : ℝ) ^ (imax - imin) < (2 : ℝ) ^ 17 := by
            have h1 : (2 : ℝ) ^ (imax - imin) = (X / (2 : ℝ) ^ imin) / (X / (2 : ℝ) ^ imax) := by
              have hpow : (2 : ℝ) ^ imax = (2 : ℝ) ^ imin * (2 : ℝ) ^ (imax - imin) := by
                rw [← pow_add, Nat.add_sub_cancel' hle_mm]
              rw [hpow]
              field_simp [hXpos.ne', show (2 : ℝ) ^ imin ≠ 0 by positivity]
            rw [h1]
            have h2 : (X / (2 : ℝ) ^ imin) / (X / (2 : ℝ) ^ imax) < B / A := by
              rw [div_lt_div_iff₀ (by positivity) hA_pos]
              nlinarith [hmin_mem.2, hmax_mem.1]
            exact lt_of_lt_of_le h2 hBA_le
          have hdiff_lt : imax - imin < 17 := by
            by_contra hge; push Not at hge
            have : (2 : ℝ) ^ 17 ≤ (2 : ℝ) ^ (imax - imin) := pow_le_pow_right₀ (by norm_num) hge
            linarith
          have hsub : S_mid ⊆ Finset.Icc imin imax := fun i hi =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
          have hcard : S_mid.card ≤ 18 := by
            have := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
            omega
          calc ∑ i ∈ S_mid, g i ≤ ∑ _i ∈ S_mid, (1 : ℝ) := Finset.sum_le_sum fun i _ => min_le_left _ _
            _ = (S_mid.card : ℝ) := by simp
            _ ≤ 18 := by exact_mod_cast hcard
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num
      change ∑ i ∈ S_i, g i ≤ 25
      linarith
    calc ∑ m ∈ idxF (2 * X), ∑ i ∈ S_i, (l / (m : ℝ)) ^ 2 *
          min 1 (min (Real.sqrt ((X / (2 : ℝ) ^ i) / (loF X m / 4)))
            (2 * hiF (2 * X) m / (X / (2 : ℝ) ^ i)))
        = ∑ m ∈ idxF (2 * X), (l / (m : ℝ)) ^ 2 *
          (∑ i ∈ S_i, min 1 (min (Real.sqrt ((X / (2 : ℝ) ^ i) / (loF X m / 4)))
            (2 * hiF (2 * X) m / (X / (2 : ℝ) ^ i)))) := by
          apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ idxF (2 * X), (25 * l ^ 2) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro m hm
          have h1 := mul_le_mul_of_nonneg_left (hinner_m m hm) (sq_nonneg (l / (m : ℝ)))
          have h2 : (l / (m : ℝ)) ^ 2 * 25 = (25 * l ^ 2) * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
          linarith
      _ = (25 * l ^ 2) * ∑ m ∈ idxF (2 * X), (1 : ℝ) / (m : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (25 * l ^ 2) * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_one _) (by positivity)
      _ ≤ 25 * lN ^ 2 := by nlinarith
  have htot : (∑ _i ∈ S_i, l) +
      (∑ i ∈ S_i, l ^ 2 * min 1 (Real.sqrt (l ^ 2 / (2 : ℝ) ^ i))) +
      (∑ i ∈ S_i, ∑ m ∈ idxF (2 * X), (l / (m : ℝ)) ^ 2 *
        min 1 (min (Real.sqrt ((X / (2 : ℝ) ^ i) / (loF X m / 4)))
          (2 * hiF (2 * X) m / (X / (2 : ℝ) ^ i)))) ≤ 32 * lN ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ X / 2)
  linarith

/-! ### Part 2 main assembly -/

private lemma part2_sz5 :
    (∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X → JF X H ≤ C * VF X H) →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ i ∈ (Finset.range N).filter (fun i : ℕ => 2 * 2 ^ i ≤ N), |LF N (2 ^ i)|) ≤
        C * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
  rintro ⟨C0, hC0_pos, hJ⟩
  obtain ⟨Csm, hCsm_pos, hsmall⟩ := sum_LF_small_h
  obtain ⟨M1, hM1_pos, hpsi_bd⟩ := sum_psi_sub_id_sq_le hC0_pos hJ
  refine ⟨Csm + 8 * M1 + 32 * C0, by positivity, fun N hN => ?_⟩
  set lN : ℝ := Real.log (2 * (N : ℝ))
  set S_all := (Finset.range N).filter (fun i : ℕ => 2 * 2 ^ i ≤ N)
  set S_sm := (Finset.range N).filter (fun i : ℕ => 2 * 2 ^ i ≤ N ∧ (2 : ℝ) ^ i ≤ lN ^ 2)
  set S_lg := (Finset.range N).filter (fun i : ℕ => 2 * 2 ^ i ≤ N ∧ lN ^ 2 < (2 : ℝ) ^ i)
  have hsplit_S : ∑ i ∈ S_all, |LF N (2 ^ i)| =
      (∑ i ∈ S_sm, |LF N (2 ^ i)|) + (∑ i ∈ S_lg, |LF N (2 ^ i)|) := by
    have hunion : S_sm ∪ S_lg = S_all := by
      ext i; simp only [S_sm, S_lg, S_all, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_or_gt ((2 : ℝ) ^ i) (lN ^ 2) with h | h
        · exact Or.inl ⟨h1, h2, h⟩
        · exact Or.inr ⟨h1, h2, h⟩
    have hdisj : Disjoint S_sm S_lg := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have a1 := (Finset.mem_filter.mp h1).2.2
      have a2 := (Finset.mem_filter.mp h2).2.2
      linarith
    rw [← hunion, Finset.sum_union hdisj]
  have hsm_le : ∑ i ∈ S_sm, |LF N (2 ^ i)| ≤ Csm * (N : ℝ) * lN ^ 2 := hsmall N hN
  -- Bound S_lg: for each i ∈ S_lg, 2^i ≥ 2 (since lN ≥ 1)
  have hlN1 : 1 ≤ lN := by
    have h4 : Real.log 4 ≤ lN := Real.log_le_log (by norm_num) (by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [half_le_log_two]
  have hlg_term : ∀ i ∈ S_lg,
      |LF N (2 ^ i)| ≤
        8 * M1 * ((2 : ℝ) ^ i) * lN ^ 2 +
        C0 * ∑ j ∈ (Finset.range N).filter (fun j : ℕ => i ≤ j ∧ 2 ^ j < N),
          VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) := by
    intro i hi
    have hi_mem := (Finset.mem_filter.mp hi).2
    set h : ℕ := 2 ^ i
    have hh1 : 1 ≤ h := Nat.one_le_pow i 2 (by norm_num)
    have hh2 : 2 ≤ h := by
      have : (1 : ℝ) < (h : ℝ) := by dsimp only [h]; push_cast; nlinarith [hi_mem.2]
      have : 1 < h := by exact_mod_cast this
      omega
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hconv := abs_LF_le_sum_Dplus_sq hh1 hi_mem.1
    -- Split ∑ M ∈ Icc 1 (N - 1), (Dplus M h)^2 at 2 * h
    have hM_split : ∑ M ∈ Finset.Icc 1 (N - 1), (Dplus M h) ^ 2 =
        (∑ M ∈ Finset.Icc 1 (2 * h - 1), (Dplus M h) ^ 2) +
        (∑ M ∈ Finset.Icc (2 * h) (N - 1), (Dplus M h) ^ 2) := by
      have hunion : Finset.Icc 1 (2 * h - 1) ∪ Finset.Icc (2 * h) (N - 1) = Finset.Icc 1 (N - 1) := by
        ext M; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (2 * h - 1)) (Finset.Icc (2 * h) (N - 1)) := by
        rw [Finset.disjoint_left]; intro M h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [← hunion, Finset.sum_union hdisj]
    -- Boundary part M < 2h: ≤ 4 * ∑_{m=1}^{2h} (ψF m - m)^2 ≤ 16 * M1 * h^2 * lN^2
    have hbdry : ∑ M ∈ Finset.Icc 1 (2 * h - 1), (Dplus M h) ^ 2 ≤
        16 * M1 * (h : ℝ) ^ 2 * lN ^ 2 := by
      have hDplus_psi : ∀ M : ℕ, 1 ≤ M → (Dplus M h) ^ 2 ≤
          2 * (ψF (M : ℝ) - (M : ℝ)) ^ 2 +
          if h < M then 2 * (ψF ((M - h : ℕ) : ℝ) - ((M - h : ℕ) : ℝ)) ^ 2 else 0 := by
        intro M hM
        have hψ_sum : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, zF n = ψF (m : ℝ) - (m : ℝ) := by
          intro m; unfold ψF zF
          rw [Nat.floor_natCast, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          by_cases hm : m = 0
          · subst hm; simp
          · rw [show m + 1 - 1 = m by omega]
        by_cases hlt : h < M
        · simp only [hlt, ↓reduceIte]
          have hEq : Dplus M h = (ψF (M : ℝ) - (M : ℝ)) - (ψF ((M - h : ℕ) : ℝ) - ((M - h : ℕ) : ℝ)) := by
            rw [← hψ_sum M, ← hψ_sum (M - h)]
            unfold Dplus
            have hmax : max 1 (M + 1 - h) = M - h + 1 := by omega
            rw [hmax]
            have hun : Finset.Icc 1 (M - h) ∪ Finset.Icc (M - h + 1) M = Finset.Icc 1 M := by
              ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
            have hdj : Disjoint (Finset.Icc 1 (M - h)) (Finset.Icc (M - h + 1) M) := by
              rw [Finset.disjoint_left]; intro n a b; simp only [Finset.mem_Icc] at a b; omega
            rw [← hun, Finset.sum_union hdj]; ring
          rw [hEq]
          nlinarith [sq_nonneg ((ψF (M : ℝ) - (M : ℝ)) + (ψF ((M - h : ℕ) : ℝ) - ((M - h : ℕ) : ℝ)))]
        · simp only [hlt, ↓reduceIte, add_zero]
          have hEq : Dplus M h = ψF (M : ℝ) - (M : ℝ) := by
            rw [← hψ_sum M]; unfold Dplus; rw [show max 1 (M + 1 - h) = 1 by omega]
          rw [hEq]; nlinarith [sq_nonneg (ψF (M : ℝ) - (M : ℝ))]
      have h1 : ∑ M ∈ Finset.Icc 1 (2 * h - 1), (Dplus M h) ^ 2 ≤
          4 * ∑ m ∈ Finset.Icc 1 (2 * h), (ψF (m : ℝ) - (m : ℝ)) ^ 2 := by
        have hstep : ∑ M ∈ Finset.Icc 1 (2 * h - 1), (Dplus M h) ^ 2 ≤
            ∑ M ∈ Finset.Icc 1 (2 * h - 1), (2 * (ψF (M : ℝ) - (M : ℝ)) ^ 2 +
              if h < M then 2 * (ψF ((M - h : ℕ) : ℝ) - ((M - h : ℕ) : ℝ)) ^ 2 else 0) :=
          Finset.sum_le_sum fun M hM => hDplus_psi M (Finset.mem_Icc.mp hM).1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
        have ha : ∑ M ∈ Finset.Icc 1 (2 * h - 1), (ψF (M : ℝ) - (M : ℝ)) ^ 2 ≤
            ∑ m ∈ Finset.Icc 1 (2 * h), (ψF (m : ℝ) - (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => by simp only [Finset.mem_Icc] at hM ⊢; omega)
            fun _ _ _ => sq_nonneg _
        have hb : ∑ M ∈ Finset.Icc 1 (2 * h - 1),
            (if h < M then 2 * (ψF ((M - h : ℕ) : ℝ) - ((M - h : ℕ) : ℝ)) ^ 2 else 0) ≤
            2 * ∑ m ∈ Finset.Icc 1 (2 * h), (ψF (m : ℝ) - (m : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hinj : Set.InjOn (fun M => M - h) (((Finset.Icc 1 (2 * h - 1)).filter (fun M => h < M)) : Set ℕ) := by
            intro a ha b hb eq; simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at eq; omega
          have hmaps : ((Finset.Icc 1 (2 * h - 1)).filter (fun M => h < M)).image (fun M => M - h) ⊆
              Finset.Icc 1 (2 * h) := by
            intro m hm; rcases Finset.mem_image.mp hm with ⟨M, hM, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_Icc] at hM ⊢; omega
          rw [← Finset.sum_image (f := fun m : ℕ => (ψF (m : ℝ) - (m : ℝ)) ^ 2) (fun a ha b hb eq => hinj ha hb eq)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => sq_nonneg _
        linarith
      have h2 := hpsi_bd (2 * h) (by omega)
      have hlog_le : Real.log (2 * ((2 * h : ℕ) : ℝ)) ≤ lN := by
        apply Real.log_le_log (by positivity)
        have : ((2 * h : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi_mem.1
        linarith
      have hlog_sq : (Real.log (2 * ((2 * h : ℕ) : ℝ))) ^ 2 ≤ lN ^ 2 := by
        have : 0 ≤ Real.log (2 * ((2 * h : ℕ) : ℝ)) := Real.log_nonneg (by
          have : (2 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * h)
          linarith)
        nlinarith
      have hcast : ((2 * h : ℕ) : ℝ) ^ 2 = 4 * (h : ℝ) ^ 2 := by push_cast; ring
      rw [hcast] at h2
      have h0 : 0 ≤ M1 * (4 * (h : ℝ) ^ 2) := by positivity
      calc ∑ M ∈ Finset.Icc 1 (2 * h - 1), (Dplus M h) ^ 2
          ≤ 4 * (M1 * (4 * (h : ℝ) ^ 2) * (Real.log (2 * ((2 * h : ℕ) : ℝ))) ^ 2) := by linarith
        _ ≤ 4 * (M1 * (4 * (h : ℝ) ^ 2) * lN ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left hlog_sq h0]
        _ = 16 * M1 * (h : ℝ) ^ 2 * lN ^ 2 := by ring
    -- Bulk part 2h ≤ M ≤ N - 1: rewrite as ∑ k ∈ Icc h (N - 1 - h), (Dint k h)^2 ≤ ∑_j JF (2^j) (2^i)
    have hbulk : ∑ M ∈ Finset.Icc (2 * h) (N - 1), (Dplus M h) ^ 2 ≤
        C0 * ∑ j ∈ (Finset.range N).filter (fun j : ℕ => i ≤ j ∧ 2 ^ j < N), VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) := by
      have hreidx : ∑ M ∈ Finset.Icc (2 * h) (N - 1), (Dplus M h) ^ 2 =
          ∑ k ∈ Finset.Icc h (N - 1 - h), (Dint k h) ^ 2 := by
        apply Finset.sum_bij (fun M _ => M - h)
        · intro M hM; simp only [Finset.mem_Icc] at hM ⊢; omega
        · intro a ha b hb eq; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k + h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro M hM
          simp only [Finset.mem_Icc] at hM
          congr 1; unfold Dplus Dint
          congr 1; ext n; simp only [Finset.mem_Icc]; omega
      rw [hreidx]
      set Jset := (Finset.range N).filter (fun j : ℕ => i ≤ j ∧ 2 ^ j < N)
      have hcov_k : Finset.Icc h (N - 1 - h) ⊆ Jset.biUnion (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        set j := Nat.log 2 k
        have hj_pow : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
        have hk_lt : k < 2 * 2 ^ j := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
          rw [pow_succ'] at this; exact this
        have hij : i ≤ j := Nat.le_log_of_pow_le (by norm_num) (by dsimp only [h] at hk; omega)
        have hjN : 2 ^ j < N := by omega
        have hjltN : j < N := lt_of_lt_of_le (Nat.lt_two_pow_self) hjN.le
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjltN, hij, hjN⟩,
          Finset.mem_Ico.mpr ⟨hj_pow, hk_lt⟩⟩
      have h1 : ∑ k ∈ Finset.Icc h (N - 1 - h), (Dint k h) ^ 2 ≤
          ∑ j ∈ Jset, ∑ k ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), (Dint k h) ^ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov_k fun _ _ _ => sq_nonneg _).trans ?_
        exact sum_biUnion_le_aux Jset (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)) (fun k => (Dint k h) ^ 2)
          (fun _ => sq_nonneg _)
      refine h1.trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      have hj_mem := (Finset.mem_filter.mp hj).2
      rw [← JF_eq_sum_Dint_sq (2 ^ j) h]
      have hX2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        have h2i : (2 : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hh2
        exact h2i.trans (pow_le_pow_right₀ (by norm_num) hj_mem.1)
      have hH1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have hHX : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj_mem.1
      have hcastJ : JF ((2 ^ j : ℕ) : ℝ) (h : ℝ) = JF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) := by
        dsimp only [h]; push_cast; rfl
      rw [hcastJ]
      exact hJ ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) hX2 hH1 hHX
    have hdiv_le : |LF N h| ≤ (16 * M1 * (h : ℝ) ^ 2 * lN ^ 2 +
        C0 * ∑ j ∈ (Finset.range N).filter (fun j : ℕ => i ≤ j ∧ 2 ^ j < N), VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i)) /
        (2 * (h : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hcast_h : (h : ℝ) = (2 : ℝ) ^ i := by dsimp only [h]; push_cast; rfl
    rw [hcast_h] at hdiv_le
    refine hdiv_le.trans_eq ?_
    have hsimp1 : 16 * M1 * ((2 : ℝ) ^ i) ^ 2 * lN ^ 2 / (2 * (2 : ℝ) ^ i) =
        8 * M1 * (2 : ℝ) ^ i * lN ^ 2 := by
      have hne : (2 : ℝ) ^ i ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [add_div, hsimp1, mul_div_assoc, Finset.sum_div]
  -- Sum hlg_term over i ∈ S_lg
  have hlg_sum : ∑ i ∈ S_lg, |LF N (2 ^ i)| ≤ (8 * M1 + 32 * C0) * (N : ℝ) * lN ^ 2 := by
    have h1 := Finset.sum_le_sum hlg_term
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    -- Term A: ∑_{i ∈ S_lg} 8 * M1 * 2^i * lN^2 ≤ 8 * M1 * N * lN^2
    have hA : ∑ i ∈ S_lg, 8 * M1 * (2 : ℝ) ^ i * lN ^ 2 ≤ 8 * M1 * (N : ℝ) * lN ^ 2 := by
      have hpull : ∑ i ∈ S_lg, 8 * M1 * (2 : ℝ) ^ i * lN ^ 2 =
          (8 * M1 * lN ^ 2) * ∑ i ∈ S_lg, (2 : ℝ) ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hpull]
      have hpow_le : ∑ i ∈ S_lg, (2 : ℝ) ^ i ≤ (N : ℝ) := by
        have hsub : S_lg ⊆ (Finset.range N).filter (fun i => 2 ^ i < N / 2 + 1) := by
          intro i hi; simp only [S_lg, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
        have hN2 : ∑ i ∈ (Finset.range (N / 2 + 1)).filter (fun i => 2 ^ i < N / 2 + 1), (2 : ℝ) ^ i ≤
            2 * ((N / 2 + 1 : ℕ) : ℝ) := sum_two_pow_lt_le
        -- Even simpler: every i ∈ S_lg has 2*2^i ≤ N, so 2^i ≤ N/2, and ∑_{2^i ≤ N/2} 2^i ≤ N!
        by_cases hne : S_lg.Nonempty
        · set K := Nat.log 2 (N / 2)
          have hsubK : S_lg ⊆ Finset.range (K + 1) := by
            intro i hi
            have hle : 2 ^ i ≤ N / 2 := by have := (Finset.mem_filter.mp hi).2.1; omega
            have := Nat.le_log_of_pow_le (by norm_num) hle
            exact Finset.mem_range.mpr (by omega)
          have hs1 : ∑ i ∈ S_lg, (2 : ℝ) ^ i ≤ ∑ i ∈ Finset.range (K + 1), (2 : ℝ) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ => by positivity
          have hgeom : ∑ i ∈ Finset.range (K + 1), (2 : ℝ) ^ i = (2 : ℝ) ^ (K + 1) - 1 := by
            have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1); linarith
          have hK_le : 2 ^ K ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
          have hK_leR : (2 : ℝ) ^ (K + 1) ≤ (N : ℝ) := by
            have : 2 ^ (K + 1) ≤ N := by rw [pow_succ']; omega
            exact_mod_cast this
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
      have h0 : 0 ≤ 8 * M1 * lN ^ 2 := by positivity
      calc (8 * M1 * lN ^ 2) * ∑ i ∈ S_lg, (2 : ℝ) ^ i ≤ (8 * M1 * lN ^ 2) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le h0
        _ = 8 * M1 * (N : ℝ) * lN ^ 2 := by ring
    -- Term B: swap i and j, apply sum_VF_over_i_le and sum_two_pow_lt_le
    have hB : ∑ i ∈ S_lg, ∑ j ∈ (Finset.range N).filter (fun j : ℕ => i ≤ j ∧ 2 ^ j < N),
        VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) ≤ 32 * (N : ℝ) * lN ^ 2 := by
      have hVF_nn : ∀ j i : ℕ, 1 ≤ j → 0 ≤ VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) := by
        intro j i hj1
        apply div_nonneg _ (by positivity)
        unfold VF; dsimp only
        have hX2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1)
        have hl : 0 ≤ Real.log (2 * (2 : ℝ) ^ j) := Real.log_nonneg (by linarith)
        apply mul_nonneg (by positivity)
        apply add_nonneg
        · apply add_nonneg hl
          exact mul_nonneg (sq_nonneg _) (le_min zero_le_one (Real.sqrt_nonneg _))
        · apply Finset.sum_nonneg; intro m _
          apply mul_nonneg (sq_nonneg _)
          refine le_min zero_le_one (le_min (Real.sqrt_nonneg _) ?_)
          have hhi : 0 ≤ hiF (2 * (2 : ℝ) ^ j) m := by unfold hiF; positivity
          positivity
      -- Rewrite as sum over j ∈ (range N).filter (1 ≤ j ∧ 2^j < N) of sum over i
      have hswap : ∑ i ∈ S_lg, ∑ j ∈ (Finset.range N).filter (fun j : ℕ => i ≤ j ∧ 2 ^ j < N),
          VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) ≤
          ∑ j ∈ (Finset.range N).filter (fun j : ℕ => 1 ≤ j ∧ 2 ^ j < N),
            ∑ i ∈ (Finset.range (j + 1)).filter (fun i : ℕ => lN ^ 2 < (2 : ℝ) ^ i),
              VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) := by
        have hLHS_eq : ∑ i ∈ S_lg, ∑ j ∈ (Finset.range N).filter (fun j : ℕ => i ≤ j ∧ 2 ^ j < N),
            VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) =
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              if i ∈ S_lg ∧ i ≤ j ∧ 2 ^ j < N then
                VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) else 0 := by
          have hfilt : (Finset.range N).filter (fun i => i ∈ S_lg) = S_lg := by
            ext i; simp only [Finset.mem_filter, S_lg]; tauto
          conv_lhs => rw [← hfilt]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ S_lg
          · simp only [hi, true_and, ↓reduceIte]; rw [Finset.sum_filter]
          · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [hLHS_eq, Finset.sum_comm]
        have hRHS_eq : ∑ j ∈ (Finset.range N).filter (fun j : ℕ => 1 ≤ j ∧ 2 ^ j < N),
            ∑ i ∈ (Finset.range (j + 1)).filter (fun i : ℕ => lN ^ 2 < (2 : ℝ) ^ i),
              VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) =
            ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
              if (1 ≤ j ∧ 2 ^ j < N) ∧ (i ≤ j ∧ lN ^ 2 < (2 : ℝ) ^ i) then
                VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j hj => ?_
          by_cases h1 : 1 ≤ j ∧ 2 ^ j < N
          · simp only [h1, true_and, ↓reduceIte]
            rw [← Finset.sum_filter]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            constructor
            · rintro ⟨hi1, hi2⟩; exact ⟨by omega, ⟨by omega, hi2⟩⟩
            · rintro ⟨_, hi1, hi2⟩; exact ⟨by omega, hi2⟩
          · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [hRHS_eq]
        apply Finset.sum_le_sum; intro j _
        apply Finset.sum_le_sum; intro i _
        by_cases hcond : i ∈ S_lg ∧ i ≤ j ∧ 2 ^ j < N
        · have hi1 : 1 ≤ i := by
            have h2i : lN ^ 2 < (2 : ℝ) ^ i := (Finset.mem_filter.mp hcond.1).2.2
            have : (1 : ℝ) < (2 : ℝ) ^ i := by nlinarith
            by_contra h0; push Not at h0
            have hi0 : i = 0 := by omega
            subst hi0; norm_num at this
          have hcond2 : (1 ≤ j ∧ 2 ^ j < N) ∧ (i ≤ j ∧ lN ^ 2 < (2 : ℝ) ^ i) :=
            ⟨⟨by omega, hcond.2.2⟩, ⟨hcond.2.1, (Finset.mem_filter.mp hcond.1).2.2⟩⟩
          simp only [hcond, hcond2, and_self, ↓reduceIte, le_refl]
        · simp only [hcond, ↓reduceIte]
          split_ifs with h2
          · exact hVF_nn j i h2.1.1
          · exact le_refl 0
      refine hswap.trans ?_
      calc ∑ j ∈ (Finset.range N).filter (fun j : ℕ => 1 ≤ j ∧ 2 ^ j < N),
            ∑ i ∈ (Finset.range (j + 1)).filter (fun i : ℕ => lN ^ 2 < (2 : ℝ) ^ i),
              VF ((2 : ℝ) ^ j) ((2 : ℝ) ^ i) / (2 * (2 : ℝ) ^ i)
          ≤ ∑ j ∈ (Finset.range N).filter (fun j : ℕ => 1 ≤ j ∧ 2 ^ j < N), 16 * (2 : ℝ) ^ j * lN ^ 2 :=
            Finset.sum_le_sum fun j hj =>
              sum_VF_over_i_le hN (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
        _ = (16 * lN ^ 2) * ∑ j ∈ (Finset.range N).filter (fun j : ℕ => 1 ≤ j ∧ 2 ^ j < N), (2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ (16 * lN ^ 2) * ∑ j ∈ (Finset.range N).filter (fun j : ℕ => 2 ^ j < N), (2 : ℝ) ^ j := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => by simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩)
              fun _ _ _ => by positivity
        _ ≤ (16 * lN ^ 2) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left sum_two_pow_lt_le (by positivity)
        _ = 32 * (N : ℝ) * lN ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hB hC0_pos.le]
  linarith

end TriangleLogSavingSZ5

theorem Conjectures.TriangleLogSaving.SZ5 :
(
RiemannHypothesis →
let lo : ℝ → ℕ → ℝ := fun Y m =>
  2*Real.pi*Real.exp (-(1/2:ℝ)-(3/10:ℝ)/(m:ℝ))*Y^(1/(m:ℝ))
let hi : ℝ → ℕ → ℝ := fun Y m =>
  512*Real.pi*Real.exp ((Real.log 2+3/10)/(m:ℝ))*Y^(1/(m:ℝ))
let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y/6)⌉₊
let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
let J : ℝ → ℝ → ℝ := fun X H =>
  ∫ x in Set.Icc X (2*X), (ψ (x+H)-ψ x-H)^2
let V : ℝ → ℝ → ℝ := fun X H =>
 let l := Real.log (2*X)
 let T := X/H
 H*X*(l + l^2*min 1 (Real.sqrt (l^2/H)) +
   ∑ m ∈ idx (2*X), (l/(m:ℝ))^2*min 1
    (min (Real.sqrt (T/(lo X m/4))) (2*hi (2*X) m/T)))
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let R : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ico 1 k, z n*z (k-n)
let L : ℕ → ℕ → ℝ := fun N h =>
 ∑ t ∈ Finset.Icc 1 (2*h), (min t (2*h-t):ℝ)/(2*(h:ℝ))*R (N+1-t)
(∀ s : ℝ, 0 < s → s < 1 → ∃ C : ℝ, 0 < C ∧ ∀ B H : ℝ, 1 ≤ B → 1 ≤ H →
 let f : ℕ × ℕ → ℝ := fun p =>
   if H < (2:ℝ)^p.1 then 2/(2:ℝ)^p.2*min 1
     (((2:ℝ)^p.2*B/(2*(2:ℝ)^p.1))^s) else 0
 let q := if B ≤ H then (B/H)^s else 1+Real.log (B/H)
 Summable f ∧ q/C ≤ (∑' p, f p) ∧ (∑' p, f p) ≤ C*q) ∧
((∃ C : ℝ, 0 < C ∧ ∀ X H : ℝ, 2 ≤ X → 1 ≤ H → H ≤ X → J X H ≤ C*V X H) →
 ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
 (∑ i ∈ (Finset.range N).filter (fun i : ℕ => 2*2^i ≤ N), |L N (2^i)|) ≤
    C*(N:ℝ)*Real.log (2*(N:ℝ))^2)
) := fun _ => ⟨TriangleLogSavingSZ5.part1_sz5, TriangleLogSavingSZ5.part2_sz5⟩


import Mathlib

private lemma greedy_subset_recip :
    ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p) →
      ∀ T : ℝ, 0 ≤ T → T ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) →
        ∃ A ⊆ S, T - 1 ≤ ∑ p ∈ A, (1 : ℝ) / (p : ℝ) ∧ ∑ p ∈ A, (1 : ℝ) / (p : ℝ) ≤ T := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ T hT0 hTle
    simp only [Finset.sum_empty] at hTle
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩ <;> simp <;> linarith
  | insert p s hp ih =>
    intro hS T hT0 hTle
    have hp1 : 1 ≤ p := hS p (Finset.mem_insert_self p s)
    have hs1 : ∀ q ∈ s, 1 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hp] at hTle
    by_cases hle : T ≤ ∑ q ∈ s, (1 : ℝ) / (q : ℝ)
    · obtain ⟨A, hAs, hA1, hA2⟩ := ih hs1 T hT0 hle
      exact ⟨A, Finset.Subset.trans hAs (Finset.subset_insert p s), hA1, hA2⟩
    · have hp_inv : (1 : ℝ) / (p : ℝ) ≤ 1 := by
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        exact div_le_one_of_le₀ hpR (by linarith)
      refine ⟨s, Finset.subset_insert p s, ?_, ?_⟩ <;> linarith

private lemma my_log_add_one_le_harmonic (Y : ℕ) :
    Real.log ((Y : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ) := by
  induction Y with
  | zero =>
    simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdiv_pos : (0 : ℝ) < ((m : ℝ) + 2) / ((m : ℝ) + 1) := div_pos hm2 hm1
    have hlog_step : Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤
        ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hm2.ne' hm1.ne'] at hlog_step
    have hdiff : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = (1 : ℝ) / ((m : ℝ) + 1) := by
      field_simp [hm1.ne']
      ring
    rw [hdiff] at hlog_step
    have h2eq : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [h2eq]
    push_cast
    linarith

private lemma telescope_recip (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 2 Y, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) = 1 - (1 : ℝ) / (Y : ℝ) := by
  induction Y with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 2 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ih hm1]
      push_cast
      ring

private lemma euler_prime_reciprocal_lower (Y : ℕ) (hY : 2 ≤ Y) :
    Real.log (Real.log ((Y : ℝ) + 1)) - 1 ≤
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  classical
  let PY : Finset ℕ := (Finset.Icc 1 Y).filter Nat.Prime
  let E : Finset (PY → ℕ) := Fintype.piFinset (fun _ : PY => Finset.range (Y + 1))
  let φ : ℕ → (PY → ℕ) := fun n p => n.factorization p.1
  have hprod_eq : ∀ n ∈ Finset.Icc 1 Y, ∏ p : PY, (p.1 : ℕ) ^ (φ n p) = n := by
    intro n hn
    obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hpf_sub : n.primeFactors ⊆ PY := by
      intro p hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, le_trans hple hnY⟩, hpp⟩
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hsub_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) =
        ∏ p ∈ PY, p ^ (n.factorization p) := by
      refine Finset.prod_subset hpf_sub ?_
      intro p _ hp_not
      have h0 : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp_not
      rw [h0, pow_zero]
    calc
      ∏ p : PY, (p.1 : ℕ) ^ (φ n p) = ∏ p ∈ PY, p ^ (n.factorization p) :=
        Finset.prod_attach PY (fun p => p ^ (n.factorization p))
      _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := hsub_eq.symm
      _ = n := hfac
  have hφ_mem : ∀ n ∈ Finset.Icc 1 Y, φ n ∈ E := by
    intro n hn
    obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hpp : Nat.Prime p.1 := (Finset.mem_filter.mp p.2).2
    have hpow_dvd : p.1 ^ (n.factorization p.1) ∣ n := Nat.ordProj_dvd n p.1
    have hpow_le : p.1 ^ (n.factorization p.1) ≤ n := Nat.le_of_dvd (by omega) hpow_dvd
    have h2_le : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
      Nat.pow_le_pow_left hpp.two_le _
    have hlt : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
    dsimp [φ]
    omega
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 Y) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := hprod_eq n₁ hn₁
    have h2 := hprod_eq n₂ hn₂
    rw [heq] at h1
    exact h1.symm.trans h2
  have hinv_eq : ∀ n ∈ Finset.Icc 1 Y,
      (1 : ℝ) / (n : ℝ) = ∏ p : PY, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) := by
    intro n hn
    have hprodR : (n : ℝ) = ∏ p : PY, ((p.1 : ℝ) ^ (φ n p)) := by
      have h := hprod_eq n hn
      have hcast : ((∏ p : PY, (p.1 : ℕ) ^ (φ n p) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
      simpa [Nat.cast_prod, Nat.cast_pow] using hcast.symm
    rw [hprodR, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [one_div, inv_pow]
  have himg_sub : (Finset.Icc 1 Y).image φ ⊆ E := by
    intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact hφ_mem n hn
  have hharm_le_prod : ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ) ≤
      ∏ p : PY, ∑ k ∈ Finset.range (Y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k := by
    calc
      ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ Finset.Icc 1 Y, ∏ p : PY, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) :=
        Finset.sum_congr rfl hinv_eq
      _ = ∑ e ∈ (Finset.Icc 1 Y).image φ, ∏ p : PY, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
        (Finset.sum_image (f := fun e : PY → ℕ => ∏ p : PY, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p))
          (fun n₁ hn₁ n₂ hn₂ h => hφ_inj hn₁ hn₂ h)).symm
      _ ≤ ∑ e ∈ E, ∏ p : PY, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun e _ _ =>
          Finset.prod_nonneg (fun p _ => by positivity))
      _ = ∏ p : PY, ∑ k ∈ Finset.range (Y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k :=
        (Finset.prod_univ_sum (fun _ : PY => Finset.range (Y + 1))
          (fun p k => ((1 : ℝ) / (p.1 : ℝ)) ^ k)).symm
  have hgeom_le : ∀ p : PY,
      ∑ k ∈ Finset.range (Y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k ≤
        Real.exp ((1 : ℝ) / ((p.1 : ℝ) - 1)) := by
    intro p
    have hpp : Nat.Prime p.1 := (Finset.mem_filter.mp p.2).2
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpp.two_le
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) - 1 := by linarith
    have hr_lt1 : (1 : ℝ) / (p.1 : ℝ) < 1 := by
      rw [div_lt_one hp_pos]
      linarith
    have hr_ne1 : (1 : ℝ) / (p.1 : ℝ) ≠ 1 := ne_of_lt hr_lt1
    rw [geom_sum_eq hr_ne1]
    have h1 : (((1 : ℝ) / (p.1 : ℝ)) ^ (Y + 1) - 1) / ((1 : ℝ) / (p.1 : ℝ) - 1) =
        (1 - ((1 : ℝ) / (p.1 : ℝ)) ^ (Y + 1)) / (1 - (1 : ℝ) / (p.1 : ℝ)) := by
      rw [← neg_div_neg_eq]
      ring
    rw [h1]
    have h2 : (1 - ((1 : ℝ) / (p.1 : ℝ)) ^ (Y + 1)) / (1 - (1 : ℝ) / (p.1 : ℝ)) ≤
        1 / (1 - (1 : ℝ) / (p.1 : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : (0 : ℝ) ≤ ((1 : ℝ) / (p.1 : ℝ)) ^ (Y + 1) := by positivity
      linarith
    have h3 : 1 / (1 - (1 : ℝ) / (p.1 : ℝ)) = (1 : ℝ) / ((p.1 : ℝ) - 1) + 1 := by
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    calc
      (1 - ((1 : ℝ) / (p.1 : ℝ)) ^ (Y + 1)) / (1 - (1 : ℝ) / (p.1 : ℝ))
          ≤ 1 / (1 - (1 : ℝ) / (p.1 : ℝ)) := h2
      _ = (1 : ℝ) / ((p.1 : ℝ) - 1) + 1 := h3
      _ ≤ Real.exp ((1 : ℝ) / ((p.1 : ℝ) - 1)) := Real.add_one_le_exp _
  have hprod_le_exp : ∏ p : PY, ∑ k ∈ Finset.range (Y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k ≤
      Real.exp (∑ p ∈ PY, (1 : ℝ) / ((p : ℝ) - 1)) := by
    calc
      ∏ p : PY, ∑ k ∈ Finset.range (Y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k
          ≤ ∏ p : PY, Real.exp ((1 : ℝ) / ((p.1 : ℝ) - 1)) :=
        Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun k _ => by positivity))
          (fun p _ => hgeom_le p)
      _ = Real.exp (∑ p : PY, (1 : ℝ) / ((p.1 : ℝ) - 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ p ∈ PY, (1 : ℝ) / ((p : ℝ) - 1)) := by
        congr 1
        exact Finset.sum_attach PY (fun p => (1 : ℝ) / ((p : ℝ) - 1))
  have htail_le : ∑ p ∈ PY, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    have hPY_sub : PY ⊆ Finset.Icc 2 Y := by
      intro p hp
      obtain ⟨hIcc, hpp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpp.two_le, (Finset.mem_Icc.mp hIcc).2⟩
    have hnonneg : ∀ k ∈ Finset.Icc 2 Y,
        0 ≤ (1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ) := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hle : (1 : ℝ) / (k : ℝ) ≤ (1 : ℝ) / ((k : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    calc
      ∑ p ∈ PY, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ))
          ≤ ∑ k ∈ Finset.Icc 2 Y, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hPY_sub (fun k hk _ => hnonneg k hk)
      _ = 1 - (1 : ℝ) / (Y : ℝ) := telescope_recip Y (by omega)
      _ ≤ 1 := by
        have : (0 : ℝ) ≤ (1 : ℝ) / (Y : ℝ) := by positivity
        linarith
  have hsum_split : ∑ p ∈ PY, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ p ∈ PY, (1 : ℝ) / (p : ℝ) + ∑ p ∈ PY, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hlog_le : Real.log ((Y : ℝ) + 1) ≤ Real.exp (∑ p ∈ PY, (1 : ℝ) / (p : ℝ) + 1) := by
    calc
      Real.log ((Y : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ) :=
        my_log_add_one_le_harmonic Y
      _ ≤ ∏ p : PY, ∑ k ∈ Finset.range (Y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k := hharm_le_prod
      _ ≤ Real.exp (∑ p ∈ PY, (1 : ℝ) / ((p : ℝ) - 1)) := hprod_le_exp
      _ ≤ Real.exp (∑ p ∈ PY, (1 : ℝ) / (p : ℝ) + 1) := by
        refine Real.exp_le_exp.mpr ?_
        linarith
  have hlogY_pos : 0 < Real.log ((Y : ℝ) + 1) := by
    refine Real.log_pos ?_
    have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith
  have hlog2 := Real.log_le_log hlogY_pos hlog_le
  rw [Real.log_exp] at hlog2
  linarith

private lemma my_harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hlog_step : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤
          (m : ℝ) / ((m : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog_step
      have hdiff : (m : ℝ) / ((m : ℝ) + 1) - 1 = -((1 : ℝ) / ((m : ℝ) + 1)) := by
        field_simp [hm1_pos.ne']
        ring
      rw [hdiff] at hlog_step
      have hih := ih hm1
      push_cast
      linarith

private lemma totient_223092870 : Nat.totient 223092870 = 36495360 := by
  have hM : (223092870 : ℕ) = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23))))))) := by norm_num
  rw [hM]
  repeat' rw [Nat.totient_mul (by norm_num)]
  repeat' rw [Nat.totient_prime (by norm_num)]

private lemma prime_reciprocal_upper_sieve (Z : ℕ) (hZ : 1 ≤ Z) :
    ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (223092870 : ℝ) + ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + Real.log (Z : ℝ)) := by
  classical
  let M : ℕ := 223092870
  have hM_pos : 0 < M := by norm_num [M]
  let PZ : Finset ℕ := (Finset.Icc 1 Z).filter Nat.Prime
  let A : Finset ℕ := PZ.filter (fun p => p ≤ M)
  let B : Finset ℕ := PZ.filter (fun p => M < p)
  have hAB : PZ = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h : p ≤ M
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    omega
  have hsum_split : ∑ p ∈ PZ, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ A, (1 : ℝ) / (p : ℝ) + ∑ p ∈ B, (1 : ℝ) / (p : ℝ) := by
    rw [hAB, Finset.sum_union hAB_disj]
  have hA_le : ∑ p ∈ A, (1 : ℝ) / (p : ℝ) ≤ (M : ℝ) := by
    have hA_sub : A ⊆ Finset.Icc 1 M := by
      intro p hp
      obtain ⟨hpPZ, hpM⟩ := Finset.mem_filter.mp hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpPZ).1).1
      exact Finset.mem_Icc.mpr ⟨hp1, hpM⟩
    have hcard : A.card ≤ M := by
      calc
        A.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hA_sub
        _ = M := by simp
    have hterm : ∀ p ∈ A, (1 : ℝ) / (p : ℝ) ≤ 1 := by
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (hA_sub hp)).1
      have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      exact div_le_one_of_le₀ hpR (by linarith)
    calc
      ∑ p ∈ A, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ A, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) := by simp
      _ ≤ (M : ℝ) := by exact_mod_cast hcard
  have hB_le : ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤
      ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + Real.log (Z : ℝ)) := by
    by_cases hZM : Z ≤ M
    · have hB_emp : B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpPZ, hpM⟩ := Finset.mem_filter.mp hp
        have hpZ : p ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpPZ).1).2
        omega
      rw [hB_emp, Finset.sum_empty]
      have hlog_nonneg : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ)
      positivity
    · have hMZ : M < Z := by omega
      let Q : ℕ := Z / M
      have hQ1 : 1 ≤ Q := Nat.div_pos (by omega) hM_pos
      have hQZ : Q ≤ Z := Nat.div_le_self Z M
      let R : Finset ℕ := (Finset.range M).filter (fun r => Nat.Coprime M r)
      have hR_card : R.card = 36495360 := by
        change ((Finset.range M).filter (fun r => Nat.Coprime M r)).card = 36495360
        rw [← Nat.totient_eq_card_coprime M]
        exact totient_223092870
      let Block : ℕ → Finset ℕ := fun q => R.image (fun r => q * M + r)
      have hB_sub : B ⊆ (Finset.Icc 1 Q).biUnion Block := by
        intro p hp
        obtain ⟨hpPZ, hpM⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpIcc, hpp⟩ := Finset.mem_filter.mp hpPZ
        have hpZ : p ≤ Z := (Finset.mem_Icc.mp hpIcc).2
        let q := p / M
        let r := Nat.mod p M
        have hq1 : 1 ≤ q := Nat.div_pos (by omega) hM_pos
        have hqQ : q ≤ Q := Nat.div_le_div_right hpZ
        have hrM : r < M := Nat.mod_lt p hM_pos
        have hdivmod : q * M + r = p := by
          dsimp [q, r]
          rw [mul_comm]
          exact Nat.div_add_mod p M
        have hcop_pM : Nat.Coprime M p := by
          rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
          intro hdvd
          have hle : p ≤ M := Nat.le_of_dvd hM_pos hdvd
          omega
        have hcop_rM : Nat.Coprime M r := by
          rw [Nat.Coprime] at hcop_pM ⊢
          have hgcd : Nat.gcd M p = Nat.gcd M r := by
            rw [← hdivmod, mul_comm q M, Nat.gcd_mul_left_add_right]
          rw [← hgcd]
          exact hcop_pM
        refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrM, hcop_rM⟩, hdivmod⟩
      have hBlock_disj : Set.PairwiseDisjoint (Finset.Icc 1 Q : Set ℕ) Block := by
        intro q₁ _ q₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hn₁
        obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hn₂
        have hr1_lt : r₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hr2_lt : r₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have hqeq : q₁ = q₂ := by
          have h1 : (q₁ * M + r₁) / M = q₁ := by
            rw [mul_comm q₁ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr1_lt, Nat.add_zero]
          have h2 : (q₂ * M + r₂) / M = q₂ := by
            rw [mul_comm q₂ M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr2_lt, Nat.add_zero]
          rw [← h1, ← heq, h2]
        exact hne hqeq
      have hBlock_le : ∀ q ∈ Finset.Icc 1 Q,
          ∑ p ∈ Block q, (1 : ℝ) / (p : ℝ) ≤
            ((36495360 : ℝ) / (223092870 : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hinj : Set.InjOn (fun r => q * M + r) (R : Set ℕ) := by
          intro r₁ _ r₂ _ h
          exact Nat.add_left_cancel h
        have hsum_img : ∑ p ∈ Block q, (1 : ℝ) / (p : ℝ) =
            ∑ r ∈ R, (1 : ℝ) / ((q * M + r : ℕ) : ℝ) :=
          Finset.sum_image (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
            (fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h)
        rw [hsum_img]
        have hqM_pos : (0 : ℝ) < ((q * M : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_pos hq1 hM_pos)
        have hterm : ∀ r ∈ R, (1 : ℝ) / ((q * M + r : ℕ) : ℝ) ≤ (1 : ℝ) / ((q * M : ℕ) : ℝ) := by
          intro r _
          refine one_div_le_one_div_of_le hqM_pos ?_
          exact_mod_cast Nat.le_add_right (q * M) r
        calc
          ∑ r ∈ R, (1 : ℝ) / ((q * M + r : ℕ) : ℝ)
              ≤ ∑ _r ∈ R, (1 : ℝ) / ((q * M : ℕ) : ℝ) := Finset.sum_le_sum hterm
          _ = (R.card : ℝ) * ((1 : ℝ) / ((q * M : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((36495360 : ℝ) / (223092870 : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
            rw [hR_card, Nat.cast_mul]
            dsimp [M]
            ring
      calc
        ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
            ≤ ∑ p ∈ (Finset.Icc 1 Q).biUnion Block, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub (fun _ _ _ => by positivity)
        _ = ∑ q ∈ Finset.Icc 1 Q, ∑ p ∈ Block q, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_biUnion hBlock_disj
        _ ≤ ∑ q ∈ Finset.Icc 1 Q,
              ((36495360 : ℝ) / (223092870 : ℝ)) * ((1 : ℝ) / (q : ℝ)) :=
          Finset.sum_le_sum hBlock_le
        _ = ((36495360 : ℝ) / (223092870 : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + Real.log (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (my_harmonic_le_one_add_log Q hQ1) (by positivity)
        _ ≤ ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + Real.log (Z : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlog_le : Real.log (Q : ℝ) ≤ Real.log (Z : ℝ) :=
            Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast hQZ)
          linarith
  linarith

theorem Conjectures.Cuts.Refutef0b5d12032bdc05acd31c052 : ¬ (
by
  classical
  exact
    ∀ (r K : ℕ) (δ0 C0 : ℝ), 7 ≤ K → 0 < δ0 → δ0 ≤ 1/4 → 1 ≤ C0 →
      ∃ K1 : ℝ, 0 < K1 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x →
        ∀ (W Wp : ℕ → Finset ℕ) (ϑ : ℕ → ℝ),
          (∀ k ∈ Finset.Icc 7 K, W k ⊆ Wp k) →
          (∀ k ∈ Finset.Icc 7 (K-1), W k ⊆ W (k+1)) →
          (∀ k ∈ Finset.Icc 7 (K-1), Wp k ⊆ Wp (k+1)) →
          (∀ k ∈ Finset.Icc 7 K, ∀ p ∈ Wp k, Nat.Prime p ∧ Odd p ∧ ¬ ((p:ℤ) ∣ b) ∧ L^3 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (L^(1/2:ℝ))) →
          (∀ k ∈ Finset.Icc 7 K, |∑ p ∈ W k, 1/(p:ℝ) - ϑ k * L2| ≤ C0 * Real.log L2) →
          (∀ k ∈ Finset.Icc 7 K, (∑ p ∈ (Wp k).filter (fun p => p ∉ W k), 1/(p:ℝ)) ≤ C0 * Real.log L2) →
          (∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k) → (∀ k ∈ Finset.Icc 7 (K-1), ϑ k ≤ ϑ (k+1)) → ϑ K ≤ 1/2 →
          let varpi : ℕ := if Even b then 0 else 1
          let r' : ℕ := r - varpi
          varpi ≤ r →
          let Δ : ℕ → ℝ := fun k => if k = 7 then ϑ 7 else ϑ k - ϑ (k-1)
          let beta : ℝ := ∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r'+1)), if (∃ k : Finset.Icc 7 K, (k:ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i:ℕ) ≤ (k:ℕ) then n i else 0) then (Nat.factorial r' : ℝ) / ((∏ i : Finset.Icc 7 K, (Nat.factorial (n i) : ℝ)) * (Nat.factorial (r' - ∑ i : Finset.Icc 7 K, n i) : ℝ)) * (∏ i : Finset.Icc 7 K, (Δ (i:ℕ))^(n i)) * (1 - ϑ K)^(r' - ∑ i : Finset.Icc 7 K, n i) else 0
          let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
          let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
          let Mr : Finset ℕ → ℝ := fun S => ∑ d ∈ S, if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then rfun d / (d:ℝ) else 0
          let inG : ℕ → Prop := fun d => Squarefree d ∧ (∃ k ∈ Finset.Icc 7 K, (d.primeFactors.filter (fun p => p ∈ W k)).card ≥ k) ∧ (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors, p ∈ Wp K → p' ∈ Wp K → p < p' → 8 * Real.log (p:ℝ) ≤ Real.log (p':ℝ))
          let inU : ℕ → Prop := fun d => ∃ k ∈ Finset.Icc 7 K, (d.primeFactors.filter (fun p => p ∈ Wp k)).card ≥ k
          let err : ℝ := if r' = 0 then 0 else K1 * L2^(r'-1) * Real.log L2
          let main : ℝ := (1 / (2:ℝ)^varpi) * L2^r' / (Nat.factorial r' : ℝ)
          (beta - (r:ℝ) * δ0) * main - err ≤ Mr ((Finset.range (Nat.floor (Real.exp (L^(1-δ0))) + 1)).filter (fun e => inG e)) ∧
          Mr ((Finset.range (Nat.floor x + 1)).filter (fun e => inU e)) ≤ beta * main + err ∧
          Mr ((Finset.range (Nat.floor x + 1)).filter (fun e => ¬ inG e)) ≤ (1 - beta) * main + err
) := by
  classical
  intro hStmt
  let δ0 : ℝ := (1 : ℝ) / (100 * 24 * (500 : ℝ) ^ 8)
  have hδ0_pos : 0 < δ0 := by positivity
  have hδ0_le : δ0 ≤ 1 / 4 := by
    dsimp [δ0]
    norm_num
  obtain ⟨K1, hK1, x0, hx_all⟩ := hStmt 4 8 δ0 1 (by omega) hδ0_pos hδ0_le le_rfl
  let c0 : ℝ := (1 : ℝ) / (48 * (500 : ℝ) ^ 8)
  have hc0_pos : 0 < c0 := by positivity
  let M : ℝ := 223092870
  let T : ℝ := max (max 3 (max x0 (1000 * (M + 2)))) (96 * K1 / c0 + 1)
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hTx0 : x0 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hTM : 1000 * (M + 2) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hTK1 : 96 * K1 / c0 + 1 ≤ T := le_max_right _ _
  let L2 : ℝ := Real.exp T
  let L : ℝ := Real.exp L2
  let x : ℝ := Real.exp L
  have hL2_ge_T : T ≤ L2 := by
    dsimp [L2]
    linarith [Real.add_one_le_exp T]
  have hL_ge_L2 : L2 ≤ L := by
    dsimp [L]
    linarith [Real.add_one_le_exp L2]
  have hx_ge_L : L ≤ x := by
    dsimp [x]
    linarith [Real.add_one_le_exp L]
  have hx0_le : x0 ≤ x := le_trans hTx0 (le_trans hL2_ge_T (le_trans hL_ge_L2 hx_ge_L))
  have hL_eq : Real.log x = L := Real.log_exp L
  have hL2_eq : Real.log (Real.log x) = L2 := by rw [hL_eq]; exact Real.log_exp L2
  have hlogL2_eq : Real.log L2 = T := Real.log_exp T
  have hL2_pos : 0 < L2 := Real.exp_pos T
  have hL_pos : 0 < L := Real.exp_pos L2
  have hL_ge2 : 2 ≤ L := by linarith only [hT3, hL2_ge_T, hL_ge_L2]
  have hL3_ge2 : 2 ≤ L ^ 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL_ge2 3
    linarith only [hpow]
  -- Construct odd primes in (L^3, exp(L^(1/2))] with reciprocal sum >= (1/250) * L2
  let Y : ℕ := Nat.floor (Real.exp (L ^ (1 / 2 : ℝ)))
  let Z : ℕ := Nat.floor (L ^ 3)
  have hL_rpow : L ^ (1 / 2 : ℝ) = Real.exp (L2 / 2) := by
    dsimp [L]
    rw [← Real.exp_mul]
    congr 1
    ring
  have hY_ge2 : 2 ≤ Y := by
    refine Nat.le_floor ?_
    have h1 : (1 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
      rw [hL_rpow]
      linarith [Real.add_one_le_exp (L2 / 2)]
    linarith [Real.add_one_le_exp (L ^ (1 / 2 : ℝ))]
  have hZ_ge1 : 1 ≤ Z := Nat.le_floor (by push_cast; linarith only [hL3_ge2])
  have hLower_Y : L2 / 2 - 1 ≤ ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have h1 := euler_prime_reciprocal_lower Y hY_ge2
    have hY_gt : Real.exp (L ^ (1 / 2 : ℝ)) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog1 : L ^ (1 / 2 : ℝ) < Real.log ((Y : ℝ) + 1) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      exact hY_gt
    have hlog2 : L2 / 2 < Real.log (Real.log ((Y : ℝ) + 1)) := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (L2 / 2)])]
      rw [← hL_rpow]
      exact hlog1
    linarith
  have hUpper_Z : ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      M + ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + 3 * L2) := by
    have h1 := prime_reciprocal_upper_sieve Z hZ_ge1
    have hZ_le : (Z : ℝ) ≤ L ^ 3 := Nat.floor_le (by positivity)
    have hlogZ : Real.log (Z : ℝ) ≤ 3 * L2 := by
      calc
        Real.log (Z : ℝ) ≤ Real.log (L ^ 3) := Real.log_le_log (by exact_mod_cast hZ_ge1) hZ_le
        _ = 3 * Real.log L := by rw [Real.log_pow]; norm_num
        _ = 3 * L2 := by rw [Real.log_exp]
    have hfac : ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + Real.log (Z : ℝ)) ≤
        ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + 3 * L2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp [M]
    linarith
  let Pall : Finset ℕ := ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => L ^ 3 < (p : ℝ))
  have hPall_sum : (1 : ℝ) / 250 * L2 ≤ ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) := by
    have hsub : (Finset.Icc 1 Y).filter Nat.Prime ⊆
        ((Finset.Icc 1 Z).filter Nat.Prime) ∪ Pall := by
      intro p hp
      obtain ⟨hIcc, hpp⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_union]
      by_cases hgt : L ^ 3 < (p : ℝ)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hgt⟩)
      · left
        have hpZ : p ≤ Z := Nat.le_floor (le_of_not_gt hgt)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hpZ⟩, hpp⟩
    have hsum_le : ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) := by
      have hinter_nn : 0 ≤ ∑ p ∈ ((Finset.Icc 1 Z).filter Nat.Prime) ∩ Pall, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hui := Finset.sum_union_inter (s₁ := (Finset.Icc 1 Z).filter Nat.Prime) (s₂ := Pall)
        (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      have hsub_sum : ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ ((Finset.Icc 1 Z).filter Nat.Prime) ∪ Pall, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      linarith only [hsub_sum, hui, hinter_nn]
    have hratio : ((36495360 : ℝ) / (223092870 : ℝ)) * (1 + 3 * L2) ≤ 0.492 * L2 + 1 := by
      nlinarith
    linarith
  have hPall_ge1 : ∀ p ∈ Pall, 1 ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le
  obtain ⟨W8, hW8_sub, hW8_lo, hW8_hi⟩ :=
    greedy_subset_recip Pall hPall_ge1 ((1 : ℝ) / 250 * L2) (by positivity) hPall_sum
  have hW8_ge1 : ∀ p ∈ W8, 1 ≤ p := fun p hp => hPall_ge1 p (hW8_sub hp)
  have hW7_target : (1 : ℝ) / 500 * L2 ≤ ∑ p ∈ W8, (1 : ℝ) / (p : ℝ) := by
    have : (1 : ℝ) / 500 * L2 ≤ (1 : ℝ) / 250 * L2 - 1 := by linarith
    linarith
  obtain ⟨W7, hW7_sub, hW7_lo, hW7_hi⟩ :=
    greedy_subset_recip W8 hW8_ge1 ((1 : ℝ) / 500 * L2) (by positivity) hW7_target
  let W : ℕ → Finset ℕ := fun k => if k = 7 then W7 else W8
  let ϑ : ℕ → ℝ := fun k => if k = 7 then (1 : ℝ) / 500 else (1 : ℝ) / 250
  -- Apply hx_all
  have hSpec := hx_all x hx0_le (2 : ℤ) (by norm_num) (by norm_num; linarith) W W ϑ
  have h1_sub : ∀ k ∈ Finset.Icc 7 8, W k ⊆ W k := fun _ _ => Finset.Subset.refl _
  have h2_sub : ∀ k ∈ Finset.Icc 7 (8 - 1), W k ⊆ W (k + 1) := by
    intro k hk
    have hk7 : k = 7 := by
      have := Finset.mem_Icc.mp hk
      omega
    subst hk7
    simpa [W] using hW7_sub
  have h3_prime : ∀ k ∈ Finset.Icc 7 8, ∀ p ∈ W k,
      Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ (2 : ℤ)) ∧
        (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)) := by
    intro k _ p hp
    have hpPall : p ∈ Pall := by
      dsimp [W] at hp
      by_cases hk7 : k = 7
      · rw [ite_eq_left hk7] at hp
        exact hW8_sub (hW7_sub hp)
      · rw [ite_eq_right hk7] at hp
        exact hW8_sub hp
    obtain ⟨hpY, hp_gt⟩ := Finset.mem_filter.mp hpPall
    obtain ⟨hpIcc, hpp⟩ := Finset.mem_filter.mp hpY
    have hp_le_Y : p ≤ Y := (Finset.mem_Icc.mp hpIcc).2
    have hp_le_exp : (p : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ)) := by
      have h1 : (p : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hp_le_Y
      have h2 : (Y : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ)) := Nat.floor_le (by positivity)
      exact le_trans h1 h2
    have hp_gt2 : 2 < p := by
      have hgtR : (2 : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast hgtR
    have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
    have hp_ndvd2 : ¬ ((p : ℤ) ∣ (2 : ℤ)) := by
      intro hdvd
      have hdvdN : p ∣ 2 := Int.ofNat_dvd.mp hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvdN
      omega
    rw [hL_eq]
    exact ⟨hpp, hp_odd, hp_ndvd2, hp_gt, hp_le_exp⟩
  have h4_approx : ∀ k ∈ Finset.Icc 7 8,
      |∑ p ∈ W k, 1 / (p : ℝ) - ϑ k * Real.log (Real.log x)| ≤ 1 * Real.log (Real.log (Real.log x)) := by
    intro k _
    rw [hL2_eq, hlogL2_eq, one_mul, abs_le]
    dsimp [W, ϑ]
    by_cases hk7 : k = 7
    · rw [ite_eq_left hk7, ite_eq_left hk7]
      constructor <;> linarith
    · rw [ite_eq_right hk7, ite_eq_right hk7]
      constructor <;> linarith
  have h5_diff : ∀ k ∈ Finset.Icc 7 8,
      (∑ p ∈ (W k).filter (fun p => p ∉ W k), 1 / (p : ℝ)) ≤ 1 * Real.log (Real.log (Real.log x)) := by
    intro k _
    have hemp : (W k).filter (fun p => p ∉ W k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact h2 h1
    rw [hemp, Finset.sum_empty, hL2_eq, hlogL2_eq]
    linarith
  have h6_th0 : ∀ k ∈ Finset.Icc 7 8, 0 ≤ ϑ k := by
    intro k _
    dsimp [ϑ]
    split_ifs <;> norm_num
  have h7_thmono : ∀ k ∈ Finset.Icc 7 (8 - 1), ϑ k ≤ ϑ (k + 1) := by
    intro k hk
    have hk7 : k = 7 := by
      have := Finset.mem_Icc.mp hk
      omega
    subst hk7
    norm_num [ϑ]
  have h8_thK : ϑ 8 ≤ 1 / 2 := by norm_num [ϑ]
  have h9_varpi : (if Even (2 : ℤ) then 0 else 1) ≤ 4 := by
    have hev : Even (2 : ℤ) := ⟨1, rfl⟩
    rw [ite_eq_left hev]
    omega
  have hConj1 := (hSpec h1_sub h2_sub h2_sub h3_prime h4_approx h5_diff h6_th0 h7_thmono h8_thK h9_varpi).1
  -- Evaluate varpi = 0, r' = 4, beta >= 1/(24*500^8), Mr = 0
  have hev2 : Even (2 : ℤ) := ⟨1, rfl⟩
  dsimp only at hConj1
  rw [ite_eq_left hev2] at hConj1
  simp only [Nat.sub_zero, pow_zero, div_one, one_mul, hL2_eq, hlogL2_eq] at hConj1
  -- Lower bound beta
  let Δ : ℕ → ℝ := fun k => if k = 7 then ϑ 7 else ϑ k - ϑ (k - 1)
  have hΔ_val : ∀ k ∈ Finset.Icc 7 8, Δ k = (1 : ℝ) / 500 := by
    intro k hk
    have := Finset.mem_Icc.mp hk
    have hcases : k = 7 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl <;> norm_num [Δ, ϑ]
  let fBeta : (Finset.Icc 7 8 → ℕ) → ℝ := fun n =>
    if (∃ k : Finset.Icc 7 8, (k : ℕ) ≤ ∑ i : Finset.Icc 7 8, if (i : ℕ) ≤ (k : ℕ) then n i else 0)
    then (Nat.factorial 4 : ℝ) / ((∏ i : Finset.Icc 7 8, (Nat.factorial (n i) : ℝ)) *
      (Nat.factorial (4 - ∑ i : Finset.Icc 7 8, n i) : ℝ)) *
      (∏ i : Finset.Icc 7 8, (Δ (i : ℕ)) ^ (n i)) * (1 - ϑ 8) ^ (4 - ∑ i : Finset.Icc 7 8, n i)
    else 0
  have hfBeta_nonneg : ∀ n, 0 ≤ fBeta n := by
    intro n
    change 0 ≤ if (∃ k : Finset.Icc 7 8, (k : ℕ) ≤ ∑ i : Finset.Icc 7 8, if (i : ℕ) ≤ (k : ℕ) then n i else 0)
      then (Nat.factorial 4 : ℝ) / ((∏ i : Finset.Icc 7 8, (Nat.factorial (n i) : ℝ)) *
        (Nat.factorial (4 - ∑ i : Finset.Icc 7 8, n i) : ℝ)) *
        (∏ i : Finset.Icc 7 8, (Δ (i : ℕ)) ^ (n i)) * (1 - ϑ 8) ^ (4 - ∑ i : Finset.Icc 7 8, n i)
      else 0
    by_cases hcond : ∃ k : Finset.Icc 7 8,
        (k : ℕ) ≤ ∑ i : Finset.Icc 7 8, if (i : ℕ) ≤ (k : ℕ) then n i else 0
    · rw [ite_eq_left hcond]
      have hΔnn : ∀ i : Finset.Icc 7 8, 0 ≤ Δ (i : ℕ) := by
        intro i
        rw [hΔ_val i.1 i.2]
        norm_num
      have h1m : 0 ≤ 1 - ϑ 8 := by norm_num [ϑ]
      have hprod1 : 0 ≤ ∏ i : Finset.Icc 7 8, (Δ (i : ℕ)) ^ (n i) :=
        Finset.prod_nonneg (fun i _ => pow_nonneg (hΔnn i) _)
      have hprod2 : 0 ≤ ∏ i : Finset.Icc 7 8, (Nat.factorial (n i) : ℝ) :=
        Finset.prod_nonneg (fun i _ => by positivity)
      positivity
    · rw [ite_eq_right hcond]
  let n0 : Finset.Icc 7 8 → ℕ := fun _ => 4
  have hn0_mem : n0 ∈ Fintype.piFinset (fun _ : Finset.Icc 7 8 => Finset.range (4 + 1)) := by
    rw [Fintype.mem_piFinset]
    intro _
    simp [n0]
  have hcard_78 : (Finset.Icc 7 8).card = 2 := by decide
  have hsum_n0 : ∑ i : Finset.Icc 7 8, n0 i = 8 := by
    simp [n0, Finset.sum_const, hcard_78]
  have hn0_cond : ∃ k : Finset.Icc 7 8,
      (k : ℕ) ≤ ∑ i : Finset.Icc 7 8, if (i : ℕ) ≤ (k : ℕ) then n0 i else 0 := by
    refine ⟨⟨8, by decide⟩, ?_⟩
    have hle8 : ∀ i : Finset.Icc 7 8, (i : ℕ) ≤ 8 := fun i => (Finset.mem_Icc.mp i.2).2
    have hsum_eq : ∑ i : Finset.Icc 7 8, (if (i : ℕ) ≤ 8 then n0 i else 0) =
        ∑ i : Finset.Icc 7 8, n0 i := by
      refine Finset.sum_congr rfl fun i _ => ite_eq_left (hle8 i)
    rw [hsum_eq, hsum_n0]
  have hfBeta_n0 : fBeta n0 = (1 : ℝ) / (24 * (500 : ℝ) ^ 8) := by
    change (if (∃ k : Finset.Icc 7 8, (k : ℕ) ≤ ∑ i : Finset.Icc 7 8, if (i : ℕ) ≤ (k : ℕ) then n0 i else 0)
      then (Nat.factorial 4 : ℝ) / ((∏ i : Finset.Icc 7 8, (Nat.factorial (n0 i) : ℝ)) *
        (Nat.factorial (4 - ∑ i : Finset.Icc 7 8, n0 i) : ℝ)) *
        (∏ i : Finset.Icc 7 8, (Δ (i : ℕ)) ^ (n0 i)) * (1 - ϑ 8) ^ (4 - ∑ i : Finset.Icc 7 8, n0 i)
      else 0) = _
    rw [ite_eq_left hn0_cond, hsum_n0]
    have hsub0 : 4 - 8 = 0 := by omega
    rw [hsub0, pow_zero, mul_one]
    have hprod_fac : ∏ i : Finset.Icc 7 8, (Nat.factorial (n0 i) : ℝ) = (24 : ℝ) ^ 2 := by
      have : ∀ i : Finset.Icc 7 8, (Nat.factorial (n0 i) : ℝ) = 24 := by
        intro _
        dsimp [n0]
        norm_num [Nat.factorial]
      rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hcard_78]
    have hprod_Δ : ∏ i : Finset.Icc 7 8, (Δ (i : ℕ)) ^ (n0 i) = ((1 : ℝ) / 500) ^ 8 := by
      have : ∀ i : Finset.Icc 7 8, (Δ (i : ℕ)) ^ (n0 i) = ((1 : ℝ) / 500) ^ 4 := by
        intro i
        rw [hΔ_val i.1 i.2]
      rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hcard_78]
      ring
    rw [hprod_fac, hprod_Δ]
    norm_num [Nat.factorial]
  have hbeta_ge : (1 : ℝ) / (24 * (500 : ℝ) ^ 8) ≤
      ∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 8 => Finset.range (4 + 1)), fBeta n := by
    rw [← hfBeta_n0]
    exact Finset.single_le_sum (fun n _ => hfBeta_nonneg n) hn0_mem
  -- Show RHS Mr(...) = 0 polymorphically over any DecidablePred
  have hMr_zero : ∀ (S : Finset ℕ) (f : ℕ → ℝ)
      [DecidablePred (fun d : ℕ => 1 ≤ d ∧ ArithmeticFunction.cardFactors d = 4)],
      (∀ e ∈ S, ∃ k ∈ Finset.Icc 7 8, (e.primeFactors.filter (fun p => p ∈ W k)).card ≥ k) →
      (∑ d ∈ S, if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = 4 then f d else 0) = 0 := by
    intro S f _ hS
    refine Finset.sum_eq_zero fun d hd => ?_
    refine ite_eq_right ?_
    rintro ⟨_, hcf⟩
    obtain ⟨k, hk, hcard_ge⟩ := hS d hd
    have hk7 : 7 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle1 : (d.primeFactors.filter (fun p => p ∈ W k)).card ≤ d.primeFactors.card :=
      Finset.card_filter_le _ _
    have hle2 : d.primeFactors.card ≤ ArithmeticFunction.cardFactors d := by
      rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors]
      exact List.toFinset_card_le d.primeFactorsList
    omega
  have hConj_le0 :
      (((∑ x ∈ Fintype.piFinset (fun _ : Finset.Icc 7 8 => Finset.range (4 + 1)),
            if ∃ k : Finset.Icc 7 8, (k : ℕ) ≤ ∑ i : Finset.Icc 7 8, if (i : ℕ) ≤ (k : ℕ) then x i else 0 then
              (Nat.factorial 4 : ℝ) / ((∏ i : Finset.Icc 7 8, (Nat.factorial (x i) : ℝ)) *
                (Nat.factorial (4 - ∑ i : Finset.Icc 7 8, x i) : ℝ)) *
                (∏ i : Finset.Icc 7 8, (if (i : ℕ) = 7 then ϑ 7 else ϑ (i : ℕ) - ϑ ((i : ℕ) - 1)) ^ x i) *
                (1 - ϑ 8) ^ (4 - ∑ i : Finset.Icc 7 8, x i)
            else 0) -
          (4 : ℝ) * δ0) * (L2 ^ 4 / (Nat.factorial 4 : ℝ)) -
        (if (4 : ℕ) = 0 then 0 else K1 * L2 ^ (4 - 1) * T)) ≤ 0 := by
    refine le_trans hConj1 (le_of_eq (hMr_zero _ _ ?_))
    intro e he
    exact (Finset.mem_filter.mp he).2.2.1
  have hbeta_eq :
      (∑ x ∈ Fintype.piFinset (fun _ : Finset.Icc 7 8 => Finset.range (4 + 1)),
        if ∃ k : Finset.Icc 7 8, (k : ℕ) ≤ ∑ i : Finset.Icc 7 8, if (i : ℕ) ≤ (k : ℕ) then x i else 0 then
          (Nat.factorial 4 : ℝ) / ((∏ i : Finset.Icc 7 8, (Nat.factorial (x i) : ℝ)) *
            (Nat.factorial (4 - ∑ i : Finset.Icc 7 8, x i) : ℝ)) *
            (∏ i : Finset.Icc 7 8, (if (i : ℕ) = 7 then ϑ 7 else ϑ (i : ℕ) - ϑ ((i : ℕ) - 1)) ^ x i) *
            (1 - ϑ 8) ^ (4 - ∑ i : Finset.Icc 7 8, x i)
        else 0) =
      ∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 8 => Finset.range (4 + 1)), fBeta n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rfl
  rw [hbeta_eq, ite_eq_right (by norm_num : ¬ ((4 : ℕ) = 0))] at hConj_le0
  -- Combine into contradiction (using only clean hypotheses, avoiding whnf on huge terms)
  have hbeta_sub : c0 ≤
      (∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 8 => Finset.range (4 + 1)), fBeta n) -
        (4 : ℝ) * δ0 := by
    have hcd : c0 + (4 : ℝ) * δ0 ≤ (1 : ℝ) / (24 * (500 : ℝ) ^ 8) := by
      dsimp [c0, δ0]
      norm_num
    exact le_sub_iff_add_le.mpr (le_trans hcd hbeta_ge)
  have hL2_sq : T ^ 2 / 4 ≤ L2 := by
    have hhalf : T / 2 ≤ Real.exp (T / 2) := by linarith only [Real.add_one_le_exp (T / 2)]
    have hT2_nn : 0 ≤ T / 2 := by linarith only [hT3]
    have hsq : (T / 2) ^ 2 ≤ (Real.exp (T / 2)) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hhalf hhalf hT2_nn (Real.exp_pos _).le
    have hexp_eq : (Real.exp (T / 2)) ^ 2 = L2 := by
      dsimp [L2]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hq : (T / 2) ^ 2 = T ^ 2 / 4 := by ring
    linarith only [hsq, hexp_eq, hq]
  have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  have h4m1 : (4 : ℕ) - 1 = 3 := by norm_num
  rw [hfac4, h4m1] at hConj_le0
  have hmain_pos : 0 < L2 ^ 4 / 24 := by positivity
  have h1 : c0 * (L2 ^ 4 / 24) - K1 * L2 ^ 3 * T ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hbeta_sub hmain_pos.le
    linarith only [hConj_le0, hmul]
  have h2 : L2 ^ 3 * (c0 / 24 * L2 - K1 * T) ≤ 0 := by
    have hrew : L2 ^ 3 * (c0 / 24 * L2 - K1 * T) = c0 * (L2 ^ 4 / 24) - K1 * L2 ^ 3 * T := by ring
    linarith only [h1, hrew]
  have h3 : c0 / 24 * L2 - K1 * T ≤ 0 :=
    nonpos_of_mul_nonpos_right h2 (pow_pos hL2_pos 3)
  have h4 : c0 / 96 * T ^ 2 - K1 * T ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hL2_sq (by positivity : (0 : ℝ) ≤ c0 / 24)
    have hrew : c0 / 24 * (T ^ 2 / 4) = c0 / 96 * T ^ 2 := by ring
    linarith only [h3, hmul, hrew]
  have h5 : 0 < T * (c0 / 96 * T - K1) := by
    have hT_pos : 0 < T := by linarith only [hT3]
    have hcoeff : K1 < c0 / 96 * T := by
      have hlt : 96 * K1 / c0 < T := by linarith only [hTK1]
      have hmul : 96 * K1 < T * c0 := (div_lt_iff₀ hc0_pos).mp hlt
      have hrew0 : c0 / 96 * T = T * c0 / 96 := by ring
      rw [hrew0, lt_div_iff₀ (by norm_num : (0 : ℝ) < 96)]
      linarith only [hmul]
    exact mul_pos hT_pos (by linarith only [hcoeff])
  have hrew2 : T * (c0 / 96 * T - K1) = c0 / 96 * T ^ 2 - K1 * T := by ring
  linarith only [h4, h5, hrew2]

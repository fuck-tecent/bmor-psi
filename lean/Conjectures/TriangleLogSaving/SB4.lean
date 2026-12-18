import Mathlib

private lemma sq_succ_gt {M : ℕ} : 2 * M < (M + 1) ^ 2 := by
  have h : (M + 1) ^ 2 = M ^ 2 + 2 * M + 1 := by ring
  rw [h]
  omega

private lemma factor_high_unique {M m : ℕ} (hm : m ≤ 2 * M)
    (f : Fin (m - 1) → Fin (m + 1))
    (hprod : (∏ i : Fin (m - 1), (i.val + 2) ^ (f i).val) = m)
    {i : Fin (m - 1)} (hi : (f i).val ≠ 0) (hhigh : M < i.val + 2) :
    (f i).val = 1 ∧ (∀ j, j ≠ i → (f j).val = 0) ∧ m = i.val + 2 := by
  let g : Fin (m - 1) → ℕ := fun j => (j.val + 2) ^ (f j).val
  have hprod_g : (∏ j : Fin (m - 1), g j) = m := by
    simpa [g] using hprod
  have hg_ge1 : ∀ j ∈ (Finset.univ : Finset (Fin (m - 1))), 1 ≤ g j := by
    intro j _
    dsimp [g]
    exact Nat.one_le_pow _ _ (by have := j.isLt; omega)
  have hle_prod : g i ≤ ∏ j : Fin (m - 1), g j :=
    Finset.single_le_prod (s := Finset.univ) (f := g) hg_ge1 (Finset.mem_univ i)
  have hle_m : g i ≤ m := by
    rwa [hprod_g] at hle_prod
  have hv1 : (f i).val = 1 := by
    have hvpos : 0 < (f i).val := by omega
    by_contra hvne
    have hv2 : 2 ≤ (f i).val := by omega
    have hb2le : (i.val + 2) ^ 2 ≤ g i := by
      dsimp [g]
      exact Nat.pow_le_pow_right (by omega : 0 < i.val + 2) hv2
    have hbgt : 2 * M < (i.val + 2) ^ 2 := by
      have hmi : M + 1 ≤ i.val + 2 := by omega
      have hsq : (M + 1) ^ 2 ≤ (i.val + 2) ^ 2 := by
        exact pow_le_pow_left₀ (Nat.zero_le _) hmi 2
      exact lt_of_lt_of_le sq_succ_gt hsq
    omega
  have hzero : ∀ j, j ≠ i → (f j).val = 0 := by
    intro j hji
    by_contra hjne
    have hjpos : 0 < (f j).val := by omega
    have hgj_ge : j.val + 2 ≤ g j := by
      dsimp [g]
      calc j.val + 2 = (j.val + 2) ^ 1 := by rw [pow_one]
        _ ≤ (j.val + 2) ^ (f j).val :=
          Nat.pow_le_pow_right (by omega : 0 < j.val + 2) (by omega)
    have hjmem : j ∈ (Finset.univ : Finset (Fin (m - 1))).erase i := by
      simp [hji]
    have hrest_ge : g j ≤ ∏ k ∈ (Finset.univ : Finset (Fin (m - 1))).erase i, g k := by
      apply Finset.single_le_prod (s := (Finset.univ : Finset (Fin (m - 1))).erase i)
      · intro k hk
        exact hg_ge1 k (Finset.mem_univ k)
      · exact hjmem
    have hmulprod : g i * g j ≤ m := by
      have hsplit : g i * (∏ k ∈ (Finset.univ : Finset (Fin (m - 1))).erase i, g k) =
          ∏ k : Fin (m - 1), g k := by
        simpa using Finset.mul_prod_erase (Finset.univ : Finset (Fin (m - 1))) g
          (Finset.mem_univ i)
      have hle : g i * g j ≤ g i * (∏ k ∈ (Finset.univ : Finset (Fin (m - 1))).erase i, g k) :=
        Nat.mul_le_mul_left (g i) hrest_ge
      rw [hsplit, hprod_g] at hle
      exact hle
    have hgi : g i = i.val + 2 := by
      dsimp [g]
      rw [hv1, pow_one]
    have hmulgt : 2 * M < g i * g j := by
      have hj2 : 2 ≤ j.val + 2 := by omega
      have h1 : (i.val + 2) * 2 ≤ (i.val + 2) * (j.val + 2) :=
        Nat.mul_le_mul_left (i.val + 2) hj2
      have h2 : (i.val + 2) * (j.val + 2) ≤ g i * g j := by
        rw [hgi]
        exact Nat.mul_le_mul_left (i.val + 2) hgj_ge
      have h3 : 2 * M < 2 * (i.val + 2) := by omega
      have h4 : 2 * (i.val + 2) = (i.val + 2) * 2 := by ring
      omega
    omega
  have hm_eq : m = i.val + 2 := by
    have hsplit : g i * (∏ k ∈ (Finset.univ : Finset (Fin (m - 1))).erase i, g k) =
        ∏ k : Fin (m - 1), g k := by
      simpa using Finset.mul_prod_erase (Finset.univ : Finset (Fin (m - 1))) g
        (Finset.mem_univ i)
    have hrest1 : (∏ k ∈ (Finset.univ : Finset (Fin (m - 1))).erase i, g k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hki : k ≠ i := by simpa using (Finset.mem_erase.mp hk).1
      dsimp [g]
      rw [hzero k hki, pow_zero]
    have hgi : g i = i.val + 2 := by
      dsimp [g]
      rw [hv1, pow_one]
    calc
      m = ∏ k : Fin (m - 1), g k := hprod_g.symm
      _ = g i * (∏ k ∈ (Finset.univ : Finset (Fin (m - 1))).erase i, g k) := hsplit.symm
      _ = g i * 1 := by rw [hrest1]
      _ = i.val + 2 := by rw [hgi, mul_one]
  exact ⟨hv1, hzero, hm_eq⟩

theorem Conjectures.TriangleLogSaving.SB4 :
    let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
      if n = 0 then 0 else
       ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
         (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
         ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
    let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
    let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
      ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
    let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
      ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
    ∀ (M : ℕ) (P Q : ℕ → Bool) (C θ : ℝ), 1 ≤ M → 1 ≤ C → 0 < θ → θ < 1/4 →
      (∀ n : ℕ, n ≤ M → Q n = P n) → (∀ n : ℕ, M < n → ¬ P n) →
      let J := (Finset.Ioc M (2*M)).filter (fun n => Q n)
      let B : ℕ → ℝ := fun n => A P n + ((J.filter (fun k => k ≤ n)).card : ℝ)
      (∀ n ∈ Finset.Icc 1 (2*M), A Q n = B n) ∧
      ((∀ x : ℝ, 1 ≤ x → x ≤ 2*(M:ℝ) → |A Q x - x| ≤ C*x^θ) ↔
       (∀ n ∈ Finset.Icc 1 (2*M), |B n - (n:ℝ)| ≤ C*(n:ℝ)^θ ∧
         (n < 2*M → |B n - ((n:ℝ)+1)| ≤ C*((n:ℝ)+1)^θ))) ∧
      S (L Q) (2*M) - S (L P) (2*M) =
        2 * ∑ n ∈ J, Real.log n * ∑ a ∈ Finset.Icc 1 (2*M-n), (L P a - 1) := by
  intro d A L S M P Q C θ hM hC hθ0 hθ1 hPQ hPmax J B
  classical
  have hd_step : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * M →
      d Q m = d P m + (if m ∈ J then 1 else 0) := by
    intro m hm1 hm2
    let FQ : Finset (Fin (m - 1) → Fin (m + 1)) :=
      (Finset.univ : Finset (Fin (m - 1) → Fin (m + 1))).filter (fun f =>
        (∏ i : Fin (m - 1), (i.val + 2) ^ (f i).val) = m ∧
        ∀ i, (f i).val ≠ 0 → Q (i.val + 2))
    let FP : Finset (Fin (m - 1) → Fin (m + 1)) :=
      (Finset.univ : Finset (Fin (m - 1) → Fin (m + 1))).filter (fun f =>
        (∏ i : Fin (m - 1), (i.val + 2) ^ (f i).val) = m ∧
        ∀ i, (f i).val ≠ 0 → P (i.val + 2))
    have hdQ : d Q m = FQ.card := by
      dsimp only [d, FQ]
      rw [if_neg (by omega : m ≠ 0)]
    have hdP : d P m = FP.card := by
      dsimp only [d, FP]
      rw [if_neg (by omega : m ≠ 0)]
    have hQ_of_P : ∀ i : Fin (m - 1), P (i.val + 2) → Q (i.val + 2) := by
      intro i hPi
      have hle : i.val + 2 ≤ M := by
        by_contra hgt
        exact hPmax (i.val + 2) (by omega) hPi
      rw [hPQ (i.val + 2) hle]
      exact hPi
    by_cases hmM : m ≤ M
    · have hJnot : m ∉ J := by
        simp [J, Finset.mem_Ioc]
        omega
      have hsets : FQ = FP := by
        ext f
        simp only [FQ, FP, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp, hq⟩
          refine ⟨hp, fun i hi => ?_⟩
          have hbase : i.val + 2 ≤ M := by
            have hiLt := i.isLt
            omega
          have hqi : Q (i.val + 2) := hq i hi
          have hqp := hPQ (i.val + 2) hbase
          simpa [hqp] using hqi
        · rintro ⟨hp, hpr⟩
          refine ⟨hp, fun i hi => ?_⟩
          exact hQ_of_P i (hpr i hi)
      rw [hdQ, hdP, hsets, if_neg hJnot]
      omega
    · have hmMgt : M < m := by omega
      have hm2 : m ≤ 2 * M := hm2
      by_cases hmem : m ∈ J
      · have hmemIoc : m ∈ Finset.Ioc M (2 * M) := (Finset.mem_filter.mp hmem).1
        have hQm : Q m := (Finset.mem_filter.mp hmem).2
        have hPm : ¬ P m := hPmax m hmMgt
        have hmge2 : 2 ≤ m := by
          have hIM : 1 ≤ M := hM
          omega
        let idx : Fin (m - 1) := ⟨m - 2, by omega⟩
        let f0 : Fin (m - 1) → Fin (m + 1) := fun i =>
          if i = idx then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hidx : idx.val + 2 = m := by dsimp [idx]; omega
        have hf0_prod : (∏ i : Fin (m - 1), (i.val + 2) ^ (f0 i).val) = m := by
          rw [Finset.prod_eq_single idx]
          · dsimp [f0]
            simp [idx, hidx]
          · intro b _ hb
            dsimp [f0]
            simp [hb]
          · intro h
            simp at h
        have hf0_Q : f0 ∈ FQ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_prod, ?_⟩
          intro i hi
          have hieq : i = idx := by
            by_contra hne
            dsimp [f0] at hi
            simp [hne] at hi
          subst hieq
          simpa [hidx] using hQm
        have hf0_notP : f0 ∉ FP := by
          intro hmemFP
          have h2 := Finset.mem_filter.mp hmemFP
          have hcond := h2.2.2 idx (by dsimp [f0]; simp)
          exact hPm (by simpa [hidx] using hcond)
        have hFQ_eq : FQ = insert f0 FP := by
          ext f
          simp only [FQ, FP, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · rintro ⟨hp, hq⟩
            by_cases hfall : ∀ i : Fin (m - 1), (f i).val ≠ 0 → P (i.val + 2)
            · exact Or.inr ⟨hp, hfall⟩
            · left
              push_neg at hfall
              rcases hfall with ⟨i, hi, hiP⟩
              have hhigh : M < i.val + 2 := by
                by_contra hle
                have hqi : Q (i.val + 2) := hq i hi
                have hqp := hPQ (i.val + 2) (by omega)
                simp [hqp] at hqi
                exact hiP hqi
              have hcl := factor_high_unique hm2 f hp hi hhigh
              obtain ⟨hv1, hzero, hm_eq⟩ := hcl
              have hi_idx : i = idx := by
                apply Fin.ext
                dsimp [idx]
                omega
              funext j
              by_cases hji : j = i
              · subst hji
                apply Fin.ext
                have hv1' : (f idx).val = 1 := by simpa [hi_idx] using hv1
                rw [hi_idx]
                dsimp [f0]
                simp [hv1']
              · apply Fin.ext
                have hjne_idx : j ≠ idx := by
                  intro h; apply hji; rw [h, hi_idx]
                have hzeroj := hzero j hji
                dsimp [f0]
                simp [hjne_idx, hzeroj]
          · rintro (hf0 | hfP)
            · subst hf0
              exact ⟨hf0_prod, fun i hi => by
                have hieq : i = idx := by
                  by_contra hne
                  dsimp [f0] at hi
                  simp [hne] at hi
                subst hieq
                simpa [hidx] using hQm⟩
            · refine ⟨hfP.1, fun i hi => hQ_of_P i (hfP.2 i hi)⟩
        have hcard : FQ.card = FP.card + 1 := by
          rw [hFQ_eq, Finset.card_insert_of_notMem hf0_notP]
        rw [hdQ, hdP, hcard, if_pos hmem]
      · have hmIoc : m ∈ Finset.Ioc M (2 * M) := Finset.mem_Ioc.mpr ⟨hmMgt, hm2⟩
        have hQm : ¬ Q m := by
          intro hq
          apply hmem
          exact Finset.mem_filter.mpr ⟨hmIoc, hq⟩
        have hsets : FQ = FP := by
          ext f
          simp only [FQ, FP, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hp, hq⟩
            refine ⟨hp, fun i hi => ?_⟩
            by_contra hiP
            have hhigh : M < i.val + 2 := by
              by_contra hle
              have hqi : Q (i.val + 2) := hq i hi
              have hqp := hPQ (i.val + 2) (by omega)
              simp [hqp] at hqi
              exact hiP hqi
            have hcl := factor_high_unique hm2 f hp hi hhigh
            obtain ⟨hv1, hzero, hm_eq⟩ := hcl
            have hqi : Q (i.val + 2) := hq i hi
            apply hQm
            rw [hm_eq]
            exact hqi
          · rintro ⟨hp, hpr⟩
            refine ⟨hp, fun i hi => ?_⟩
            exact hQ_of_P i (hpr i hi)
        rw [hdQ, hdP, hsets, if_neg hmem]
        omega
  have hpart1 : ∀ n ∈ Finset.Icc 1 (2 * M), A Q n = B n := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := hnIcc.1
    have hn2 : n ≤ 2 * M := hnIcc.2
    have hA : A Q n = ∑ m ∈ Finset.Icc 1 n, (d Q m : ℝ) := by
      dsimp only [A]
      rw [Nat.floor_natCast]
    have hAP : A P n = ∑ m ∈ Finset.Icc 1 n, (d P m : ℝ) := by
      dsimp only [A]
      rw [Nat.floor_natCast]
    have hdiff : (∑ m ∈ Finset.Icc 1 n, (d Q m : ℝ)) -
        (∑ m ∈ Finset.Icc 1 n, (d P m : ℝ)) =
        ∑ m ∈ Finset.Icc 1 n, (if m ∈ J then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      have hmm := Finset.mem_Icc.mp hm
      have hm1 : 1 ≤ m := hmm.1
      have hm2 : m ≤ 2 * M := le_trans hmm.2 hn2
      have hstep := hd_step m hm1 hm2
      have hcast : (d Q m : ℝ) = (d P m : ℝ) + (if m ∈ J then (1 : ℝ) else 0) := by
        rw [hstep]
        split_ifs <;> norm_num
      linarith
    have hind :
        (∑ m ∈ Finset.Icc 1 n, (if m ∈ J then (1 : ℝ) else 0)) =
        ((J.filter (fun k => k ≤ n)).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hfilter : ((Finset.Icc 1 n).filter (fun m => m ∈ J)) =
          J.filter (fun k => k ≤ n) := by
        ext m
        constructor
        · intro h
          have h1 := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr
            ⟨h1.2, (Finset.mem_Icc.mp h1.1).2⟩
        · intro h
          have h1 := Finset.mem_filter.mp h
          have hmIoc : m ∈ Finset.Ioc M (2 * M) :=
            (Finset.mem_filter.mp h1.1).1
          have hMb := Finset.mem_Ioc.mp hmIoc
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, h1.2⟩, h1.1⟩
      rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [B]
    rw [hA, hAP]
    have := congrArg (fun t : ℝ => t + ∑ m ∈ Finset.Icc 1 n, (d P m : ℝ)) hdiff
    -- goal after dsimp: sum dQ = sum dP + card
    have hsum : (∑ m ∈ Finset.Icc 1 n, (d Q m : ℝ)) =
        (∑ m ∈ Finset.Icc 1 n, (d P m : ℝ)) +
        ((J.filter (fun k => k ≤ n)).card : ℝ) := by
      have hdiff' := hdiff
      rw [hind] at hdiff'
      linarith
    simpa [Nat.cast_sum] using hsum
  refine ⟨hpart1, ?_, ?_⟩
  · constructor
    · intro hbound n hn
      have hnIcc := Finset.mem_Icc.mp hn
      have hn1 : 1 ≤ n := hnIcc.1
      have hn2 : n ≤ 2 * M := hnIcc.2
      constructor
      · have hb := hbound (n : ℝ) (by exact_mod_cast hn1) (by exact_mod_cast hn2)
        have hAn : A Q (n : ℝ) = B n := by simpa using hpart1 n hn
        simpa [hAn] using hb
      · intro hlt
        have hle_add : ∀ ε : ℝ, 0 < ε →
            |B n - ((n : ℝ) + 1)| ≤ C * ((n : ℝ) + 1) ^ θ + ε := by
          intro ε hε
          let δ : ℝ := min (ε / 2) (1 / 2)
          have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
          have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
          have hδeps : δ ≤ ε := by
            calc δ ≤ ε / 2 := min_le_left _ _
              _ ≤ ε := by linarith
          let x : ℝ := ((n : ℝ) + 1) - δ
          have hx1 : 1 ≤ x := by
            dsimp [x]
            have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            linarith
          have hx2 : x ≤ 2 * (M : ℝ) := by
            dsimp [x]
            have hlt' : n + 1 ≤ 2 * M := by omega
            have hlt_r : ((n : ℝ) + 1) ≤ 2 * (M : ℝ) := by exact_mod_cast hlt'
            linarith
          have hbx := hbound x hx1 hx2
          have hfloor : ⌊x⌋₊ = n := by
            rw [Nat.floor_eq_iff (by linarith : 0 ≤ x)]
            constructor
            · dsimp [x]
              have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
              linarith
            · dsimp [x]; linarith
          have hAx : A Q x = B n := by
            have hAx' : A Q x = A Q (n : ℝ) := by
              dsimp only [A]
              rw [hfloor, Nat.floor_natCast]
            rw [hAx', hpart1 n hn]
          have hboundB : |B n - x| ≤ C * x ^ θ := by
            simpa [hAx] using hbx
          have hx_le : x ≤ (n : ℝ) + 1 := by dsimp [x]; linarith
          have hx_nonneg : 0 ≤ x := by linarith
          have hrpow_le : x ^ θ ≤ ((n : ℝ) + 1) ^ θ :=
            Real.rpow_le_rpow hx_nonneg hx_le hθ0.le
          have hCnonneg : 0 ≤ C := by linarith
          have hCpow : C * x ^ θ ≤ C * ((n : ℝ) + 1) ^ θ :=
            mul_le_mul_of_nonneg_left hrpow_le hCnonneg
          have heqsub : B n - ((n : ℝ) + 1) = (B n - x) - δ := by
            dsimp [x]; ring
          have htri : |B n - ((n : ℝ) + 1)| ≤ |B n - x| + δ := by
            rw [heqsub]
            have h1 := abs_sub (B n - x) δ
            have ha : |δ| = δ := abs_of_pos hδ0
            linarith
          linarith
        exact le_of_forall_pos_le_add hle_add
    · intro hN x hx1 hx2
      let n : ℕ := ⌊x⌋₊
      have hx0 : 0 ≤ x := by linarith
      have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
      have hxlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      have hn1 : 1 ≤ n := Nat.le_floor hx1
      have hn2 : n ≤ 2 * M := by
        have hfl : n ≤ ⌊2 * (M : ℝ)⌋₊ := Nat.floor_mono hx2
        have h2 : ⌊2 * (M : ℝ)⌋₊ = 2 * M := by
          have h2' : 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) := by push_cast; ring
          rw [h2']
          exact Nat.floor_natCast _
        simpa [n, h2] using hfl
      have hnIcc : n ∈ Finset.Icc 1 (2 * M) := Finset.mem_Icc.mpr ⟨hn1, hn2⟩
      have hB := hN n hnIcc
      have hAn : A Q x = B n := by
        have hAx' : A Q x = A Q (n : ℝ) := by
          dsimp only [A]
          rw [show ⌊x⌋₊ = n by rfl, Nat.floor_natCast]
        rw [hAx', hpart1 n hnIcc]
      rw [hAn]
      let t : ℝ := x - (n : ℝ)
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t < 1 := by dsimp [t]; linarith
      have hx_eq_t : x = (1 - t) * (n : ℝ) + t * ((n : ℝ) + 1) := by
        dsimp [t]; ring
      by_cases ht_zero : t = 0
      · have hxn : x = (n : ℝ) := by dsimp [t] at ht_zero; linarith
        rw [hxn]
        exact hB.1
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have hnlt : n < 2 * M := by
          by_contra hnot
          have hne : n = 2 * M := by omega
          have hnr : (n : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hne
          have hxgt : (n : ℝ) < x := by dsimp [t] at ht_pos; linarith
          linarith [hx2]
        have hsecond := hB.2 hnlt
        have hCnonneg : 0 ≤ C := by linarith
        have hw1 : 0 ≤ 1 - t := by linarith
        have hpoint : |B n - x| ≤
            C * ((1 - t) * (n : ℝ) ^ θ + t * ((n : ℝ) + 1) ^ θ) := by
          have hdecomp : B n - x =
              (1 - t) * (B n - (n : ℝ)) + t * (B n - ((n : ℝ) + 1)) := by
            dsimp [t]; ring
          calc
            |B n - x| = |(1 - t) * (B n - (n : ℝ)) +
                t * (B n - ((n : ℝ) + 1))| := by rw [hdecomp]
            _ ≤ |(1 - t) * (B n - (n : ℝ))| +
                |t * (B n - ((n : ℝ) + 1))| := abs_add_le _ _
            _ = (1 - t) * |B n - (n : ℝ)| +
                t * |B n - ((n : ℝ) + 1)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg ht0]
            _ ≤ (1 - t) * (C * (n : ℝ) ^ θ) +
                t * (C * ((n : ℝ) + 1) ^ θ) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hB.1 hw1)
                  (mul_le_mul_of_nonneg_left hsecond ht0)
            _ = C * ((1 - t) * (n : ℝ) ^ θ +
                t * ((n : ℝ) + 1) ^ θ) := by ring
        have hconc := Real.concaveOn_rpow hθ0.le (by linarith : θ ≤ 1)
        have hseg : (1 - t) * (n : ℝ) ^ θ + t * ((n : ℝ) + 1) ^ θ ≤ x ^ θ := by
          have hm1 : (n : ℝ) ∈ Set.Ici (0 : ℝ) := by
            change (0 : ℝ) ≤ (n : ℝ)
            positivity
          have hm2 : ((n : ℝ) + 1) ∈ Set.Ici (0 : ℝ) := by
            change (0 : ℝ) ≤ (n : ℝ) + 1
            positivity
          have h := hconc.2 hm1 hm2 hw1 ht0 (by ring : (1 - t) + t = 1)
          have hx_expr : (1 - t) * (n : ℝ) + t * ((n : ℝ) + 1) = x := hx_eq_t.symm
          simpa [smul_eq_mul, hx_expr] using h
        calc
          |B n - x| ≤ C * ((1 - t) * (n : ℝ) ^ θ +
              t * ((n : ℝ) + 1) ^ θ) := hpoint
          _ ≤ C * x ^ θ := mul_le_mul_of_nonneg_left hseg hCnonneg
  · let N := 2 * M
    have hhigh_pp : ∀ p n k : ℕ, M < p → 1 ≤ k → p ^ k = n → n ≤ 2 * M →
        k = 1 ∧ p = n := by
      intro p n k hp hk1 hpow hnle
      have hk_ne : ¬ 2 ≤ k := by
        intro hk2
        have hp2 : M + 1 ≤ p := by omega
        have hbase_ge : (M + 1) ^ 2 ≤ p ^ 2 := by
          exact pow_le_pow_left₀ (Nat.zero_le _) hp2 2
        have hgt : 2 * M < p ^ 2 := lt_of_lt_of_le sq_succ_gt hbase_ge
        have hp2_le_pk : p ^ 2 ≤ p ^ k :=
          Nat.pow_le_pow_right (by omega : 0 < p) hk2
        omega
      have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [pow_one] at hpow
      exact ⟨rfl, hpow⟩
    have hcond_eq : ∀ p n : ℕ, 1 ≤ n → n ≤ 2 * M →
        p ∈ Finset.Icc 2 n → p ≠ n →
        (if Q p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
            then Real.log (p : ℝ) else 0) =
        (if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
            then Real.log (p : ℝ) else 0) := by
      intro p n hn1 hnN hp hpn
      have hpIcc := Finset.mem_Icc.mp hp
      have hp2 : 2 ≤ p := hpIcc.1
      have hpnle : p ≤ n := hpIcc.2
      by_cases hpM : p ≤ M
      · have hqp : Q p = P p := hPQ p hpM
        simp [hqp]
      · have hMp : M < p := by omega
        have hfilter_empty : ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro k hk
          have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hpow := (Finset.mem_filter.mp hk).2
          have hcl := hhigh_pp p n k hMp hkI.1 hpow hnN
          exact hpn hcl.2
        have hPfalse : ¬ P p := hPmax p hMp
        simp [hfilter_empty, hPfalse]
    have hL_step : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * M →
        L Q n = L P n + (if n ∈ J then Real.log (n : ℝ) else 0) := by
      intro n hn1 hnN
      by_cases hn2 : 2 ≤ n
      · let s : Finset ℕ := Finset.Icc 2 n
        have hnmem : n ∈ s := Finset.mem_Icc.mpr ⟨hn2, le_rfl⟩
        have hcard_n : 0 < ((Finset.Icc 1 n).filter (fun k : ℕ => n ^ k = n)).card := by
          apply Finset.card_pos.mpr
          refine ⟨1, ?_⟩
          rw [Finset.mem_filter]
          constructor
          · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          · simp
        have htermQ_n :
            (if Q n ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => n ^ k = n)).card > 0
              then Real.log (n : ℝ) else 0) =
            (if Q n then Real.log (n : ℝ) else 0) := by
          simp [hcard_n]
        have htermP_n :
            (if P n ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => n ^ k = n)).card > 0
              then Real.log (n : ℝ) else 0) =
            (if P n then Real.log (n : ℝ) else 0) := by
          simp [hcard_n]
        have hsplitQ : L Q n =
            (if Q n ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => n ^ k = n)).card > 0
              then Real.log (n : ℝ) else 0) +
            ∑ p ∈ s.erase n,
              (if Q p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
                then Real.log (p : ℝ) else 0) := by
          dsimp only [L]
          change (∑ p ∈ s,
            (if Q p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
              then Real.log (p : ℝ) else 0)) = _
          exact (Finset.add_sum_erase s _ hnmem).symm
        have hsplitP : L P n =
            (if P n ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => n ^ k = n)).card > 0
              then Real.log (n : ℝ) else 0) +
            ∑ p ∈ s.erase n,
              (if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
                then Real.log (p : ℝ) else 0) := by
          dsimp only [L]
          change (∑ p ∈ s,
            (if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
              then Real.log (p : ℝ) else 0)) = _
          exact (Finset.add_sum_erase s _ hnmem).symm
        have hEeq :
            ∑ p ∈ s.erase n,
              (if Q p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
                then Real.log (p : ℝ) else 0) =
            ∑ p ∈ s.erase n,
              (if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
                then Real.log (p : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hperase := Finset.mem_erase.mp hp
          have hps : p ∈ Finset.Icc 2 n := hperase.2
          have hpn : p ≠ n := hperase.1
          exact hcond_eq p n hn1 hnN hps hpn
        have hLQeq : L Q n = (if Q n then Real.log (n : ℝ) else 0) +
            ∑ p ∈ s.erase n,
              (if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
                then Real.log (p : ℝ) else 0) := by
          rw [hsplitQ, htermQ_n, hEeq]
        have hLPeq : L P n = (if P n then Real.log (n : ℝ) else 0) +
            ∑ p ∈ s.erase n,
              (if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0
                then Real.log (p : ℝ) else 0) := by
          rw [hsplitP, htermP_n]
        by_cases hnM : n ≤ M
        · have hnJ : n ∉ J := by
            intro hmem
            have hIoc := (Finset.mem_filter.mp hmem).1
            have hMlt := (Finset.mem_Ioc.mp hIoc).1
            omega
          have hqp : Q n = P n := hPQ n hnM
          rw [hLQeq, hLPeq, hqp]
          simp [hnJ]
        · have hnMgt : M < n := by omega
          have hnJ_iff : n ∈ J ↔ Q n := by
            dsimp only [J]
            rw [Finset.mem_filter, Finset.mem_Ioc]
            constructor
            · intro h; exact h.2
            · intro h; exact ⟨⟨hnMgt, hnN⟩, h⟩
          have hPfalse : ¬ P n := hPmax n hnMgt
          have hifJ : (if n ∈ J then Real.log (n : ℝ) else 0) =
              (if Q n then Real.log (n : ℝ) else 0) := by
            by_cases hq : Q n
            · have hj : n ∈ J := hnJ_iff.mpr hq
              simp [hq, hj]
            · have hj : n ∉ J := fun h => hq (hnJ_iff.mp h)
              simp [hq, hj]
          rw [hLQeq, hLPeq, hifJ]
          simp [hPfalse, add_comm]
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        have hempty : Finset.Icc 2 1 = ∅ := by
          ext x
          simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        have hLQ0 : L Q 1 = 0 := by
          dsimp only [L]
          rw [hempty]
          simp
        have hLP0 : L P 1 = 0 := by
          dsimp only [L]
          rw [hempty]
          simp
        have h1J : (1 : ℕ) ∉ J := by
          intro hmem
          have hIoc := (Finset.mem_filter.mp hmem).1
          have hMlt := (Finset.mem_Ioc.mp hIoc).1
          omega
        rw [hLQ0, hLP0]
        simp [h1J]
    change S (L Q) N - S (L P) N =
      2 * ∑ n ∈ J, Real.log (n : ℝ) *
        ∑ a ∈ Finset.Icc 1 (N - n), (L P a - 1)
    let δ : ℕ → ℝ := fun n => if n ∈ J then Real.log (n : ℝ) else 0
    have hLdiff : ∀ n, n ∈ Finset.Icc 1 N → L Q n - L P n = δ n := by
      intro n hn
      have hnI := Finset.mem_Icc.mp hn
      have hstep := hL_step n hnI.1 (by simpa [N] using hnI.2)
      dsimp [δ]
      linarith
    have hterm : ∀ a ∈ Finset.Icc 1 N,
        (L Q a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), (L Q b - 1)) -
        (L P a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1)) =
        δ a * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1)) +
        (L P a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), δ b) +
        δ a * (∑ b ∈ Finset.Icc 1 (N - a), δ b) := by
      intro a ha
      have hQa : L Q a = L P a + δ a := by
        linarith [hLdiff a ha]
      have hinnersum :
          (∑ b ∈ Finset.Icc 1 (N - a), (L Q b - 1)) =
          (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1)) +
          (∑ b ∈ Finset.Icc 1 (N - a), δ b) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b hb
        have hbI := Finset.mem_Icc.mp hb
        have haI := Finset.mem_Icc.mp ha
        have hbN : b ≤ N := by omega
        have hbdiff : L Q b - L P b = δ b :=
          hLdiff b (Finset.mem_Icc.mpr ⟨hbI.1, hbN⟩)
        linarith
      rw [hQa, hinnersum]
      ring
    have hSdiff : S (L Q) N - S (L P) N =
        ∑ a ∈ Finset.Icc 1 N,
          ((L Q a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), (L Q b - 1)) -
           (L P a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1))) := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
    have hSsplit : S (L Q) N - S (L P) N =
        (∑ a ∈ Finset.Icc 1 N,
          δ a * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1))) +
        (∑ a ∈ Finset.Icc 1 N,
          (L P a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), δ b)) +
        (∑ a ∈ Finset.Icc 1 N,
          δ a * (∑ b ∈ Finset.Icc 1 (N - a), δ b)) := by
      rw [hSdiff]
      calc
        (∑ a ∈ Finset.Icc 1 N,
          ((L Q a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), (L Q b - 1)) -
           (L P a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1))))
            = ∑ a ∈ Finset.Icc 1 N,
              (δ a * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1)) +
               (L P a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), δ b) +
               δ a * (∑ b ∈ Finset.Icc 1 (N - a), δ b)) :=
              Finset.sum_congr rfl (fun a ha => hterm a ha)
        _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have htri_swap : ∀ (f g : ℕ → ℝ),
        (∑ a ∈ Finset.Icc 1 N, f a * ∑ b ∈ Finset.Icc 1 (N - a), g b) =
        ∑ b ∈ Finset.Icc 1 N, g b * ∑ a ∈ Finset.Icc 1 (N - b), f a := by
      intro f g
      let I : Finset ℕ := Finset.Icc 1 N
      let S2 : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun p => p.1 + p.2 ≤ N)
      have hS2 : ∀ (h : ℕ → ℕ → ℝ),
          (∑ p ∈ S2, h p.1 p.2) =
          ∑ a ∈ I, ∑ b ∈ I, if a + b ≤ N then h a b else 0 := by
        intro h
        dsimp only [S2]
        rw [Finset.sum_filter]
        exact Finset.sum_product' I I (fun a b => if a + b ≤ N then h a b else 0)
      have hinner_a : ∀ a ∈ I,
          (f a * ∑ b ∈ Finset.Icc 1 (N - a), g b) =
          ∑ b ∈ I, if a + b ≤ N then f a * g b else 0 := by
        intro a ha
        rw [Finset.mul_sum]
        have hfilter : I.filter (fun b => a + b ≤ N) =
            Finset.Icc 1 (N - a) := by
          ext b
          constructor
          · intro hb
            have hb1 := Finset.mem_filter.mp hb
            have hbI := Finset.mem_Icc.mp hb1.1
            exact Finset.mem_Icc.mpr ⟨hbI.1, by omega⟩
          · intro hb
            have hbI := Finset.mem_Icc.mp hb
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_Icc.mpr ⟨hbI.1, by omega⟩, by omega⟩
        rw [← hfilter, Finset.sum_filter]
      have hinner_b : ∀ b ∈ I,
          (∑ a ∈ I, if a + b ≤ N then f a * g b else 0) =
          g b * ∑ a ∈ Finset.Icc 1 (N - b), f a := by
        intro b hb
        rw [Finset.mul_sum]
        have hfilter : I.filter (fun a => a + b ≤ N) =
            Finset.Icc 1 (N - b) := by
          ext a
          constructor
          · intro ha'
            have ha1 := Finset.mem_filter.mp ha'
            have haI := Finset.mem_Icc.mp ha1.1
            exact Finset.mem_Icc.mpr ⟨haI.1, by omega⟩
          · intro ha'
            have haI := Finset.mem_Icc.mp ha'
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_Icc.mpr ⟨haI.1, by omega⟩, by omega⟩
        rw [← hfilter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hab : a + b ≤ N
        · simp [hab, mul_comm]
        · simp [hab]
      calc
        (∑ a ∈ Finset.Icc 1 N, f a * ∑ b ∈ Finset.Icc 1 (N - a), g b)
            = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ I,
                if a + b ≤ N then f a * g b else 0 :=
              Finset.sum_congr rfl (fun a ha => hinner_a a ha)
        _ = ∑ p ∈ S2, f p.1 * g p.2 := by
              symm
              simpa [I] using hS2 (fun a b => f a * g b)
        _ = ∑ a ∈ I, ∑ b ∈ I,
              if a + b ≤ N then f a * g b else 0 :=
              hS2 (fun a b => f a * g b)
        _ = ∑ b ∈ I, ∑ a ∈ I,
              if a + b ≤ N then f a * g b else 0 := Finset.sum_comm
        _ = ∑ b ∈ I, g b * ∑ a ∈ Finset.Icc 1 (N - b), f a :=
              Finset.sum_congr rfl (fun b hb => hinner_b b hb)
    have hCzero :
        (∑ a ∈ Finset.Icc 1 N,
          δ a * (∑ b ∈ Finset.Icc 1 (N - a), δ b)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      by_cases haJ : a ∈ J
      · have hinnerzero :
            (∑ b ∈ Finset.Icc 1 (N - a), δ b) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hbI := Finset.mem_Icc.mp hb
          have haMgt : M < a :=
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp haJ).1).1
          have hb_notJ : b ∉ J := by
            intro hbJ
            have hbMgt : M < b :=
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hbJ).1).1
            omega
          simp [δ, hb_notJ]
        rw [hinnerzero, mul_zero]
      · simp [δ, haJ]
    have hJsubset : J ⊆ Finset.Icc 1 N := by
      intro a ha
      have haIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
      exact Finset.mem_Icc.mpr ⟨by omega, by simpa [N] using haIoc.2⟩
    have hfzero : ∀ x ∈ Finset.Icc 1 N, x ∉ J →
        δ x * (∑ b ∈ Finset.Icc 1 (N - x), (L P b - 1)) = 0 := by
      intro x hx hxJ
      simp [δ, hxJ]
    have hAeq :
        (∑ a ∈ Finset.Icc 1 N,
          δ a * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1))) =
        ∑ n ∈ J, Real.log (n : ℝ) *
          ∑ a ∈ Finset.Icc 1 (N - n), (L P a - 1) := by
      rw [← Finset.sum_subset hJsubset hfzero]
      apply Finset.sum_congr rfl
      intro n hn
      simp [δ, hn]
    have hBeqA :
        (∑ a ∈ Finset.Icc 1 N,
          (L P a - 1) * (∑ b ∈ Finset.Icc 1 (N - a), δ b)) =
        ∑ a ∈ Finset.Icc 1 N,
          δ a * (∑ b ∈ Finset.Icc 1 (N - a), (L P b - 1)) := by
      exact htri_swap (fun a => L P a - 1) δ
    rw [hSsplit, hBeqA, hCzero, hAeq]
    ring

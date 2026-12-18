import Mathlib

open Finset


theorem Conjectures.TriangleLogSaving.SF12 :
∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 (B : ℕ → Set ℝ) (f : ℕ → ℝ → E) (u : ℕ → ℕ → ℝ → E)
 (D : ℕ → ℝ → ℝ) (C : ℕ → ℕ → ℝ) (d K : ℝ),
 0 < d → 0 < K → (∀ N, (B N).Nonempty) →
 let lim : (ℕ → ℝ → ℝ) → ℝ → Prop := fun g t =>
   ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M, ∀ z ∈ B N, |g N z-t| ≤ ε
 lim D d →
 (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
   lim (fun N z => (inner ℂ (u a N z) (u b N z)).re) (C a b)) →
 (∀ A : ℕ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M, ∀ z ∈ B N,
   ‖f N z-(∑ a ∈ Finset.Icc 1 A, u a N z)‖ ≤ K*(A:ℝ)^(-2/3:ℝ)+ε) →
 let S : ℕ → ℝ := fun A => ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 A, C a b
 ∃ c : ℝ, 0 ≤ c ∧
  (∀ A : ℕ, 1 ≤ A → 0 ≤ S A ∧ |Real.sqrt c - Real.sqrt (S A)| ≤ K*(A:ℝ)^(-2/3:ℝ)) ∧
  lim (fun N z => ‖f N z‖^2/D N z) (c/d) := by
  intro E _ _ B f u D C d K hd hK hBne lim hDlim hlimC happrox S
  classical
  let U : ℕ → ℕ → ℝ → E := fun A N z =>
    ∑ a ∈ Finset.Icc 1 A, u a N z
  have happroxU : ∀ A, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ N ≥ M, ∀ z ∈ B N,
        ‖f N z - U A N z‖ ≤ K * (A : ℝ) ^ (-2 / 3 : ℝ) + ε := by
    intro A hA ε hε
    simpa only [U] using happrox A hA ε hε
  have hlim_zero : lim (fun (_ : ℕ) (_ : ℝ) => (0 : ℝ)) 0 := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro N hN z hz
    simpa using le_of_lt hε
  have hlim_add : ∀ (g h : ℕ → ℝ → ℝ) (a b : ℝ),
      lim g a → lim h b → lim (fun N z => g N z + h N z) (a + b) := by
    intro g h a b hg hh ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨Mg, hMg⟩ := hg (ε / 2) hε2
    obtain ⟨Mh, hMh⟩ := hh (ε / 2) hε2
    refine ⟨max Mg Mh, ?_⟩
    intro N hN z hz
    have hNg : N ≥ Mg := le_trans (le_max_left _ _) hN
    have hNh : N ≥ Mh := le_trans (le_max_right _ _) hN
    have h1 := hMg N hNg z hz
    have h2 := hMh N hNh z hz
    have htri : |(g N z + h N z) - (a + b)| ≤
        |g N z - a| + |h N z - b| := by
      have heq : (g N z + h N z) - (a + b) =
          (g N z - a) + (h N z - b) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have hlim_sub : ∀ (g h : ℕ → ℝ → ℝ) (a b : ℝ),
      lim g a → lim h b → lim (fun N z => g N z - h N z) (a - b) := by
    intro g h a b hg hh ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨Mg, hMg⟩ := hg (ε / 2) hε2
    obtain ⟨Mh, hMh⟩ := hh (ε / 2) hε2
    refine ⟨max Mg Mh, ?_⟩
    intro N hN z hz
    have hNg : N ≥ Mg := le_trans (le_max_left _ _) hN
    have hNh : N ≥ Mh := le_trans (le_max_right _ _) hN
    have h1 := hMg N hNg z hz
    have h2 := hMh N hNh z hz
    have htri : |(g N z - h N z) - (a - b)| ≤
        |g N z - a| + |h N z - b| := by
      have heq : (g N z - h N z) - (a - b) =
          (g N z - a) - (h N z - b) := by ring
      rw [heq]
      have h3 := abs_sub (g N z - a) (h N z - b)
      linarith
    linarith
  have hlim_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → ℕ → ℝ → ℝ) (t : ι → ℝ),
      (∀ i ∈ s, lim (g i) (t i)) →
      lim (fun N z => ∑ i ∈ s, g i N z) (∑ i ∈ s, t i) := by
    intro ι s g t hs
    induction s using Finset.induction_on with
    | empty =>
        have h0 : lim (fun N z => ∑ i ∈ (∅ : Finset ι), g i N z) 0 := by
          simpa using hlim_zero
        simpa using h0
    | @insert i s hi ih =>
        have hi_lim : lim (g i) (t i) := hs i (Finset.mem_insert_self i s)
        have hs_lim : ∀ j ∈ s, lim (g j) (t j) := by
          intro j hj
          exact hs j (Finset.mem_insert_of_mem hj)
        have hih := ih hs_lim
        have hadd := hlim_add (g i) (fun N z => ∑ j ∈ s, g j N z)
          (t i) (∑ j ∈ s, t j) hi_lim hih
        have hfun : (fun N z => ∑ j ∈ insert i s, g j N z) =
            (fun N z => g i N z + ∑ j ∈ s, g j N z) := by
          funext N z
          exact Finset.sum_insert hi
        rw [Finset.sum_insert hi, hfun]
        exact hadd
  have hU_inner_eq : ∀ (A N : ℕ) (z : ℝ),
      (inner ℂ (U A N z) (U A N z)).re =
      ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 A,
        (inner ℂ (u a N z) (u b N z)).re := by
    intro A N z
    dsimp only [U]
    rw [sum_inner]
    simp_rw [inner_sum]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Complex.re_sum]
  have hU_inner_lim : ∀ A, 1 ≤ A →
      lim (fun N z => (inner ℂ (U A N z) (U A N z)).re) (S A) := by
    intro A hA
    have houter : lim (fun N z =>
        ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 A,
          (inner ℂ (u a N z) (u b N z)).re)
        (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 A, C a b) := by
      apply hlim_sum (Finset.Icc 1 A)
      intro a ha
      apply hlim_sum (Finset.Icc 1 A)
      intro b hb
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      exact hlimC a b ha1 hb1
    have hfun : (fun N z => (inner ℂ (U A N z) (U A N z)).re) =
        fun N z => ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 A,
          (inner ℂ (u a N z) (u b N z)).re := by
      funext N z
      exact hU_inner_eq A N z
    rw [hfun]
    simpa only [S] using houter
  have hU_sq_lim : ∀ A, 1 ≤ A →
      lim (fun N z => ‖U A N z‖ ^ 2) (S A) := by
    intro A hA
    have h := hU_inner_lim A hA
    have hfun : (fun N z => ‖U A N z‖ ^ 2) =
        fun N z => (inner ℂ (U A N z) (U A N z)).re := by
      funext N z
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (U A N z)).symm
    rw [hfun]
    exact h
  have hS_nonneg : ∀ A, 1 ≤ A → 0 ≤ S A := by
    intro A hA
    by_contra hneg
    have hSlt : S A < 0 := lt_of_not_ge hneg
    have hεpos : 0 < -(S A) / 2 := by linarith
    obtain ⟨M, hM⟩ := hU_sq_lim A hA (-(S A) / 2) hεpos
    obtain ⟨z, hz⟩ := hBne M
    have hb := hM M le_rfl z hz
    rw [abs_le] at hb
    have hnonneg : 0 ≤ ‖U A M z‖ ^ 2 := sq_nonneg _
    linarith [hb.2]
  have hlim_sqrt : ∀ (g : ℕ → ℝ → ℝ) (s : ℝ), 0 ≤ s →
      (∀ N z, 0 ≤ g N z) → lim (fun N z => g N z ^ 2) s →
      lim g (Real.sqrt s) := by
    intro g s hs hgnonneg hg ε hε
    have hcont : ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ,
        dist x s < δ → dist (Real.sqrt x) (Real.sqrt s) < ε := by
      have hca : ContinuousAt (fun x : ℝ => Real.sqrt x) s :=
        Real.continuous_sqrt.continuousAt
      exact Metric.continuousAt_iff.mp hca
    obtain ⟨δ, hδpos, hδ⟩ := hcont ε hε
    obtain ⟨M, hM⟩ := hg (δ / 2) (by linarith)
    refine ⟨M, ?_⟩
    intro N hN z hz
    have hb := hM N hN z hz
    have hdist : dist (g N z ^ 2) s < δ := by
      rw [Real.dist_eq]
      linarith [hb]
    have hd := hδ (g N z ^ 2) hdist
    rw [Real.dist_eq] at hd
    have hsq : Real.sqrt (g N z ^ 2) = g N z := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (hgnonneg N z)]
    rw [hsq] at hd
    exact le_of_lt hd
  have hU_norm_lim : ∀ A, 1 ≤ A →
      lim (fun N z => ‖U A N z‖) (Real.sqrt (S A)) := by
    intro A hA
    apply hlim_sqrt (fun N z => ‖U A N z‖) (S A) (hS_nonneg A hA)
    · intro N z; exact norm_nonneg _
    · exact hU_sq_lim A hA
  have abs_le_lim : ∀ (g : ℕ → ℝ → ℝ) (t E0 : ℝ), lim g t →
      (∃ M, ∀ N ≥ M, ∀ z ∈ B N, |g N z| ≤ E0) → |t| ≤ E0 := by
    intro g t E0 hg hbound
    obtain ⟨M0, hM0⟩ := hbound
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨M1, hM1⟩ := hg ε hε
    let N := max M0 M1
    obtain ⟨z, hz⟩ := hBne N
    have hb0 := hM0 N (le_max_left _ _) z hz
    have hb1 := hM1 N (le_max_right _ _) z hz
    have htri : |t| ≤ |t - g N z| + |g N z| := by
      have h := abs_add_le (t - g N z) (g N z)
      have heq : (t - g N z) + g N z = t := by ring
      rwa [heq] at h
    have hrev : |t - g N z| = |g N z - t| := abs_sub_comm _ _
    linarith
  have hpair : ∀ A A', 1 ≤ A → 1 ≤ A' →
      |Real.sqrt (S A) - Real.sqrt (S A')| ≤
        K * (A : ℝ) ^ (-2 / 3 : ℝ) +
          K * (A' : ℝ) ^ (-2 / 3 : ℝ) := by
    intro A A' hA hA'
    apply le_of_forall_pos_le_add
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨MA, hMA⟩ := happroxU A hA (ε / 2) hε2
    obtain ⟨MA', hMA'⟩ := happroxU A' hA' (ε / 2) hε2
    let M0 := max MA MA'
    have hbound : ∃ M : ℕ, ∀ N ≥ M, ∀ z ∈ B N,
        |(‖U A N z‖ - ‖U A' N z‖)| ≤
          K * (A : ℝ) ^ (-2 / 3 : ℝ) +
            K * (A' : ℝ) ^ (-2 / 3 : ℝ) + ε := by
      refine ⟨M0, ?_⟩
      intro N hN z hz
      have hNA : N ≥ MA := le_trans (le_max_left _ _) hN
      have hNA' : N ≥ MA' := le_trans (le_max_right _ _) hN
      have h1 := hMA N hNA z hz
      have h2 := hMA' N hNA' z hz
      have hdiff : ‖U A N z - U A' N z‖ ≤
          ‖U A N z - f N z‖ + ‖f N z - U A' N z‖ := by
        have heq : U A N z - U A' N z =
            (U A N z - f N z) + (f N z - U A' N z) := by abel
        rw [heq]
        exact norm_add_le _ _
      have hnorm : |‖U A N z‖ - ‖U A' N z‖| ≤
          ‖U A N z - U A' N z‖ := abs_norm_sub_norm_le _ _
      have hUAf : ‖U A N z - f N z‖ = ‖f N z - U A N z‖ :=
        norm_sub_rev _ _
      have hsum : ‖U A N z - U A' N z‖ ≤
          (K * (A : ℝ) ^ (-2 / 3 : ℝ) + ε / 2) +
            (K * (A' : ℝ) ^ (-2 / 3 : ℝ) + ε / 2) := by
        calc
          ‖U A N z - U A' N z‖
              ≤ ‖U A N z - f N z‖ + ‖f N z - U A' N z‖ := hdiff
          _ = ‖f N z - U A N z‖ + ‖f N z - U A' N z‖ := by rw [hUAf]
          _ ≤ (K * (A : ℝ) ^ (-2 / 3 : ℝ) + ε / 2) +
                (K * (A' : ℝ) ^ (-2 / 3 : ℝ) + ε / 2) :=
              by exact add_le_add h1 h2
      linarith
    have hlim_diff : lim (fun N z => ‖U A N z‖ - ‖U A' N z‖)
        (Real.sqrt (S A) - Real.sqrt (S A')) :=
      hlim_sub _ _ _ _ (hU_norm_lim A hA) (hU_norm_lim A' hA')
    exact abs_le_lim _ _ _ hlim_diff hbound
  have hKtend : Filter.Tendsto (fun A : ℕ => K * ((A : ℝ) ^ (-2 / 3 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-2 / 3 : ℝ))
        Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_neg_atTop (y := 2 / 3) (by norm_num : (0 : ℝ) < 2 / 3)
      have hfun : (fun x : ℝ => x ^ (-2 / 3 : ℝ)) =
          (fun x : ℝ => x ^ (-(2 / 3 : ℝ))) := by
        funext x
        congr 1
        ring
      rw [hfun]
      exact h
    have h2 : Filter.Tendsto (fun A : ℕ => ((A : ℝ) ^ (-2 / 3 : ℝ)))
        Filter.atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    have h3 := h2.const_mul K
    simpa using h3
  let seq : ℕ → ℝ := fun A => Real.sqrt (S A)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hmet := (Metric.tendsto_atTop.mp hKtend) (ε / 2) (by linarith)
    obtain ⟨N0, hN0⟩ := hmet
    refine ⟨max N0 1, ?_⟩
    intro m hm n hn
    have hm1 : 1 ≤ m := le_trans (le_max_right N0 1) hm
    have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
    have hmN0 : N0 ≤ m := le_trans (le_max_left N0 1) hm
    have hnN0 : N0 ≤ n := le_trans (le_max_left N0 1) hn
    have hpair_mn := hpair m n hm1 hn1
    have hdm := hN0 m hmN0
    have hdn := hN0 n hnN0
    rw [Real.dist_eq] at hdm hdn
    have hum : K * (m : ℝ) ^ (-2 / 3 : ℝ) < ε / 2 := by
      have h := abs_lt.mp hdm
      linarith [h.2]
    have hun : K * (n : ℝ) ^ (-2 / 3 : ℝ) < ε / 2 := by
      have h := abs_lt.mp hdn
      linarith [h.2]
    rw [Real.dist_eq]
    dsimp only [seq]
    linarith
  obtain ⟨L, hLtend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_nonneg : 0 ≤ L := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hmet := (Metric.tendsto_atTop.mp hLtend) ε hε
    obtain ⟨N0, hN0⟩ := hmet
    let N := max N0 1
    have hNge : N ≥ N0 := le_max_left _ _
    have hN1 : 1 ≤ N := le_max_right _ _
    have hd := hN0 N hNge
    rw [Real.dist_eq] at hd
    have hge : 0 ≤ seq N := Real.sqrt_nonneg _
    have habs := abs_lt.mp hd
    linarith [habs.2, hge]
  have hL_bound : ∀ A, 1 ≤ A →
      |L - Real.sqrt (S A)| ≤
        K * (A : ℝ) ^ (-2 / 3 : ℝ) := by
    intro A hA
    dsimp only [seq] at hLtend
    apply le_of_forall_pos_le_add
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hLtend) (ε / 2) hε2
    obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp hKtend) (ε / 2) hε2
    let A' := max (max M1 M2) 1
    have hA'1 : 1 ≤ A' := le_max_right _ _
    have hA'M1 : M1 ≤ A' := le_trans (le_max_left _ _) (le_max_left _ _)
    have hA'M2 : M2 ≤ A' := le_trans (le_max_right M1 M2) (le_max_left (max M1 M2) 1)
    have hd1 := hM1 A' hA'M1
    rw [Real.dist_eq] at hd1
    have hd1' : |L - seq A'| < ε / 2 := by
      rwa [abs_sub_comm] at hd1
    have hd2 := hM2 A' hA'M2
    rw [Real.dist_eq] at hd2
    have hu_lt : K * (A' : ℝ) ^ (-2 / 3 : ℝ) < ε / 2 := by
      have h := abs_lt.mp hd2
      linarith [h.2]
    have hpairA := hpair A A' hA hA'1
    have hpairA' : |seq A' - seq A| ≤
        K * (A : ℝ) ^ (-2 / 3 : ℝ) +
          K * (A' : ℝ) ^ (-2 / 3 : ℝ) := by
      dsimp only [seq]
      rwa [abs_sub_comm] at hpairA
    have htri : |L - Real.sqrt (S A)| ≤
        |L - seq A'| + |seq A' - seq A| := by
      have h := abs_add_le (L - seq A') (seq A' - seq A)
      have heq : (L - seq A') + (seq A' - seq A) =
          L - Real.sqrt (S A) := by
        dsimp only [seq]
        ring
      rwa [heq] at h
    linarith
  let c : ℝ := L ^ 2
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    exact sq_nonneg L
  have hc_sqrt : Real.sqrt c = L := by
    dsimp only [c]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hL_nonneg]
  have hc_bound : ∀ A, 1 ≤ A →
      |Real.sqrt c - Real.sqrt (S A)| ≤
        K * (A : ℝ) ^ (-2 / 3 : ℝ) := by
    intro A hA
    rw [hc_sqrt]
    exact hL_bound A hA
  have hlim_fsq : lim (fun N z => ‖f N z‖ ^ 2) c := by
    intro ε hε
    let Mcst : ℝ := Real.sqrt c + 3
    have hMcst_pos : 0 < Mcst := by
      dsimp only [Mcst]
      have := Real.sqrt_nonneg c
      linarith
    have hMcst_ge3 : (3 : ℝ) ≤ Mcst := by
      dsimp only [Mcst]
      have := Real.sqrt_nonneg c
      linarith
    let small : ℝ := min 1 (ε / (100 * Mcst))
    have hsmall_pos : 0 < small := by
      dsimp only [small]
      exact lt_min (by norm_num) (div_pos hε (by positivity))
    have hsmall_le1 : small ≤ 1 := min_le_left _ _
    have hsmall_bound : small ≤ ε / (100 * Mcst) := min_le_right _ _
    obtain ⟨Mk, hMk⟩ := (Metric.tendsto_atTop.mp hKtend) small hsmall_pos
    let A := max Mk 1
    have hA1 : 1 ≤ A := le_max_right _ _
    have hMA : Mk ≤ A := le_max_left _ _
    have hEA_lt : K * (A : ℝ) ^ (-2 / 3 : ℝ) < small := by
      have h := hMk A hMA
      rw [Real.dist_eq] at h
      have hab := abs_lt.mp h
      linarith [hab.2]
    let EA : ℝ := K * (A : ℝ) ^ (-2 / 3 : ℝ)
    have hEA_lt' : EA < small := hEA_lt
    have hApos : (0 : ℝ) < (A : ℝ) := by
      have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      linarith
    have hEA_pos : 0 < EA := by
      dsimp only [EA]
      exact mul_pos hK (Real.rpow_pos_of_pos hApos _)
    have hEA_nonneg : 0 ≤ EA := le_of_lt hEA_pos
    have hcb := hc_bound A hA1
    have hsqrt_le : Real.sqrt (S A) ≤ Real.sqrt c + small := by
      rw [abs_le] at hcb
      linarith [hcb.1]
    have hSdiff : |S A - c| ≤ 2 * Mcst * small := by
      have hsqA : (Real.sqrt (S A)) ^ 2 = S A := Real.sq_sqrt (hS_nonneg A hA1)
      have hsqc : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc_nonneg
      have hfactor : S A - c =
          (Real.sqrt (S A) - Real.sqrt c) *
            (Real.sqrt (S A) + Real.sqrt c) := by
        calc
          S A - c = (Real.sqrt (S A)) ^ 2 - (Real.sqrt c) ^ 2 := by
            rw [hsqA, hsqc]
          _ = (Real.sqrt (S A) - Real.sqrt c) *
              (Real.sqrt (S A) + Real.sqrt c) := by ring
      have hsum_le : Real.sqrt (S A) + Real.sqrt c ≤ 2 * Mcst := by
        have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
        dsimp only [Mcst]
        linarith
      have hsum_nonneg : 0 ≤ Real.sqrt (S A) + Real.sqrt c := by positivity
      calc
        |S A - c| = |Real.sqrt (S A) - Real.sqrt c| *
            (Real.sqrt (S A) + Real.sqrt c) := by
              rw [hfactor, abs_mul, abs_of_nonneg hsum_nonneg]
        _ = |Real.sqrt c - Real.sqrt (S A)| *
            (Real.sqrt (S A) + Real.sqrt c) := by
              rw [abs_sub_comm]
        _ ≤ EA * (2 * Mcst) := by
              exact mul_le_mul hcb hsum_le hsum_nonneg hEA_nonneg
        _ ≤ small * (2 * Mcst) := by
              exact mul_le_mul_of_nonneg_right (le_of_lt hEA_lt') (by linarith)
        _ = 2 * Mcst * small := by ring
    obtain ⟨M1, hM1⟩ := happroxU A hA1 small hsmall_pos
    obtain ⟨M2, hM2⟩ := hU_norm_lim A hA1 1 (by norm_num)
    obtain ⟨M3, hM3⟩ := hU_sq_lim A hA1 small hsmall_pos
    refine ⟨max (max M1 M2) M3, ?_⟩
    intro N hN z hz
    have hN1 : N ≥ M1 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
    have hN2 : N ≥ M2 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
    have hN3 : N ≥ M3 := le_trans (le_max_right _ _) hN
    have hb1 := hM1 N hN1 z hz
    have hb2 := hM2 N hN2 z hz
    have hb3 := hM3 N hN3 z hz
    have herr_le : ‖f N z - U A N z‖ ≤ EA + small := hb1
    have herr_le2 : ‖f N z - U A N z‖ ≤ 2 * small := by
      linarith [hEA_lt']
    have hUnorm_le : ‖U A N z‖ ≤ √(S A) + 1 := by
      have hb2' : |‖U A N z‖ - Real.sqrt (S A)| ≤ 1 := by
        simpa using hb2
      rw [abs_le] at hb2'
      linarith [hb2'.2]
    have hUnorm_le_M : ‖U A N z‖ ≤ Mcst := by
      have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
      dsimp only [Mcst]
      linarith [hUnorm_le, hsqrt_le, hsmall_le1]
    have hfnorm_le : ‖f N z‖ ≤ Mcst + 2 := by
      have htri : ‖f N z‖ ≤ ‖U A N z‖ + ‖f N z - U A N z‖ := by
        have heq : f N z = U A N z + (f N z - U A N z) := by abel
        calc
          ‖f N z‖ = ‖U A N z + (f N z - U A N z)‖ :=
            congrArg (fun x : E => ‖x‖) heq
          _ ≤ ‖U A N z‖ + ‖f N z - U A N z‖ := norm_add_le _ _
      linarith [hUnorm_le_M, herr_le2, hsmall_le1]
    have hnormdiff : |‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2| ≤
        6 * Mcst * small := by
      have hfactor : ‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2 =
          (‖f N z‖ - ‖U A N z‖) * (‖f N z‖ + ‖U A N z‖) := by ring
      have hnsum_nonneg : 0 ≤ ‖f N z‖ + ‖U A N z‖ := by positivity
      have hnsum_le : ‖f N z‖ + ‖U A N z‖ ≤ 3 * Mcst := by
        linarith [hfnorm_le, hUnorm_le_M, hMcst_ge3]
      have hd1 : |‖f N z‖ - ‖U A N z‖| ≤ ‖f N z - U A N z‖ :=
        abs_norm_sub_norm_le _ _
      have hnsub_nonneg : 0 ≤ |‖f N z‖ - ‖U A N z‖| := abs_nonneg _
      calc
        |‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2|
            = |(‖f N z‖ - ‖U A N z‖) *
                (‖f N z‖ + ‖U A N z‖)| := by rw [hfactor]
        _ = |‖f N z‖ - ‖U A N z‖| *
              |‖f N z‖ + ‖U A N z‖| := by rw [abs_mul]
        _ = |‖f N z‖ - ‖U A N z‖| *
              (‖f N z‖ + ‖U A N z‖) := by
                rw [abs_of_nonneg hnsum_nonneg]
        _ ≤ ‖f N z - U A N z‖ * (3 * Mcst) :=
              mul_le_mul hd1 hnsum_le hnsum_nonneg (norm_nonneg _)
        _ ≤ (2 * small) * (3 * Mcst) :=
              mul_le_mul_of_nonneg_right herr_le2 (by linarith [hMcst_pos])
        _ = 6 * Mcst * small := by ring
    have hpart_abs :
        |‖f N z‖ ^ 2 - c| ≤
          |‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2| +
            |‖U A N z‖ ^ 2 - S A| + |S A - c| := by
      have heq : ‖f N z‖ ^ 2 - c =
          (‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2) +
            (‖U A N z‖ ^ 2 - S A) + (S A - c) := by ring
      rw [heq]
      have h1 := abs_add_le
        ((‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2) + (‖U A N z‖ ^ 2 - S A))
        (S A - c)
      have h2 := abs_add_le
        (‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2)
        (‖U A N z‖ ^ 2 - S A)
      linarith
    have hb3_abs : |‖U A N z‖ ^ 2 - S A| ≤ small := hb3
    have hterm_bounds :
        |‖f N z‖ ^ 2 - ‖U A N z‖ ^ 2| ≤ 6 * Mcst * small := hnormdiff
    have hfinal_bound : |‖f N z‖ ^ 2 - c| ≤
        6 * Mcst * small + small + 2 * Mcst * small := by
      linarith [hpart_abs, hnormdiff, hb3_abs, hSdiff]
    have hsmall_M : small ≤ ε / (100 * Mcst) := hsmall_bound
    have h1 : 6 * Mcst * small ≤ 6 * ε / 100 := by
      have h := mul_le_mul_of_nonneg_left hsmall_M (by positivity : (0:ℝ) ≤ 6 * Mcst)
      have heq : 6 * Mcst * (ε / (100 * Mcst)) = 6 * ε / 100 := by
        field_simp [ne_of_gt hMcst_pos]
      linarith
    have h2 : small ≤ ε / 100 := by
      calc
        small ≤ ε / (100 * Mcst) := hsmall_M
        _ ≤ ε / 100 := by
              apply div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num)
              linarith [hMcst_pos]
    have h3 : 2 * Mcst * small ≤ 2 * ε / 100 := by
      have h := mul_le_mul_of_nonneg_left hsmall_M (by positivity : (0:ℝ) ≤ 2 * Mcst)
      have heq : 2 * Mcst * (ε / (100 * Mcst)) = 2 * ε / 100 := by
        field_simp [ne_of_gt hMcst_pos]
      linarith
    have hgoal : |‖f N z‖ ^ 2 - c| ≤ ε := by
      linarith [hfinal_bound, h1, h2, h3, hε]
    exact hgoal
  have hratio_lim : lim (fun N z => ‖f N z‖ ^ 2 / D N z) (c / d) := by
    intro ε hε
    have hd2pos : 0 < d / 2 := by linarith
    let δD : ℝ := min (d / 2) (ε * d ^ 2 / (8 * (c + 1)))
    have hδD_pos : 0 < δD := by
      dsimp only [δD]
      exact lt_min hd2pos (by positivity)
    have hδD_le1 : δD ≤ d / 2 := min_le_left _ _
    have hδD_le2 : δD ≤ ε * d ^ 2 / (8 * (c + 1)) := min_le_right _ _
    have hδf_pos : 0 < ε * d / 8 := by positivity
    obtain ⟨MD, hMD⟩ := hDlim δD hδD_pos
    obtain ⟨Mf, hMf⟩ := hlim_fsq (ε * d / 8) hδf_pos
    refine ⟨max MD Mf, ?_⟩
    intro N hN z hz
    have hNMD : N ≥ MD := le_trans (le_max_left _ _) hN
    have hNMf : N ≥ Mf := le_trans (le_max_right _ _) hN
    have hDb := hMD N hNMD z hz
    have hfb := hMf N hNMf z hz
    have hDlower : d / 2 ≤ D N z := by
      have h := abs_le.mp hDb
      linarith [h.1, h.2, hδD_le1]
    have hDpos : 0 < D N z := lt_of_lt_of_le hd2pos hDlower
    have hDclose : |d - D N z| ≤ δD := by
      rw [abs_sub_comm]
      exact hDb
    have hfnear : |‖f N z‖ ^ 2 - c| ≤ ε * d / 8 := hfb
    have hc1pos : 0 < c + 1 := by linarith
    have hsplit : ‖f N z‖ ^ 2 / D N z - c / d =
        (‖f N z‖ ^ 2 - c) / D N z +
          c * (d - D N z) / (D N z * d) := by
      field_simp [ne_of_gt hDpos, ne_of_gt hd]
      ring
    have htri : |‖f N z‖ ^ 2 / D N z - c / d| ≤
        |‖f N z‖ ^ 2 - c| / D N z +
          c * |d - D N z| / (D N z * d) := by
      rw [hsplit]
      have h1 := abs_add_le ((‖f N z‖ ^ 2 - c) / D N z)
        (c * (d - D N z) / (D N z * d))
      have h2 : |(‖f N z‖ ^ 2 - c) / D N z| =
          |‖f N z‖ ^ 2 - c| / D N z := by
        rw [abs_div, abs_of_pos hDpos]
      have h3 : |c * (d - D N z) / (D N z * d)| =
          c * |d - D N z| / (D N z * d) := by
        rw [abs_div, abs_mul, abs_of_nonneg hc_nonneg,
          abs_of_pos (mul_pos hDpos hd)]
      linarith
    have hterm1 : |‖f N z‖ ^ 2 - c| / D N z ≤ ε / 4 := by
      have hinv : 1 / D N z ≤ 2 / d := by
        rw [div_le_div_iff₀ hDpos hd]
        linarith
      have hrew : |‖f N z‖ ^ 2 - c| / D N z =
          |‖f N z‖ ^ 2 - c| * (1 / D N z) := by ring
      rw [hrew]
      have hbound := mul_le_mul hfnear hinv (by positivity) (by positivity)
      have heq : (ε * d / 8) * (2 / d) = ε / 4 := by
        field_simp [ne_of_gt hd]
        ring
      linarith
    have hterm2 : c * |d - D N z| / (D N z * d) ≤ ε / 4 := by
      have hDd_ge : d ^ 2 / 2 ≤ D N z * d := by
        have htmp := mul_le_mul_of_nonneg_right hDlower (le_of_lt hd)
        nlinarith [htmp]
      have hinner : c * |d - D N z| ≤ c * δD :=
        mul_le_mul_of_nonneg_left hDclose hc_nonneg
      have hnum_le : c * |d - D N z| ≤ c * (ε * d ^ 2 / (8 * (c + 1))) := by
        calc
          c * |d - D N z| ≤ c * δD := hinner
          _ ≤ c * (ε * d ^ 2 / (8 * (c + 1))) :=
                mul_le_mul_of_nonneg_left hδD_le2 hc_nonneg
      have hden_pos : 0 < D N z * d := mul_pos hDpos hd
      have hfrac : c * |d - D N z| / (D N z * d) ≤
          (c * (ε * d ^ 2 / (8 * (c + 1)))) / (d ^ 2 / 2) := by
        rw [div_le_div_iff₀ hden_pos (by positivity : (0 : ℝ) < d ^ 2 / 2)]
        have hN2nonneg : 0 ≤ c * (ε * d ^ 2 / (8 * (c + 1))) := by positivity
        have hleft : c * |d - D N z| * (d ^ 2 / 2) ≤
            c * (ε * d ^ 2 / (8 * (c + 1))) * (d ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
        have hright : c * (ε * d ^ 2 / (8 * (c + 1))) * (d ^ 2 / 2) ≤
            c * (ε * d ^ 2 / (8 * (c + 1))) * (D N z * d) :=
          mul_le_mul_of_nonneg_left hDd_ge hN2nonneg
        linarith
      have heq : (c * (ε * d ^ 2 / (8 * (c + 1)))) / (d ^ 2 / 2) =
          ε * c / (4 * (c + 1)) := by
        field_simp [ne_of_gt hd, ne_of_gt hc1pos]
        ring
      have hratio : ε * c / (4 * (c + 1)) ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (c + 1))
          (by norm_num : (0 : ℝ) < 4)]
        nlinarith [hε, hc_nonneg]
      linarith
    have htri' : |‖f N z‖ ^ 2 / D N z - c / d| ≤ ε / 4 + ε / 4 := by
      linarith
    linarith
  refine ⟨c, hc_nonneg, ?_, ?_⟩
  · intro A hA
    exact ⟨hS_nonneg A hA, hc_bound A hA⟩
  · exact hratio_lim

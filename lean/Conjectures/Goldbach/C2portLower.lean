import Mathlib

private lemma c2port_one_sub_sum_le_prod {ι : Type} [DecidableEq ι] (s : Finset ι)
    (a f : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hf : ∀ i ∈ s, 1 - a i ≤ f i) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj_mem : j ∈ insert j s := Finset.mem_insert_self j s
    have ha_j := ha j hj_mem
    have hf_j := hf j hj_mem
    have h1 : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, f i :=
      ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
         (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => by
        have hai := ha i (Finset.mem_insert_of_mem hi)
        have hfi := hf i (Finset.mem_insert_of_mem hi)
        linarith)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1)
    have hstep : (1 - a j) * (1 - ∑ i ∈ s, a i) ≤ (1 - a j) * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hstep2 : (1 - a j) * ∏ i ∈ s, f i ≤ f j * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_right hf_j hprod_nn
    nlinarith

private noncomputable def monicDeg (K : Type) [Field K] [Fintype K] (k : ℕ) :
    Finset (Polynomial K) := by
  classical
  exact Finset.univ.image (fun f : Fin k → K =>
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ))

private lemma mem_monicDeg {K : Type} [Field K] [Fintype K] {k : ℕ} {P : Polynomial K}
    (hM : P.Monic) (hD : P.natDegree = k) : P ∈ monicDeg K k := by
  classical
  unfold monicDeg
  rw [Finset.mem_image]
  refine ⟨fun i : Fin k => P.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
  ext m
  have hsum_coeff : ∀ (s : Finset (Fin k)) (g : Fin k → Polynomial K),
      (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff]
  by_cases hmk : m < k
  · have hne : m ≠ k := ne_of_lt hmk
    rw [if_neg hne, zero_add]
    rw [Finset.sum_eq_single (⟨m, hmk⟩ : Fin k)]
    · simp
    · intro j _ hj
      have hjne : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
      simp [Polynomial.coeff_C_mul_X_pow, hjne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hsum0 : ∑ x : Fin k, (Polynomial.C (P.coeff ↑x) * Polynomial.X ^ (x : ℕ)).coeff m = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hjne : m ≠ (j : ℕ) := by omega
      simp [Polynomial.coeff_C_mul_X_pow, hjne]
    rw [hsum0, add_zero]
    by_cases heq : m = k
    · subst heq
      rw [if_pos rfl, ← hD, ← Polynomial.leadingCoeff, hM.leadingCoeff]
    · rw [if_neg heq]
      have hgt : P.natDegree < m := by omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

private lemma card_monicDeg_le (K : Type) [Field K] [Fintype K] (k : ℕ) :
    (monicDeg K k).card ≤ (Fintype.card K) ^ k := by
  classical
  unfold monicDeg
  calc
    (Finset.univ.image _).card ≤ (Finset.univ : Finset (Fin k → K)).card := Finset.card_image_le
    _ = (Fintype.card K) ^ k := by simp

private lemma card_K_eq_two_or_ge_four (K : Type) [Field K] [Fintype K] [CharP K 2] :
    Fintype.card K = 2 ∨ 4 ≤ Fintype.card K := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2lt : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨n, _, hn⟩ := FiniteField.card K 2
  have hdvd : 2 ∣ Fintype.card K := by
    rw [hn]
    exact dvd_pow_self 2 n.ne_zero
  omega

private lemma eq_zero_or_one_of_card_two {K : Type} [Field K] [Fintype K]
    (h2 : Fintype.card K = 2) (a : K) : a = 0 ∨ a = 1 := by
  classical
  have hsub : ({0, 1} : Finset K) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, h2, Finset.card_pair (zero_ne_one : (0 : K) ≠ 1)]
  have hmem : a ∈ ({0, 1} : Finset K) := by rw [hsub]; exact Finset.mem_univ a
  simpa using hmem

private lemma irred_deg1_dvd_of_card_two {K : Type} [Field K] [Fintype K]
    (h2 : Fintype.card K = 2) {P : Polynomial K} (hM : P.Monic) (hD : P.natDegree = 1) :
    P ∣ (Polynomial.X * (Polynomial.X + 1) : Polynomial K) := by
  have hP : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1
      · subst hm1
        have hlc : P.coeff 1 = 1 := by rw [← hD, ← Polynomial.leadingCoeff, hM.leadingCoeff]
        simp [hlc]
      · have hgt : P.natDegree < m := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X, Polynomial.coeff_C, hm0, Ne.symm hm1]
  rw [hP]
  rcases eq_zero_or_one_of_card_two h2 (P.coeff 0) with hc | hc
  · rw [hc, map_zero, add_zero]; exact dvd_mul_right _ _
  · rw [hc, map_one]; exact dvd_mul_left _ _

private lemma irred_deg2_unique_of_card_two {K : Type} [Field K] [Fintype K] [CharP K 2]
    (h2 : Fintype.card K = 2) {P : Polynomial K} (hM : P.Monic) (hD : P.natDegree = 2)
    (hI : Irreducible P) : P = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have hP : P = Polynomial.X ^ 2 + Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1
      · subst hm1; simp
      · by_cases hm2 : m = 2
        · subst hm2
          have hlc : P.coeff 2 = 1 := by rw [← hD, ← Polynomial.leadingCoeff, hM.leadingCoeff]
          simp [hlc]
        · have hgt : P.natDegree < m := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X, Polynomial.coeff_C, hm0, Ne.symm hm1, hm2]
  have hnuX : ¬ IsUnit (Polynomial.X : Polynomial K) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at hdeg
  have hnuX1 : ¬ IsUnit (Polynomial.X + 1 : Polynomial K) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 : (Polynomial.X + 1 : Polynomial K).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    omega
  rcases eq_zero_or_one_of_card_two h2 (P.coeff 0) with hc0 | hc0
  · exfalso
    have hfac : P = Polynomial.X * (Polynomial.X + Polynomial.C (P.coeff 1)) := by
      nth_rw 1 [hP]
      rw [hc0, map_zero, add_zero]; ring
    rcases hI.isUnit_or_isUnit hfac with hu | hu
    · exact hnuX hu
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (Polynomial.X + Polynomial.C (P.coeff 1)).natDegree = 1 :=
        Polynomial.natDegree_X_add_C _
      omega
  · rcases eq_zero_or_one_of_card_two h2 (P.coeff 1) with hc1 | hc1
    · exfalso
      have hfac : P = (Polynomial.X + 1) * (Polynomial.X + 1) := by
        rw [hP, hc0, hc1, map_zero, map_one, zero_mul, add_zero]
        have h2X : (Polynomial.X : Polynomial K) + Polynomial.X = 0 := by
          ext i; simp [CharTwo.add_self_eq_zero]
        calc
          Polynomial.X ^ 2 + 1 = Polynomial.X ^ 2 + (Polynomial.X + Polynomial.X) + 1 := by
            rw [h2X, add_zero]
          _ = (Polynomial.X + 1) * (Polynomial.X + 1) := by ring
      rcases hI.isUnit_or_isUnit hfac with hu | hu <;> exact hnuX1 hu
    · rw [hP, hc0, hc1, map_one, one_mul]

private lemma sum_inv_four_pow_eq (d : ℕ) :
    (∑ k ∈ Finset.Icc 1 d, (1 / 4 : ℝ) ^ k) + (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ d = 1 / 3 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1)]
    have hpow : (1 / 4 : ℝ) ^ (d + 1) = (1 / 4 : ℝ) ^ d * (1 / 4 : ℝ) := pow_succ _ d
    linarith

private lemma sum_inv_two_pow_ge3_eq (d : ℕ) :
    (∑ k ∈ Finset.Icc 3 d, (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ (max d 2) = 1 / 4 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    by_cases h2 : d < 2
    · have h1 : Finset.Icc 3 (d + 1) = ∅ := by
        ext k; simp; omega
      have hmax : max (d + 1) 2 = 2 := by omega
      rw [h1, hmax]; norm_num
    · have hge3 : 3 ≤ d + 1 := by omega
      have hmax1 : max d 2 = d := by omega
      have hmax2 : max (d + 1) 2 = d + 1 := by omega
      rw [Finset.sum_Icc_succ_top hge3, hmax2]
      rw [hmax1] at ih
      have hpow : (1 / 2 : ℝ) ^ (d + 1) = (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) := pow_succ _ d
      linarith

private theorem c2port_prefix_ge_ninth : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    ∀ (d : ℕ) (h : Polynomial K), A h → 1/9 ≤ pref d h) := by
  classical
  intro K _ _ _ q A sigma pref d h hA
  let S_k : ℕ → Finset (Polynomial K) := fun k => (monicDeg K k).filter (fun P => P.Monic ∧ Irreducible P ∧ P.natDegree = k)
  let S : Finset (Polynomial K) := (Finset.Icc 1 d).biUnion S_k
  have hmemS : ∀ P : Polynomial K, P ∈ S ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d := by
    intro P
    simp only [S, S_k, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨_, hkd⟩, _, hM, hI, hD⟩
      exact ⟨hM, hI, hD ▸ hkd⟩
    · rintro ⟨hM, hI, hD⟩
      have hpos : 1 ≤ P.natDegree := by
        by_contra h0
        have hz : P.natDegree = 0 := by omega
        have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hz
        exact hI.not_isUnit (hP1 ▸ isUnit_one)
      exact ⟨P.natDegree, ⟨hpos, hD⟩, mem_monicDeg hM rfl, hM, hI, rfl⟩
  have hpref_eq : pref d h = ∏ P ∈ S, sigma (q ^ P.natDegree) (P ∣ h) := by
    dsimp only [pref]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · apply Finset.prod_congr rfl
      intro P hP
      rw [if_pos ((hmemS P).mp hP)]
    · intro P hP
      by_contra hnot
      have hcond : ¬ (P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d) := fun hc => hnot ((hmemS P).mpr hc)
      exact hP (if_neg hcond)
  rw [hpref_eq]
  let loss : ℝ → ℝ := fun x => if 2 < x then 1 / (x - 1) ^ 2 else 0
  have hq2 : (2 : ℝ) ≤ q := by
    dsimp only [q]
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    exact_mod_cast (show 2 ≤ Fintype.card K by omega)
  have hprod_lb : 1 - ∑ P ∈ S, loss (q ^ P.natDegree) ≤ ∏ P ∈ S, sigma (q ^ P.natDegree) (P ∣ h) := by
    apply c2port_one_sub_sum_le_prod S (fun P => loss (q ^ P.natDegree)) (fun P => sigma (q ^ P.natDegree) (P ∣ h))
    · intro P hP
      rcases (hmemS P).mp hP with ⟨hM, hI, _⟩
      have hpos : 1 ≤ P.natDegree := by
        by_contra h0
        exact hI.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hM (by omega) ▸ isUnit_one)
      have hx2 : (2 : ℝ) ≤ q ^ P.natDegree := by
        calc
          (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ q ^ 1 := by linarith
          _ ≤ q ^ P.natDegree := pow_le_pow_right₀ (by linarith) hpos
      dsimp only [loss]
      by_cases hgt : 2 < q ^ P.natDegree
      · rw [if_pos hgt]
        have hd : (1 : ℝ) < q ^ P.natDegree - 1 := by linarith
        have hd2 : (1 : ℝ) ≤ (q ^ P.natDegree - 1) ^ 2 := by nlinarith
        exact ⟨by positivity, (div_le_one (by positivity)).mpr hd2⟩
      · rw [if_neg hgt]; norm_num
    · intro P hP
      rcases (hmemS P).mp hP with ⟨hM, hI, _⟩
      have hpos : 1 ≤ P.natDegree := by
        by_contra h0
        exact hI.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hM (by omega) ▸ isUnit_one)
      have hx2 : (2 : ℝ) ≤ q ^ P.natDegree := by
        calc
          (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ q ^ 1 := by linarith
          _ ≤ q ^ P.natDegree := pow_le_pow_right₀ (by linarith) hpos
      dsimp only [sigma, loss]
      by_cases hdvd : P ∣ h
      · rw [if_pos hdvd]
        have hloss_nn : 0 ≤ (if 2 < q ^ P.natDegree then 1 / (q ^ P.natDegree - 1) ^ 2 else (0 : ℝ)) := by
          split_ifs <;> positivity
        have hge1 : (1 : ℝ) ≤ q ^ P.natDegree / (q ^ P.natDegree - 1) := by
          rw [one_le_div (by linarith)]; linarith
        linarith
      · rw [if_neg hdvd]
        have hgt : 2 < q ^ P.natDegree := by
          apply lt_of_le_of_ne hx2
          intro heq
          have hcard2 : Fintype.card K = 2 ∧ P.natDegree = 1 := by
            have hnat : Fintype.card K ^ P.natDegree = 2 := by
              have : ((Fintype.card K ^ P.natDegree : ℕ) : ℝ) = (2 : ℝ) := by
                push_cast; exact heq.symm
              exact_mod_cast this
            have hc2 : 2 ≤ Fintype.card K := by have := Fintype.one_lt_card (α := K); omega
            by_cases hd1 : P.natDegree = 1
            · rw [hd1, pow_one] at hnat; exact ⟨hnat, hd1⟩
            · have hge2 : 2 ≤ P.natDegree := by omega
              have h4 : 4 ≤ Fintype.card K ^ P.natDegree := by
                calc 4 = 2 ^ 2 := by norm_num
                _ ≤ Fintype.card K ^ 2 := Nat.pow_le_pow_left hc2 2
                _ ≤ Fintype.card K ^ P.natDegree := Nat.pow_le_pow_right (by omega) hge2
              omega
          have hdiv := (irred_deg1_dvd_of_card_two hcard2.1 hM hcard2.2).trans (hA hcard2.1)
          exact hdvd hdiv
        rw [if_pos hgt]
  have hsum_split : ∑ P ∈ S, loss (q ^ P.natDegree) =
      ∑ k ∈ Finset.Icc 1 d, ((S_k k).card : ℝ) * loss (q ^ k) := by
    dsimp only [S]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      calc
        ∑ P ∈ S_k k, loss (q ^ P.natDegree) = ∑ _P ∈ S_k k, loss (q ^ k) := by
          apply Finset.sum_congr rfl
          intro P hP
          have hD : P.natDegree = k := (Finset.mem_filter.mp hP).2.2.2
          rw [hD]
        _ = ((S_k k).card : ℝ) * loss (q ^ k) := by simp
    · intro k₁ _ k₂ _ hne
      change Disjoint (S_k k₁) (S_k k₂)
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      have h1 : P.natDegree = k₁ := (Finset.mem_filter.mp hP1).2.2.2
      have h2 : P.natDegree = k₂ := (Finset.mem_filter.mp hP2).2.2.2
      exact hne (h1.symm.trans h2)
  have hloss_bound : ∑ k ∈ Finset.Icc 1 d, ((S_k k).card : ℝ) * loss (q ^ k) ≤ 8 / 9 := by
    rcases card_K_eq_two_or_ge_four K with h2 | h4
    · -- Case q = 2
      have hq_eq : q = 2 := by dsimp only [q]; exact_mod_cast h2
      have hterm_le : ∀ k ∈ Finset.Icc 1 d,
          ((S_k k).card : ℝ) * loss (q ^ k) ≤
            (if k = 2 then (1 / 9 : ℝ) else if 3 ≤ k then (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k else 0) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [hq_eq]
        by_cases hk_eq1 : k = 1
        · subst hk_eq1; simp [loss]
        · by_cases hk_eq2 : k = 2
          · subst hk_eq2
            have hcard1 : (S_k 2).card ≤ 1 := by
              have hsub : S_k 2 ⊆ {Polynomial.X ^ 2 + Polynomial.X + 1} := by
                intro P hP
                rcases (Finset.mem_filter.mp hP).2 with ⟨hM, hI, hD⟩
                rw [Finset.mem_singleton]
                exact irred_deg2_unique_of_card_two h2 hM hD hI
              calc (S_k 2).card ≤ ({Polynomial.X ^ 2 + Polynomial.X + 1} : Finset (Polynomial K)).card :=
                    Finset.card_le_card hsub
                _ = 1 := Finset.card_singleton _
            have hloss4 : loss ((2 : ℝ) ^ 2) = 1 / 9 := by dsimp only [loss]; norm_num
            rw [if_pos rfl, hloss4]
            have h1r : ((S_k 2).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
            linarith
          · have hk3 : 3 ≤ k := by omega
            rw [if_neg hk_eq2, if_pos hk3]
            have hcard_le : ((S_k k).card : ℝ) ≤ (2 : ℝ) ^ k := by
              have hle : (S_k k).card ≤ (Fintype.card K) ^ k :=
                (Finset.card_filter_le _ _).trans (card_monicDeg_le K k)
              rw [h2] at hle
              exact_mod_cast hle
            have h2k8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
              calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
              _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk3
            have hloss_eq : loss ((2 : ℝ) ^ k) = 1 / ((2 : ℝ) ^ k - 1) ^ 2 := by
              dsimp only [loss]; rw [if_pos (by linarith)]
            rw [hloss_eq]
            have hden : (7 / 8 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k - 1 := by linarith
            have hden2 : (49 / 64 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ ((2 : ℝ) ^ k - 1) ^ 2 := by
              nlinarith
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ k - 1) ^ 2 := by nlinarith
            calc
              ((S_k k).card : ℝ) * (1 / ((2 : ℝ) ^ k - 1) ^ 2)
                  ≤ (2 : ℝ) ^ k * (1 / ((2 : ℝ) ^ k - 1) ^ 2) := by
                    apply mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 1) ^ 2 := by ring
              _ ≤ (2 : ℝ) ^ k / ((49 / 64 : ℝ) * ((2 : ℝ) ^ k) ^ 2) := by
                    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
              _ = (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k := by
                    rw [one_div_pow]; field_simp
      calc
        ∑ k ∈ Finset.Icc 1 d, ((S_k k).card : ℝ) * loss (q ^ k)
            ≤ ∑ k ∈ Finset.Icc 1 d, (if k = 2 then (1 / 9 : ℝ) else if 3 ≤ k then (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k else 0) :=
              Finset.sum_le_sum hterm_le
        _ ≤ 1 / 9 + ∑ k ∈ Finset.Icc 3 d, (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k := by
              have hsplit : ∑ k ∈ Finset.Icc 1 d,
                  (if k = 2 then (1 / 9 : ℝ) else if 3 ≤ k then (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k else 0) =
                  (∑ k ∈ Finset.Icc 1 d, if k = 2 then (1 / 9 : ℝ) else 0) +
                  (∑ k ∈ Finset.Icc 1 d, if 3 ≤ k then (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k else 0) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro k _
                by_cases hk2 : k = 2
                · subst hk2; simp
                · simp [hk2]
              rw [hsplit]
              have hpart1 : (∑ k ∈ Finset.Icc 1 d, if k = 2 then (1 / 9 : ℝ) else 0) ≤ 1 / 9 := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> norm_num
              have hpart2 : (∑ k ∈ Finset.Icc 1 d, if 3 ≤ k then (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k else 0) =
                  ∑ k ∈ Finset.Icc 3 d, (64 / 49 : ℝ) * (1 / 2 : ℝ) ^ k := by
                rw [← Finset.sum_filter]
                congr 1
                ext k; simp; omega
              linarith
        _ = 1 / 9 + (64 / 49 : ℝ) * ∑ k ∈ Finset.Icc 3 d, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]
        _ ≤ 1 / 9 + (64 / 49 : ℝ) * (1 / 4 : ℝ) := by
              have hsum_le : ∑ k ∈ Finset.Icc 3 d, (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
                have heq := sum_inv_two_pow_ge3_eq d
                have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (max d 2) := by positivity
                linarith
              nlinarith
        _ ≤ 8 / 9 := by norm_num
    · -- Case 4 <= q
      have hq4 : (4 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast h4
      have hterm_le : ∀ k ∈ Finset.Icc 1 d,
          ((S_k k).card : ℝ) * loss (q ^ k) ≤ (16 / 9 : ℝ) * (1 / 4 : ℝ) ^ k := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hcard_le : ((S_k k).card : ℝ) ≤ q ^ k := by
          have hle : (S_k k).card ≤ (Fintype.card K) ^ k :=
            (Finset.card_filter_le _ _).trans (card_monicDeg_le K k)
          dsimp only [q]; exact_mod_cast hle
        have hqk4 : (4 : ℝ) ≤ q ^ k := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
          _ ≤ q ^ 1 := by linarith
          _ ≤ q ^ k := pow_le_pow_right₀ (by linarith) hk1
        have hloss_eq : loss (q ^ k) = 1 / (q ^ k - 1) ^ 2 := by
          dsimp only [loss]; rw [if_pos (by linarith)]
        rw [hloss_eq]
        have hden : (3 / 4 : ℝ) * q ^ k ≤ q ^ k - 1 := by linarith
        have hden2 : (9 / 16 : ℝ) * (q ^ k) ^ 2 ≤ (q ^ k - 1) ^ 2 := by nlinarith
        have h4k_le : (4 : ℝ) ^ k ≤ q ^ k := pow_le_pow_left₀ (by norm_num) hq4 k
        calc
          ((S_k k).card : ℝ) * (1 / (q ^ k - 1) ^ 2)
              ≤ q ^ k * (1 / (q ^ k - 1) ^ 2) := by
                apply mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = q ^ k / (q ^ k - 1) ^ 2 := by ring
          _ ≤ q ^ k / ((9 / 16 : ℝ) * (q ^ k) ^ 2) := by
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
          _ = (16 / 9 : ℝ) * (1 / q ^ k) := by
                have hpos : (0 : ℝ) < q ^ k := by positivity
                field_simp
          _ ≤ (16 / 9 : ℝ) * (1 / (4 : ℝ) ^ k) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact one_div_le_one_div_of_le (by positivity) h4k_le
          _ = (16 / 9 : ℝ) * (1 / 4 : ℝ) ^ k := by rw [one_div_pow]
      calc
        ∑ k ∈ Finset.Icc 1 d, ((S_k k).card : ℝ) * loss (q ^ k)
            ≤ ∑ k ∈ Finset.Icc 1 d, (16 / 9 : ℝ) * (1 / 4 : ℝ) ^ k := Finset.sum_le_sum hterm_le
        _ = (16 / 9 : ℝ) * ∑ k ∈ Finset.Icc 1 d, (1 / 4 : ℝ) ^ k := by rw [← Finset.mul_sum]
        _ ≤ (16 / 9 : ℝ) * (1 / 3 : ℝ) := by
              have hsum_le : ∑ k ∈ Finset.Icc 1 d, (1 / 4 : ℝ) ^ k ≤ 1 / 3 := by
                have heq := sum_inv_four_pow_eq d
                have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ d := by positivity
                linarith
              nlinarith
        _ ≤ 8 / 9 := by norm_num
  rw [hsum_split] at hprod_lb
  linarith


theorem Conjectures.Goldbach.C2portLower : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    let S := fun h : Polynomial K => ⨅ k : ℕ, pref (h.natDegree+k) h
    ∀ h : Polynomial K, A h → 1/9 ≤ S h) := by
  classical
  intro K _ _ _ q A sigma pref S h hA
  dsimp only [S]
  exact le_ciInf (fun k => c2port_prefix_ge_ninth K (h.natDegree + k) h hA)

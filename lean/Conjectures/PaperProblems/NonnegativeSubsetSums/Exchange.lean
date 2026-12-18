import Conjectures.PaperProblems.NonnegativeSubsetSums.Averaging

namespace MMSProof

open Finset BigOperators

/- ### Section 4: Moment inequalities (Lemmas 3.1, 3.2, Prop 3.3, Lemma 3.4, Polynomial Holder) -/

/-- Convenience quantities attached to a `NormWeights N k`. -/
noncomputable def NormWeights.x0 {N k : ℕ} (W : NormWeights N k) : ℝ :=
  W.x ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩

noncomputable def NormWeights.d {N k : ℕ} (W : NormWeights N k) : ℝ :=
  ∑ i : Fin N, (W.x i) ^ 2

noncomputable def NormWeights.dp {N k : ℕ} (W : NormWeights N k) : ℝ :=
  avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) / lam N k

noncomputable def NormWeights.dm {N k : ℕ} (W : NormWeights N k) : ℝ :=
  avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) / lam N k

noncomputable def NormWeights.mu {N k : ℕ} (W : NormWeights N k) : ℝ :=
  (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) / (N.choose k : ℝ)

noncomputable def NormWeights.beta {N k : ℕ} (W : NormWeights N k) : ℝ :=
  (((kSets N k).filter (fun S =>
    (⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ : Fin N) ∈ S ∧
    ssum W.x S < 0)).card : ℝ) / ((N - 1).choose (k - 1) : ℝ)

noncomputable def NormWeights.gamma {N k : ℕ} (W : NormWeights N k) : ℝ :=
  (((kSets N k).filter (fun S =>
    (⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ : Fin N) ∉ S ∧
    0 < ssum W.x S)).card : ℝ) / ((N - 1).choose k : ℝ)

noncomputable def NormWeights.bhat {N k : ℕ} (W : NormWeights N k) : ℝ :=
  ((N : ℝ) - 1) * W.beta / (k : ℝ)

lemma NormWeights.dp_add_dm {N k : ℕ} (W : NormWeights N k) : W.dp + W.dm = W.d := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  unfold NormWeights.dp NormWeights.dm NormWeights.d
  rw [← add_div]
  have hsum : avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) +
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) = avgK N k (fun S => (ssum W.x S) ^ 2) := by
    unfold avgK
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rcases le_or_gt 0 (ssum W.x S) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  rw [hsum, avgK_ssum_sq W.hk W.hkN W.hsum, mul_div_cancel_left₀ _ hlam.ne']

lemma NormWeights.dp_nonneg {N k : ℕ} (W : NormWeights N k) : 0 ≤ W.dp := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  unfold NormWeights.dp avgK
  exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
    (le_of_lt hlam)

lemma NormWeights.dm_nonneg {N k : ℕ} (W : NormWeights N k) : 0 ≤ W.dm := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  unfold NormWeights.dm avgK
  exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
    (le_of_lt hlam)

lemma NormWeights.mu_pos_and_dp_ge {N k : ℕ} (W : NormWeights N k) :
    0 < W.mu ∧ lam N k / W.mu ≤ W.dp := by
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt W.hkN)
  let P := (kSets N k).filter (fun S => 0 < ssum W.x S)
  have hsum1 : ∑ S ∈ P, ssum W.x S = (N.choose k : ℝ) * lam N k := by
    have h1 := W.hnorm
    unfold avgK at h1
    have h2 : ∑ S ∈ kSets N k, max (ssum W.x S) 0 = (N.choose k : ℝ) * lam N k := by
      rw [div_eq_iff hC_pos.ne'] at h1; linarith
    rw [← h2]
    calc ∑ S ∈ P, ssum W.x S
        = ∑ S ∈ kSets N k, if 0 < ssum W.x S then ssum W.x S else 0 := Finset.sum_filter _ _
      _ = ∑ S ∈ kSets N k, max (ssum W.x S) 0 := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rcases lt_or_ge 0 (ssum W.x S) with h | h
            · rw [if_pos h, max_eq_left (le_of_lt h)]
            · rw [if_neg (not_lt.mpr h), max_eq_right h]
  have hsum2 : ∑ S ∈ P, (ssum W.x S) ^ 2 = (N.choose k : ℝ) * lam N k * W.dp := by
    have h1 : ∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2 = (N.choose k : ℝ) * lam N k * W.dp := by
      unfold NormWeights.dp avgK
      field_simp [hC_pos.ne', hlam.ne']
    rw [← h1]
    calc ∑ S ∈ P, (ssum W.x S) ^ 2
        = ∑ S ∈ kSets N k, if 0 < ssum W.x S then (ssum W.x S) ^ 2 else 0 := Finset.sum_filter _ _
      _ = ∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2 := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rcases lt_or_ge 0 (ssum W.x S) with h | h
            · rw [if_pos h, max_eq_left (le_of_lt h)]
            · rw [if_neg (not_lt.mpr h), max_eq_right h]; ring
  have hCS : (∑ S ∈ P, ssum W.x S) ^ 2 ≤ (P.card : ℝ) * ∑ S ∈ P, (ssum W.x S) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum1, hsum2] at hCS
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (P.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hCS
    have : 0 < ((N.choose k : ℝ) * lam N k) ^ 2 := sq_pos_of_pos (mul_pos hC_pos hlam)
    linarith
  have hmu_pos : 0 < W.mu := div_pos hP_pos hC_pos
  refine ⟨hmu_pos, ?_⟩
  rw [div_le_iff₀ hmu_pos]
  dsimp only [NormWeights.mu]
  have hfac : ((N.choose k : ℝ) * lam N k) * lam N k ≤
      ((N.choose k : ℝ) * lam N k) * (W.dp * ((P.card : ℝ) / (N.choose k : ℝ))) := by
    have hL : ((N.choose k : ℝ) * lam N k) ^ 2 = (N.choose k : ℝ) * (((N.choose k : ℝ) * lam N k) * lam N k) := by ring
    have hR : (P.card : ℝ) * ((N.choose k : ℝ) * lam N k * W.dp) =
        (N.choose k : ℝ) * (((N.choose k : ℝ) * lam N k) * (W.dp * ((P.card : ℝ) / (N.choose k : ℝ)))) := by
      field_simp [hC_pos.ne']
    rw [hL, hR] at hCS
    exact le_of_mul_le_mul_left hCS hC_pos
  exact le_of_mul_le_mul_left hfac (mul_pos hC_pos hlam)

lemma NormWeights.d_pos {N k : ℕ} (W : NormWeights N k) : 0 < W.d := by
  obtain ⟨hmu, hdp⟩ := W.mu_pos_and_dp_ge
  have hlam : 0 < lam N k := lam_pos W.hk W.hkN
  have hdp_pos : 0 < W.dp := lt_of_lt_of_le (div_pos hlam hmu) hdp
  linarith [W.dp_add_dm, W.dm_nonneg]

lemma NormWeights.x0_ge_lam_div_k_mu {N k : ℕ} (W : NormWeights N k) :
    lam N k ≤ (k : ℝ) * W.x0 * W.mu := by
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt W.hkN)
  have hsum_le : ∑ S ∈ kSets N k, max (ssum W.x S) 0 ≤
      (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) * ((k : ℝ) * W.x0) := by
    calc ∑ S ∈ kSets N k, max (ssum W.x S) 0
        = ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S), ssum W.x S := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rcases lt_or_ge 0 (ssum W.x S) with h | h
            · rw [if_pos h, max_eq_left (le_of_lt h)]
            · rw [if_neg (not_lt.mpr h), max_eq_right h]
      _ ≤ ∑ _S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S), ((k : ℝ) * W.x0) := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            have hSc : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            calc ssum W.x S = ∑ i ∈ S, W.x i := rfl
              _ ≤ ∑ _i ∈ S, W.x0 := Finset.sum_le_sum (fun i _ => W.hmax i)
              _ = (k : ℝ) * W.x0 := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
      _ = (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) * ((k : ℝ) * W.x0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := W.hnorm
  unfold avgK at h1
  rw [← h1]
  unfold NormWeights.mu
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith only [hsum_le]) (le_of_lt hC_pos)

lemma NormWeights.mu_decomp {N k : ℕ} (W : NormWeights N k) :
    W.mu = ((k : ℝ) / (N : ℝ)) * (1 - W.beta) + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * W.gamma := by
  have hk := W.hk; have hkN := W.hkN
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let S1 := (kSets N k).filter (fun S => i0 ∈ S)
  let S0 := (kSets N k).filter (fun S => i0 ∉ S)
  let P := (kSets N k).filter (fun S => 0 < ssum W.x S)
  let P1 := (kSets N k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  let B1 := (kSets N k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets N k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  have hP_card : P.card = P1.card + P0.card := by
    have hd : Disjoint P1 P0 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [P1, P0, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    have hu : P1 ∪ P0 = P := by
      ext S; simp only [P1, P0, P, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hS1_part : P1.card + B1.card = (N - 1).choose (k - 1) := by
    have hd : Disjoint P1 B1 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [P1, B1, Finset.mem_filter] at h1 h2; linarith
    have hu : P1 ∪ B1 = S1 := by
      ext S; simp only [P1, B1, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hS, hi, _⟩ | ⟨hS, hi, _⟩) <;> exact ⟨hS, hi⟩
      · rintro ⟨hS, hi⟩
        rcases lt_or_gt_of_ne (W.hnonzero S hS) with hlt | hgt
        · exact Or.inr ⟨hS, hi, hlt⟩
        · exact Or.inl ⟨hS, hi, hgt⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
    exact card_kSets_mem hk (le_of_lt hkN) i0
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC0_pos : (0 : ℝ) < ((N - 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N - 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hid0 : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose k = (N - k) * N.choose k := by
      have hsum : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
        have := Nat.choose_succ_succ (N - 1) (k - 1)
        have h1 : (N - 1).succ = N := by omega
        have h2 : (k - 1).succ = k := by omega
        rw [h1, h2] at this; linarith
      have h1 : N * (N - 1).choose (k - 1) = k * N.choose k := by exact_mod_cast hid1
      have h2 : N * (N - 1).choose (k - 1) + N * (N - 1).choose k = N * N.choose k := by
        rw [← Nat.mul_add, hsum]
      have h3 : k * N.choose k + (N - k) * N.choose k = N * N.choose k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hkN)]
      omega
    have hc : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hP1_r : (P1.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) - (B1.card : ℝ) := by
    have : (P1.card : ℝ) + (B1.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hS1_part
    linarith
  have hP_r : (P.card : ℝ) = (P1.card : ℝ) + (P0.card : ℝ) := by exact_mod_cast hP_card
  change (P.card : ℝ) / (N.choose k : ℝ) =
    ((k : ℝ) / (N : ℝ)) * (1 - (B1.card : ℝ) / ((N - 1).choose (k - 1) : ℝ)) +
    (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((P0.card : ℝ) / ((N - 1).choose k : ℝ))
  have h1 : ((k : ℝ) / (N : ℝ)) * (1 - (B1.card : ℝ) / ((N - 1).choose (k - 1) : ℝ)) =
      (P1.card : ℝ) / (N.choose k : ℝ) := by
    rw [hP1_r]
    field_simp [hN_pos.ne', hC_pos.ne', hC1_pos.ne']
    linear_combination (((N - 1).choose (k - 1) : ℝ) - (B1.card : ℝ)) * hid1.symm
  have h2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) =
      (P0.card : ℝ) / (N.choose k : ℝ) := by
    field_simp [hN_pos.ne', hC_pos.ne', hC0_pos.ne']
    linear_combination (P0.card : ℝ) * hid0.symm
  rw [h1, h2, ← add_div, ← hP_r]

/-- Exchange bijection between pairs `(S_s, j)` (`i0 ∈ S_s, j ∉ S_s`) and `(S_o, j)` (`i0 ∉ S_o, j ∈ S_o`):
summing any `φ S_s S_o j` over `(S_s, j)` equals summing over `(S_o, j)`. -/
lemma star_exchange_sum {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N)
    (φ : Finset (Fin N) → Finset (Fin N) → Fin N → ℝ) :
    let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
    ∑ Ss ∈ (kSets N k).filter (fun S => i0 ∈ S),
      ∑ j ∈ (Ssᶜ : Finset (Fin N)), φ Ss (insert j (Ss.erase i0)) j =
    ∑ So ∈ (kSets N k).filter (fun S => i0 ∉ S),
      ∑ j ∈ So, φ (insert i0 (So.erase j)) So j := by
  classical
  intro i0
  let A := ((kSets N k).filter (fun S => i0 ∈ S)).sigma (fun Ss => (Ssᶜ : Finset (Fin N)))
  let B := ((kSets N k).filter (fun S => i0 ∉ S)).sigma (fun So => So)
  let fA : (_ : Finset (Fin N)) × Fin N → ℝ := fun p => φ p.1 (insert p.2 (p.1.erase i0)) p.2
  let fB : (_ : Finset (Fin N)) × Fin N → ℝ := fun p => φ (insert i0 (p.1.erase p.2)) p.1 p.2
  have hLA : ∑ Ss ∈ (kSets N k).filter (fun S => i0 ∈ S),
        ∑ j ∈ (Ssᶜ : Finset (Fin N)), φ Ss (insert j (Ss.erase i0)) j = ∑ p ∈ A, fA p :=
    (Finset.sum_sigma _ _ fA).symm
  have hRB : ∑ So ∈ (kSets N k).filter (fun S => i0 ∉ S),
        ∑ j ∈ So, φ (insert i0 (So.erase j)) So j = ∑ p ∈ B, fB p :=
    (Finset.sum_sigma _ _ fB).symm
  rw [hLA, hRB]
  refine Finset.sum_bij (fun p _ => ⟨insert p.2 (p.1.erase i0), p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨Ss, j⟩ hp
    simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl, kSets,
      Finset.mem_powersetCard] at hp ⊢
    have hj_not : j ∉ Ss.erase i0 := fun h => hp.2 (Finset.mem_of_mem_erase h)
    have hj_ne0 : j ≠ i0 := fun h => hp.2 (h ▸ hp.1.2)
    refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.mem_insert_self j _⟩
    · rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hp.1.2, hp.1.1.2]; omega
    · simp only [Finset.mem_insert, Finset.mem_erase]; push Not; exact ⟨hj_ne0.symm, fun h => absurd rfl h⟩
  · rintro ⟨S1, j1⟩ hp1 ⟨S2, j2⟩ hp2 heq
    simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hp1 hp2
    have hj : j1 = j2 := by
      have := congrArg Sigma.snd heq; exact this
    subst hj
    have hS : insert j1 (S1.erase i0) = insert j1 (S2.erase i0) := by
      have := congrArg Sigma.fst heq; exact this
    have hj1 : j1 ∉ S1.erase i0 := fun h => hp1.2 (Finset.mem_of_mem_erase h)
    have hj2 : j1 ∉ S2.erase i0 := fun h => hp2.2 (Finset.mem_of_mem_erase h)
    have her : S1.erase i0 = S2.erase i0 := by
      have := congrArg (fun T => T.erase j1) hS
      simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
    have hSeq : S1 = S2 := by
      rw [← Finset.insert_erase hp1.1.2, ← Finset.insert_erase hp2.1.2, her]
    exact Sigma.ext hSeq (heq_of_eq rfl)
  · rintro ⟨So, j⟩ hp
    simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl, kSets,
      Finset.mem_powersetCard] at hp ⊢
    have hi0_not : i0 ∉ So.erase j := fun h => hp.1.2 (Finset.mem_of_mem_erase h)
    have hj_ne0 : j ≠ i0 := fun h => hp.1.2 (h ▸ hp.2)
    refine ⟨⟨insert i0 (So.erase j), j⟩, ?_, ?_⟩
    · refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hi0_not, Finset.card_erase_of_mem hp.2, hp.1.1.2]; omega
      · simp only [Finset.mem_insert, Finset.mem_erase]; push Not; exact ⟨hj_ne0, fun h => absurd rfl h⟩
    · apply Sigma.ext
      · dsimp only
        rw [Finset.erase_insert hi0_not, Finset.insert_erase hp.2]
      · exact heq_of_eq rfl
  · rintro ⟨Ss, j⟩ hp
    simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hp
    have hj_not : j ∉ Ss.erase i0 := fun h => hp.2 (Finset.mem_of_mem_erase h)
    dsimp only [fA, fB]
    rw [Finset.erase_insert hj_not, Finset.insert_erase hp.1.2]

/-- Lemma 3.1 (Fan-Chen): for normalized weights `W : NormWeights N k`:
1. `(3.3)`: `W.x0 * W.bhat ≤ 1`.
2. `(3.4)`: if `2 ≤ k` and `s = (k : ℝ) * W.x0 / ((k : ℝ) - 1)`, then
   `(1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤ lam N k * (1 - W.x0 * W.bhat)`. -/
lemma lemma_3_1 {N k : ℕ} (W : NormWeights N k) :
    W.x0 * W.bhat ≤ 1 ∧
    (2 ≤ k →
      let s : ℝ := (k : ℝ) * W.x0 / ((k : ℝ) - 1)
      (1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤
        lam N k * (1 - W.x0 * W.bhat)) := by
  have hk := W.hk; have hkN := W.hkN
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let S1 := (kSets N k).filter (fun S => i0 ∈ S)
  let S0 := (kSets N k).filter (fun S => i0 ∉ S)
  have hS1_card : S1.card = (N - 1).choose (k - 1) := card_kSets_mem hk (le_of_lt hkN) i0
  have hS0_card : S0.card = (N - 1).choose k := by
    have hd : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hu : S1 ∪ S0 = kSets N k := by
      ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
    have hsum := Finset.card_union_of_disjoint hd
    rw [hu, card_kSets, hS1_card] at hsum
    have hpas : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
      have := Nat.choose_succ_succ (N - 1) (k - 1)
      have h1 : (N - 1).succ = N := by omega
      have h2 : (k - 1).succ = k := by omega
      rw [h1, h2] at this; linarith
    omega
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC0_pos : (0 : ℝ) < ((N - 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N - 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  let Es : ℝ := (∑ S ∈ S1, max (-ssum W.x S) 0) / ((N - 1).choose (k - 1) : ℝ)
  let Eo : ℝ := (∑ S ∈ S0, max (-ssum W.x S) 0) / ((N - 1).choose k : ℝ)
  have hEs_nn : 0 ≤ Es := div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (le_of_lt hC1_pos)
  have hid_C1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hid_C0 : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose k = (N - k) * N.choose k := by
      have hsum : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
        have := Nat.choose_succ_succ (N - 1) (k - 1)
        have h1 : (N - 1).succ = N := by omega
        have h2 : (k - 1).succ = k := by omega
        rw [h1, h2] at this; linarith
      have h1 : N * (N - 1).choose (k - 1) = k * N.choose k := by exact_mod_cast hid_C1
      have h2 : N * (N - 1).choose (k - 1) + N * (N - 1).choose k = N * N.choose k := by rw [← Nat.mul_add, hsum]
      have h3 : k * N.choose k + (N - k) * N.choose k = N * N.choose k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hkN)]
      omega
    have hc : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hid_ex : ((N - 1).choose (k - 1) : ℝ) * ((N : ℝ) - (k : ℝ)) = ((N - 1).choose k : ℝ) * (k : ℝ) := by
    have hnat : (N - 1).choose (k - 1) * (N - k) = (N - 1).choose k * k := by
      have := Nat.choose_succ_right_eq (N - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : N - 1 - (k - 1) = N - k := by omega
      rw [h1, h2] at this; linarith
    have hc : ((N - 1).choose (k - 1) : ℝ) * ((N - k : ℕ) : ℝ) = ((N - 1).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hmix : ((k : ℝ) / (N : ℝ)) * Es + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo = lam N k := by
    have hsplit : ∑ S ∈ kSets N k, max (-ssum W.x S) 0 =
        (∑ S ∈ S1, max (-ssum W.x S) 0) + (∑ S ∈ S0, max (-ssum W.x S) 0) := by
      have hd : Disjoint S1 S0 := by
        rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hu : S1 ∪ S0 = kSets N k := by
        ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hu, Finset.sum_union hd]
    have htot := W.avgK_neg_eq
    unfold avgK at htot
    rw [hsplit, add_div] at htot
    have h1 : ((k : ℝ) / (N : ℝ)) * Es = (∑ S ∈ S1, max (-ssum W.x S) 0) / (N.choose k : ℝ) := by
      dsimp only [Es]; field_simp [hN_pos.ne', hC1_pos.ne', hC_pos.ne']
      linear_combination (∑ S ∈ S1, max (-ssum W.x S) 0) * hid_C1.symm
    have h2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo = (∑ S ∈ S0, max (-ssum W.x S) 0) / (N.choose k : ℝ) := by
      dsimp only [Eo]; field_simp [hN_pos.ne', hC0_pos.ne', hC_pos.ne']
      linear_combination (∑ S ∈ S0, max (-ssum W.x S) 0) * hid_C0.symm
    rw [h1, h2, htot]
  have hex_diff : W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ)) ≤ Eo - Es := by
    have hswap := star_exchange_sum hk hkN (fun Ss So _ => max (-ssum W.x So) 0 - max (-ssum W.x Ss) 0)
    have hLHS_ge : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
        (if ssum W.x Ss < 0 then W.x i0 - W.x j else 0) ≤
        ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
          (max (-ssum W.x (insert j (Ss.erase i0))) 0 - max (-ssum W.x Ss) 0) := by
      refine Finset.sum_le_sum (fun Ss hSs => Finset.sum_le_sum (fun j hj => ?_))
      have hi0S : i0 ∈ Ss := (Finset.mem_filter.mp hSs).2
      have hj_not : j ∉ Ss := Finset.mem_compl.mp hj
      have hj_not' : j ∉ Ss.erase i0 := fun h => hj_not (Finset.mem_of_mem_erase h)
      have hss_eq : ssum W.x (insert j (Ss.erase i0)) = ssum W.x Ss - W.x i0 + W.x j := by
        simp only [ssum, Finset.sum_insert hj_not']
        linarith [Finset.add_sum_erase Ss W.x hi0S]
      have hle_x : W.x j ≤ W.x i0 := W.hmax j
      by_cases hneg : ssum W.x Ss < 0
      · rw [if_pos hneg, hss_eq, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rw [if_neg hneg, hss_eq]
        have : -ssum W.x Ss ≤ -(ssum W.x Ss - W.x i0 + W.x j) := by linarith
        linarith [max_le_max_right 0 this]
    have hLHS_eval : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
        (if ssum W.x Ss < 0 then W.x i0 - W.x j else 0) =
        ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * (W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ))) := by
      have hinner : ∀ Ss ∈ S1,
          ∑ j ∈ (Ssᶜ : Finset (Fin N)), (if ssum W.x Ss < 0 then W.x i0 - W.x j else 0) =
          (if ssum W.x Ss < 0 then ((N : ℝ) - (k : ℝ)) * W.x0 else 0) - max (-ssum W.x Ss) 0 := by
        intro Ss hSs
        have hSc : Ss.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2
        have hcompl_sum : ∑ j ∈ (Ssᶜ : Finset (Fin N)), W.x j = -ssum W.x Ss := by
          have := Finset.sum_add_sum_compl Ss W.x; rw [W.hsum] at this; unfold ssum; linarith
        have hcompl_card : ((Ssᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) := by
          rw [Finset.card_compl, Fintype.card_fin, hSc, Nat.cast_sub (le_of_lt hkN)]
        by_cases hneg : ssum W.x Ss < 0
        · rw [if_pos hneg, max_eq_left (by linarith)]
          simp only [if_pos hneg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            hcompl_card, hcompl_sum]
          change ((N : ℝ) - (k : ℝ)) * W.x0 - (-ssum W.x Ss) = ((N : ℝ) - (k : ℝ)) * W.x0 - (-ssum W.x Ss)
          rfl
        · rw [if_neg hneg, max_eq_right (by linarith)]
          simp [if_neg hneg]
      rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
      have hterm1 : ∑ Ss ∈ S1, (if ssum W.x Ss < 0 then ((N : ℝ) - (k : ℝ)) * W.x0 else 0) =
          ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * (W.x0 * W.beta) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : S1.filter (fun Ss => ssum W.x Ss < 0) =
            (kSets N k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0) := by
          ext S; simp only [S1, Finset.mem_filter]; tauto
        rw [hfilt]
        dsimp only [NormWeights.beta]
        field_simp [hC1_pos.ne']; ring
      have hterm2 : ∑ Ss ∈ S1, max (-ssum W.x Ss) 0 = ((N - 1).choose (k - 1) : ℝ) * Es := by
        dsimp only [Es]; field_simp [hC1_pos.ne']
      rw [hterm1, hterm2]
      field_simp [hNk_pos.ne']
    have hRHS_eval : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
          (max (-ssum W.x (insert j (Ss.erase i0))) 0 - max (-ssum W.x Ss) 0) =
        ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * (Eo - Es) := by
      have hsplit : ∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)),
            (max (-ssum W.x (insert j (Ss.erase i0))) 0 - max (-ssum W.x Ss) 0) =
          (∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x (insert j (Ss.erase i0))) 0) -
          (∑ Ss ∈ S1, ∑ j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0) := by
        simp_rw [Finset.sum_sub_distrib]
      rw [hsplit, star_exchange_sum hk hkN (fun _ So _ => max (-ssum W.x So) 0)]
      have h1 : ∑ So ∈ S0, ∑ _j ∈ So, max (-ssum W.x So) 0 = (k : ℝ) * ((N - 1).choose k : ℝ) * Eo := by
        have hcon : ∀ So ∈ S0, ∑ _j ∈ So, max (-ssum W.x So) 0 = (k : ℝ) * max (-ssum W.x So) 0 := by
          intro So hSo
          rw [Finset.sum_const, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSo).1).2, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
        dsimp only [Eo]; field_simp [hC0_pos.ne']
      have h2 : ∑ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
          ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * Es := by
        have hcon : ∀ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
            ((N : ℝ) - (k : ℝ)) * max (-ssum W.x Ss) 0 := by
          intro Ss hSs
          rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2, nsmul_eq_mul,
            Nat.cast_sub (le_of_lt hkN)]
        rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
        dsimp only [Es]; field_simp [hC1_pos.ne']
      rw [h1, h2]
      linear_combination Eo * hid_ex.symm
    rw [hLHS_eval, hRHS_eval] at hLHS_ge
    exact le_of_mul_le_mul_left hLHS_ge (mul_pos hNk_pos hC1_pos)
  have hEs_ub : (((N : ℝ) - 1) / (N : ℝ)) * Es ≤ lam N k * (1 - W.x0 * W.bhat) := by
    have hq_pos : (0 : ℝ) < ((N : ℝ) - (k : ℝ)) / (N : ℝ) := div_pos hNk_pos hN_pos
    have hmul := mul_le_mul_of_nonneg_left hex_diff (le_of_lt hq_pos)
    have hqb : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * W.beta = lam N k * W.bhat := by
      unfold lam NormWeights.bhat
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne']
    have hsub1 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ))) =
        lam N k * (W.x0 * W.bhat) - Es / (N : ℝ) := by
      calc (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (W.x0 * W.beta - Es / ((N : ℝ) - (k : ℝ)))
          = W.x0 * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) * W.beta) -
            (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (Es / ((N : ℝ) - (k : ℝ))) := by ring
        _ = W.x0 * (lam N k * W.bhat) - Es / (N : ℝ) := by
            rw [hqb]; congr 1; field_simp [hNk_pos.ne', hN_pos.ne']
        _ = lam N k * (W.x0 * W.bhat) - Es / (N : ℝ) := by ring
    have hsub2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (Eo - Es) = lam N k - Es := by
      have h1 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo = lam N k - ((k : ℝ) / (N : ℝ)) * Es := by
        linarith only [hmix]
      have h2 : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (Eo - Es) =
          (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Eo - (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es := by ring
      rw [h2, h1]
      field_simp [hN_pos.ne']; ring
    rw [hsub1, hsub2] at hmul
    have h3 : (((N : ℝ) - 1) / (N : ℝ)) * Es = Es - Es / (N : ℝ) := by
      field_simp [hN_pos.ne']
    linarith only [hmul, h3]
  constructor
  · -- Deduce `W.x0 * W.bhat ≤ 1` from `0 ≤ ((N-1)/N) * Es ≤ lam * (1 - x0 * bhat)`!
    have hlhs_nn : 0 ≤ (((N : ℝ) - 1) / (N : ℝ)) * Es := mul_nonneg (div_nonneg (le_of_lt hNm1_pos) (le_of_lt hN_pos)) hEs_nn
    nlinarith only [hEs_ub, hlhs_nn, hlam_pos]
  · -- Part 2: `(3.4)` for `2 ≤ k`!
    intro hk2 s
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
    have hS0_jensen : (1 - 1 / (k : ℝ)) *
        ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)) ≤ Es := by
      have hpt : ∀ So ∈ S0, ((k : ℝ) - 1) * max (max (-ssum W.x So) 0 - s) 0 ≤
          ∑ j ∈ So, max (-ssum W.x (insert i0 (So.erase j))) 0 := by
        intro So hSo
        have hSc : So.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSo).1).2
        have hi0_not : i0 ∉ So := (Finset.mem_filter.mp hSo).2
        have hsum_Fs : ∑ j ∈ So, ssum W.x (insert i0 (So.erase j)) =
            (k : ℝ) * W.x0 + ((k : ℝ) - 1) * ssum W.x So := by
          have hterm : ∀ j ∈ So, ssum W.x (insert i0 (So.erase j)) = W.x0 + ssum W.x So - W.x j := by
            intro j hj
            have hi0_not' : i0 ∉ So.erase j := fun h => hi0_not (Finset.mem_of_mem_erase h)
            simp only [ssum, Finset.sum_insert hi0_not']
            have := Finset.add_sum_erase So W.x hj
            change W.x i0 + ∑ i ∈ So.erase j, W.x i = W.x i0 + ∑ i ∈ So, W.x i - W.x j
            linarith
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hSc, nsmul_eq_mul]
          change (k : ℝ) * (W.x0 + ssum W.x So) - ssum W.x So = _
          ring
        have hjensen : max (-(∑ j ∈ So, ssum W.x (insert i0 (So.erase j)))) 0 ≤
            ∑ j ∈ So, max (-ssum W.x (insert i0 (So.erase j))) 0 := by
          rw [max_le_iff]
          constructor
          · rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum (fun j _ => le_max_left _ _)
          · exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)
        rw [hsum_Fs] at hjensen
        have heq_pos : ((k : ℝ) - 1) * max (max (-ssum W.x So) 0 - s) 0 =
            max (-((k : ℝ) * W.x0 + ((k : ℝ) - 1) * ssum W.x So)) 0 := by
          have hks : ((k : ℝ) - 1) * s = (k : ℝ) * W.x0 := by
            dsimp only [s]; field_simp [hkm1_pos.ne']
          have hx0_pos : 0 < W.x0 := W.x0_pos
          have hs_pos : 0 < s := by dsimp only [s]; positivity
          rcases le_or_gt 0 (ssum W.x So) with hge | hlt
          · rw [max_eq_right (by linarith : -ssum W.x So ≤ 0), max_eq_right (by linarith),
              mul_zero, max_eq_right (by nlinarith only [hk_pos, hx0_pos, hkm1_pos, hge])]
          · rw [max_eq_left (by linarith : 0 ≤ -ssum W.x So),
              mul_max_of_nonneg _ _ (le_of_lt hkm1_pos), mul_zero, mul_sub, hks]
            congr 1; ring
        rwa [heq_pos]
      have hsum_le := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hsum_le
      have hswap := star_exchange_sum hk hkN (fun Ss _ _ => max (-ssum W.x Ss) 0)
      rw [← hswap] at hsum_le
      have hRHS : ∑ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
          ((N : ℝ) - (k : ℝ)) * ((N - 1).choose (k - 1) : ℝ) * Es := by
        have hcon : ∀ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)), max (-ssum W.x Ss) 0 =
            ((N : ℝ) - (k : ℝ)) * max (-ssum W.x Ss) 0 := by
          intro Ss hSs
          rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2, nsmul_eq_mul,
            Nat.cast_sub (le_of_lt hkN)]
        rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
        dsimp only [Es]; field_simp [hC1_pos.ne']
      rw [hRHS, mul_comm ((N : ℝ) - (k : ℝ)) ((N - 1).choose (k - 1) : ℝ), hid_ex] at hsum_le
      have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt (mul_pos hC0_pos hk_pos))
      have hL : ((k : ℝ) - 1) * (∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) /
          (((N - 1).choose k : ℝ) * (k : ℝ)) =
          (1 - 1 / (k : ℝ)) * ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)) := by
        field_simp [hC0_pos.ne', hk_pos.ne']
      have hR : ((N - 1).choose k : ℝ) * (k : ℝ) * Es / (((N - 1).choose k : ℝ) * (k : ℝ)) = Es := by
        field_simp [hC0_pos.ne', hk_pos.ne']
      rwa [hL, hR] at hdiv
    have hS1_triv : (∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ) ≤ Es := by
      dsimp only [Es]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun Ss _ => ?_)) (le_of_lt hC1_pos)
      have hs_nn : 0 ≤ s := by
        dsimp only [s]
        have hk_one : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) W.x0_pos.le) (sub_nonneg.mpr hk_one)
      exact max_le (by linarith [le_max_left (-ssum W.x Ss) 0]) (le_max_right _ _)
    have hsplit_avg : avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) =
        ((k : ℝ) / (N : ℝ)) * ((∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ)) +
        (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)) := by
      have hd : Disjoint S1 S0 := by
        rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hu : S1 ∪ S0 = kSets N k := by ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
      unfold avgK; rw [← hu, Finset.sum_union hd, add_div]
      congr 1
      · field_simp [hN_pos.ne', hC1_pos.ne', hC_pos.ne']
        linear_combination (∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) * hid_C1
      · field_simp [hN_pos.ne', hC0_pos.ne', hC_pos.ne']
        linear_combination (∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) * hid_C0
    have h1v_nn : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hk
    have hcomb : (1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤
        (((N : ℝ) - 1) / (N : ℝ)) * Es := by
      rw [hsplit_avg, mul_add]
      have ha : (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) *
          ((∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ))) ≤
          (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) * Es) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1_triv (div_nonneg (le_of_lt hk_pos) (le_of_lt hN_pos))) h1v_nn
      have hb : (1 - 1 / (k : ℝ)) * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
          ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ))) ≤
          (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es := by
        calc (1 - 1 / (k : ℝ)) * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
              ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)))
            = (((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
              ((1 - 1 / (k : ℝ)) * ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ))) := by ring
          _ ≤ (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es :=
              mul_le_mul_of_nonneg_left hS0_jensen (div_nonneg (le_of_lt hNk_pos) (le_of_lt hN_pos))
      have hwsum : (1 - 1 / (k : ℝ)) * ((k : ℝ) / (N : ℝ)) + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) =
          ((N : ℝ) - 1) / (N : ℝ) := by
        field_simp [hk_pos.ne', hN_pos.ne']; ring
      calc (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) *
              ((∑ Ss ∈ S1, max (max (-ssum W.x Ss) 0 - s) 0) / ((N - 1).choose (k - 1) : ℝ))) +
           (1 - 1 / (k : ℝ)) * ((((N : ℝ) - (k : ℝ)) / (N : ℝ)) *
              ((∑ So ∈ S0, max (max (-ssum W.x So) 0 - s) 0) / ((N - 1).choose k : ℝ)))
          ≤ (1 - 1 / (k : ℝ)) * (((k : ℝ) / (N : ℝ)) * Es) + (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * Es := by
            exact add_le_add ha hb
        _ = ((1 - 1 / (k : ℝ)) * ((k : ℝ) / (N : ℝ)) + (((N : ℝ) - (k : ℝ)) / (N : ℝ))) * Es := by ring
        _ = (((N : ℝ) - 1) / (N : ℝ)) * Es := by rw [hwsum]
    exact hcomb.trans hEs_ub

/-- Lemma 3.2 lower bound `(3.6)`: for normalized weights `W` and any `h : ℝ`,
`W.dp ≥ 2 * h - W.mu * h^2 / lam N k + ((N - 1) / N) * W.gamma * (W.x0 - h / k)^2`. -/
lemma lemma_3_2_lb {N k : ℕ} (W : NormWeights N k) (h : ℝ) :
    2 * h - W.mu * h ^ 2 / lam N k +
      (((N : ℝ) - 1) / (N : ℝ)) * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 ≤ W.dp := by
  have hk := W.hk; have hkN := W.hkN
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let S1 := (kSets N k).filter (fun S => i0 ∈ S)
  let S0 := (kSets N k).filter (fun S => i0 ∉ S)
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC0_pos : (0 : ℝ) < ((N - 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N - 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let q : ℝ := ((N : ℝ) - (k : ℝ)) / (N : ℝ)
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hN_pos.ne']; ring
  have hp_pos : 0 < p := div_pos hk_pos hN_pos
  have hq_pos : 0 < q := div_pos hNk_pos hN_pos
  have hid_C1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have h1 : N - 1 + 1 = N := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at this; linarith
    exact_mod_cast hnat
  have hid_C0 : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N : ℝ) - (k : ℝ)) * (N.choose k : ℝ) := by
    have hnat : N * (N - 1).choose k = (N - k) * N.choose k := by
      have hsum : (N - 1).choose (k - 1) + (N - 1).choose k = N.choose k := by
        have := Nat.choose_succ_succ (N - 1) (k - 1)
        have h1 : (N - 1).succ = N := by omega
        have h2 : (k - 1).succ = k := by omega
        rw [h1, h2] at this; linarith
      have h1 : N * (N - 1).choose (k - 1) = k * N.choose k := by exact_mod_cast hid_C1
      have h2 : N * (N - 1).choose (k - 1) + N * (N - 1).choose k = N * N.choose k := by rw [← Nat.mul_add, hsum]
      have h3 : k * N.choose k + (N - k) * N.choose k = N * N.choose k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hkN)]
      omega
    have hc : (N : ℝ) * ((N - 1).choose k : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  have hid_ex : ((N - 1).choose (k - 1) : ℝ) * ((N : ℝ) - (k : ℝ)) = ((N - 1).choose k : ℝ) * (k : ℝ) := by
    have hnat : (N - 1).choose (k - 1) * (N - k) = (N - 1).choose k * k := by
      have := Nat.choose_succ_right_eq (N - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : N - 1 - (k - 1) = N - k := by omega
      rw [h1, h2] at this; linarith
    have hc : ((N - 1).choose (k - 1) : ℝ) * ((N - k : ℕ) : ℝ) = ((N - 1).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (le_of_lt hkN)] at hc
  let P0 := (kSets N k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  have hpt : ∀ So ∈ P0,
      p * q * (W.x0 - h / (k : ℝ)) ^ 2 ≤
      p * ((∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) +
      q * (ssum W.x So - h) ^ 2 := by
    intro So hSo
    have hSo' := Finset.mem_filter.mp hSo
    have hSc : So.card = k := (Finset.mem_powersetCard.mp hSo'.1).2
    have hi0_not : i0 ∉ So := hSo'.2.1
    let A : ℝ := (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h)) / (k : ℝ)
    let B : ℝ := ssum W.x So - h
    let c : ℝ := 1 - 1 / (k : ℝ)
    have hA_diff : A - c * B = W.x0 - h / (k : ℝ) := by
      have hsum_Fs : ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) =
          (k : ℝ) * (W.x0 - h) + ((k : ℝ) - 1) * ssum W.x So := by
        have hterm : ∀ j ∈ So, ssum W.x (insert i0 (So.erase j)) - h = (W.x0 - h + ssum W.x So) - W.x j := by
          intro j hj
          have hi0_not' : i0 ∉ So.erase j := fun h => hi0_not (Finset.mem_of_mem_erase h)
          simp only [ssum, Finset.sum_insert hi0_not']
          have := Finset.add_sum_erase So W.x hj
          change W.x i0 + ∑ i ∈ So.erase j, W.x i - h = W.x i0 - h + ∑ i ∈ So, W.x i - W.x j
          linarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hSc, nsmul_eq_mul]
        change (k : ℝ) * (W.x0 - h + ssum W.x So) - ssum W.x So = _
        ring
      dsimp only [A, B, c]
      rw [hsum_Fs]; field_simp [hk_pos.ne']; ring
    have hc_le1 : c ^ 2 ≤ 1 := by
      have hc0 : 0 ≤ c := by dsimp only [c]; rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hk
      have hc1 : c ≤ 1 := by
        dsimp only [c]
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith
      nlinarith only [hc0, hc1]
    have hCS_alg : p * q * (A - c * B) ^ 2 ≤ p * A ^ 2 + q * B ^ 2 := by
      have hid : p * A ^ 2 + q * B ^ 2 - p * q * (A - c * B) ^ 2 =
          (p * A + q * c * B) ^ 2 + q * (1 - c ^ 2) * B ^ 2 +
          (1 - (p + q)) * (p * A ^ 2 + q * c ^ 2 * B ^ 2) := by ring
      rw [hpq, sub_self, zero_mul, add_zero] at hid
      have h1 : 0 ≤ (p * A + q * c * B) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ q * (1 - c ^ 2) * B ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hq_pos) (by linarith only [hc_le1])) (sq_nonneg _)
      linarith only [hid, h1, h2]
    have hJen : A ^ 2 ≤ (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ) := by
      have hsq : (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h)) ^ 2 ≤
          (So.card : ℝ) * ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [hSc] at hsq
      dsimp only [A]
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]
      nlinarith only [hsq, hk_pos]
    rw [← hA_diff]
    have h1 := mul_le_mul_of_nonneg_left hJen (le_of_lt hp_pos)
    linarith only [hCS_alg, h1]
  have hsum_P0 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_P0
  have hterm1_le : (∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) /
      ((N - 1).choose k : ℝ) ≤
      (∑ Ss ∈ S1.filter (fun S => 0 < ssum W.x S), (ssum W.x Ss - h) ^ 2) / ((N - 1).choose (k - 1) : ℝ) := by
    rw [← Finset.sum_div, div_div]
    have hP0_sub : ∑ So ∈ P0, ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 ≤
        ∑ So ∈ S0, ∑ j ∈ So,
          if 0 < ssum W.x (insert i0 (So.erase j)) then (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 else 0 := by
      have hsub : P0 ⊆ S0 := by
        intro S hS; simp only [P0, S0, Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1⟩
      calc ∑ So ∈ P0, ∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2
          ≤ ∑ So ∈ P0, ∑ j ∈ So,
              if 0 < ssum W.x (insert i0 (So.erase j)) then (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 else 0 := by
            refine Finset.sum_le_sum (fun So hSo => Finset.sum_le_sum (fun j hj => ?_))
            have hSo' := Finset.mem_filter.mp hSo
            have hi0_not' : i0 ∉ So.erase j := fun h => hSo'.2.1 (Finset.mem_of_mem_erase h)
            have hFs_ge : ssum W.x So ≤ ssum W.x (insert i0 (So.erase j)) := by
              simp only [ssum, Finset.sum_insert hi0_not']
              linarith [Finset.add_sum_erase So W.x hj, W.hmax j]
            rw [if_pos (lt_of_lt_of_le hSo'.2.2 hFs_ge)]
        _ ≤ ∑ So ∈ S0, ∑ j ∈ So,
              if 0 < ssum W.x (insert i0 (So.erase j)) then (ssum W.x (insert i0 (So.erase j)) - h) ^ 2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    rw [← star_exchange_sum hk hkN (fun Ss _ _ => if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0)] at hP0_sub
    have hRHS_eq : ∑ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)),
          (if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0) =
        ((N : ℝ) - (k : ℝ)) * ∑ Ss ∈ S1.filter (fun S => 0 < ssum W.x S), (ssum W.x Ss - h) ^ 2 := by
      have hcon : ∀ Ss ∈ S1, ∑ _j ∈ (Ssᶜ : Finset (Fin N)),
            (if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0) =
          ((N : ℝ) - (k : ℝ)) * (if 0 < ssum W.x Ss then (ssum W.x Ss - h) ^ 2 else 0) := by
        intro Ss hSs
        rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSs).1).2, nsmul_eq_mul,
          Nat.cast_sub (le_of_lt hkN)]
      rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, ← Finset.sum_filter]
    rw [hRHS_eq] at hP0_sub
    have hdiv := div_le_div_of_nonneg_right hP0_sub (le_of_lt (mul_pos hk_pos hC0_pos))
    refine hdiv.trans_eq ?_
    rw [mul_comm (k : ℝ) ((N - 1).choose k : ℝ), ← hid_ex]
    field_simp [hNk_pos.ne', hC1_pos.ne']
  have havg_ineq : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 ≤
      avgK N k (fun S => if 0 < ssum W.x S then (ssum W.x S - h) ^ 2 else 0) := by
    have hdiv := div_le_div_of_nonneg_right hsum_P0 (le_of_lt hC0_pos)
    have hdiv' : p * q * (W.x0 - h / (k : ℝ)) ^ 2 * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) ≤
        p * ((∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) / ((N - 1).choose k : ℝ)) +
        q * ((∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ)) := by
      have hL : (P0.card : ℝ) * (p * q * (W.x0 - h / (k : ℝ)) ^ 2) / ((N - 1).choose k : ℝ) =
          p * q * (W.x0 - h / (k : ℝ)) ^ 2 * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) := by ring
      have hR : (p * (∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) +
            q * ∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ) =
          p * ((∑ So ∈ P0, (∑ j ∈ So, (ssum W.x (insert i0 (So.erase j)) - h) ^ 2) / (k : ℝ)) / ((N - 1).choose k : ℝ)) +
          q * ((∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ)) := by ring
      linarith only [hdiv, hL, hR]
    have h1 := mul_le_mul_of_nonneg_left hterm1_le (le_of_lt hp_pos)
    have hcomb : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 ≤
        p * ((∑ Ss ∈ S1.filter (fun S => 0 < ssum W.x S), (ssum W.x Ss - h) ^ 2) / ((N - 1).choose (k - 1) : ℝ)) +
        q * ((∑ So ∈ P0, (ssum W.x So - h) ^ 2) / ((N - 1).choose k : ℝ)) := by
      have hL : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 =
          p * q * (W.x0 - h / (k : ℝ)) ^ 2 * ((P0.card : ℝ) / ((N - 1).choose k : ℝ)) := by
        unfold NormWeights.gamma; ring
      rw [hL]; linarith only [hdiv', h1]
    refine hcomb.trans_eq ?_
    have hd : Disjoint S1 S0 := by
      rw [Finset.disjoint_left]; intro S h1 h2; simp only [S1, S0, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hu : S1 ∪ S0 = kSets N k := by ext S; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]; tauto
    unfold avgK; rw [← hu, Finset.sum_union hd, add_div]
    have hP0_eq : P0 = S0.filter (fun S => 0 < ssum W.x S) := by
      ext S; simp only [P0, S0, Finset.mem_filter]; tauto
    rw [hP0_eq, Finset.sum_filter (s := S1), Finset.sum_filter (s := S0)]
    congr 1
    · dsimp only [p]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN_pos.ne' hC1_pos.ne') hC_pos.ne']
      linear_combination -(∑ x ∈ S1, if 0 < ssum W.x x then (ssum W.x x - h) ^ 2 else 0) * hid_C1
    · dsimp only [q]
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN_pos.ne' hC0_pos.ne') hC_pos.ne']
      linear_combination -(∑ x ∈ S0, if 0 < ssum W.x x then (ssum W.x x - h) ^ 2 else 0) * hid_C0
  have hexpand : avgK N k (fun S => if 0 < ssum W.x S then (ssum W.x S - h) ^ 2 else 0) =
      lam N k * W.dp - 2 * h * lam N k + W.mu * h ^ 2 := by
    have hpt_exp : ∀ S ∈ kSets N k,
        (if 0 < ssum W.x S then (ssum W.x S - h) ^ 2 else 0) =
        (max (ssum W.x S) 0) ^ 2 - 2 * h * max (ssum W.x S) 0 +
          (if 0 < ssum W.x S then (1 : ℝ) else 0) * h ^ 2 := by
      intro S _
      rcases lt_or_ge 0 (ssum W.x S) with hpos | hle
      · rw [if_pos hpos, if_pos hpos, max_eq_left (le_of_lt hpos)]; ring
      · rw [if_neg (not_lt.mpr hle), if_neg (not_lt.mpr hle), max_eq_right hle]; ring
    unfold avgK
    rw [Finset.sum_congr rfl hpt_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, add_div, sub_div, mul_div_assoc]
    have h1 : (∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) = lam N k * W.dp := by
      unfold NormWeights.dp avgK; field_simp [hlam_pos.ne']
    have h2 : (∑ S ∈ kSets N k, max (ssum W.x S) 0) / (N.choose k : ℝ) = lam N k := W.hnorm
    have h3 : (∑ S ∈ kSets N k, if 0 < ssum W.x S then (1 : ℝ) else 0) / (N.choose k : ℝ) = W.mu := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [h1, h2]
    have h3' : (∑ i ∈ kSets N k, if 0 < ssum W.x i then (1 : ℝ) else 0) * h ^ 2 / (N.choose k : ℝ) = W.mu * h ^ 2 := by
      rw [mul_div_right_comm, h3]
    rw [h3']
  rw [hexpand] at havg_ineq
  have hpq_lam : p * q / lam N k = ((N : ℝ) - 1) / (N : ℝ) := by
    dsimp only [p, q]; unfold lam
    field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', hNk_pos.ne']
  have hdiv := div_le_div_of_nonneg_right havg_ineq (le_of_lt hlam_pos)
  have hL : p * q * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 / lam N k =
      (((N : ℝ) - 1) / (N : ℝ)) * W.gamma * (W.x0 - h / (k : ℝ)) ^ 2 := by
    rw [← hpq_lam]; ring
  have hR : (lam N k * W.dp - 2 * h * lam N k + W.mu * h ^ 2) / lam N k =
      W.dp - 2 * h + W.mu * h ^ 2 / lam N k := by
    field_simp [hlam_pos.ne']
  rw [hL, hR] at hdiv
  linarith only [hdiv]

/-- Per-group exchange inequality for Lemma 3.2 upper bound `(3.7)` (lines 708-741 of Fan-Chen). -/
lemma lemma_3_2_group_bound {N k : ℕ} (W : NormWeights N k)
    (H : ℝ) (hH_x0 : W.x0 ≤ H) (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H)
    (R : Finset (Fin N)) (hR : R.card = k - 1) (l : Fin N) (_hl : l ∉ R)
    (hyl : ssum W.x R + W.x l < 0) :
    let q : ℝ := ((N : ℝ) - (k : ℝ)) / (N : ℝ)
    let p : ℝ := (k : ℝ) / (N : ℝ)
    let t : ℝ := ssum W.x R
    let J := (Rᶜ : Finset (Fin N)).filter (fun j => 0 < t + W.x j)
    ∑ j ∈ J, (W.x j - W.x l) * (t + q * (W.x j + W.x l)) ≤
      (q * H + p * W.d / (((N : ℝ) - (k : ℝ)) * H)) * ∑ j ∈ J, (W.x j - W.x l) := by
  intro q p t J
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hH_pos : 0 < H := lt_of_lt_of_le W.x0_pos hH_x0
  have hp_pos : 0 < p := div_pos hk_pos hN_pos
  have hq_pos : 0 < q := div_pos hNk_pos hN_pos
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hN_pos.ne']; ring
  have hd_nn : 0 ≤ W.d := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let Wsum : ℝ := ∑ j ∈ J, (W.x j - W.x l)
  let Nsum : ℝ := ∑ j ∈ J, (W.x j - W.x l) * (t + q * (W.x j + W.x l))
  have hterm_pos : ∀ j ∈ J, 0 < W.x j - W.x l := by
    intro j hj; have hyj : 0 < t + W.x j := (Finset.mem_filter.mp hj).2; linarith
  by_cases hJemp : J = ∅
  · simp [hJemp]
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
  have hW_pos : 0 < Wsum := Finset.sum_pos hterm_pos hJne
  let φ : ℝ := Nsum / Wsum
  have hN_eq : Nsum = φ * Wsum := by dsimp only [φ]; field_simp [hW_pos.ne']
  change Nsum ≤ (q * H + p * W.d / (((N : ℝ) - (k : ℝ)) * H)) * Wsum
  rw [hN_eq]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hW_pos)
  have hφ_le_pt : φ - q * H ≤ p * t := by
    have hpt : ∀ j ∈ J, (W.x j - W.x l) * (t + q * (W.x j + W.x l)) ≤
        (W.x j - W.x l) * (p * t + q * H) := by
      intro j hj
      have hxj : W.x j ≤ H := (W.hmax j).trans hH_x0
      have hval : t + q * (W.x j + W.x l) ≤ p * t + q * H := by
        have hid : t + q * (W.x j + W.x l) = (1 - q) * t + q * (W.x j + (t + W.x l)) := by ring
        rw [hid, show 1 - q = p by linarith only [hpq]]
        nlinarith only [hq_pos, hxj, hyl]
      exact mul_le_mul_of_nonneg_left hval (le_of_lt (hterm_pos j hj))
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.sum_mul] at hsum
    have h1 : φ ≤ p * t + q * H := by
      dsimp only [φ]; rw [div_le_iff₀ hW_pos]; linarith only [hsum]
    linarith only [h1]
  by_cases hle : φ ≤ q * H
  · have : 0 ≤ p * W.d / (((N : ℝ) - (k : ℝ)) * H) := by positivity
    linarith only [hle, this]
  push Not at hle
  have ht_pos : 0 < t := by nlinarith only [hle, hφ_le_pt, hp_pos]
  have hxl_abs : |W.x l| ≤ 1 := W.abs_le_one l
  have ht_lt1 : t < 1 := by
    have : -1 ≤ W.x l := (abs_le.mp hxl_abs).1
    linarith only [hyl, this]
  have hcompl_x : ∑ i ∈ (Rᶜ : Finset (Fin N)), W.x i = -t := by
    have := Finset.sum_add_sum_compl R W.x; rw [W.hsum] at this; dsimp only [t, ssum]; linarith
  have hcompl_card : ((Rᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hR]
    have hnat : N - (k - 1) = (N - k) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_sub (le_of_lt hkN), Nat.cast_one]
  have hW_ge : ((N : ℝ) - (k : ℝ)) * t ≤ Wsum := by
    calc ((N : ℝ) - (k : ℝ)) * t
        = ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcompl_card, hcompl_x]; ring
      _ ≤ ∑ i ∈ J, (t + W.x i) := by
            have hsub : J ⊆ (Rᶜ : Finset (Fin N)) := Finset.filter_subset _ _
            have hpart : ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) =
                (∑ i ∈ J, (t + W.x i)) + ∑ i ∈ (Rᶜ : Finset (Fin N)) \ J, (t + W.x i) := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
            have hnonpos : ∑ i ∈ (Rᶜ : Finset (Fin N)) \ J, (t + W.x i) ≤ 0 := by
              refine Finset.sum_nonpos (fun i hi => ?_)
              have hiR := (Finset.mem_sdiff.mp hi).1
              have hiJ := (Finset.mem_sdiff.mp hi).2
              simp only [J, Finset.mem_filter, hiR, true_and, not_lt] at hiJ
              exact hiJ
            linarith only [hpart, hnonpos]
      _ ≤ ∑ i ∈ J, (W.x i - W.x l) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            linarith only [hyl]
  have hnum_sq : ∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2) ≤
      ((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d := by
    have h1 : ∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2) ≤ ∑ j ∈ J, (t + W.x j) ^ 2 :=
      Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (t + W.x l)])
    have h2 : ∑ j ∈ J, (t + W.x j) ^ 2 ≤ ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h3 : ∑ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) ^ 2 =
        ((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + ∑ i ∈ (Rᶜ : Finset (Fin N)), (W.x i) ^ 2 := by
      have hexp : ∀ i ∈ (Rᶜ : Finset (Fin N)), (t + W.x i) ^ 2 = t ^ 2 + 2 * t * W.x i + (W.x i) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hcompl_card, ← Finset.mul_sum, hcompl_x]
      ring
    have h4 : ∑ i ∈ (Rᶜ : Finset (Fin N)), (W.x i) ^ 2 ≤ W.d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    linarith only [h1, h2, h3, h4]
  have hN_rew : Nsum = (1 - 2 * q) * t * Wsum + q * ∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2) := by
    dsimp only [Nsum, Wsum]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hNtφ : (N : ℝ) * t * φ ≤ ((k : ℝ) - 1) * t ^ 2 + W.d := by
    have hφ_eq : φ = (1 - 2 * q) * t + q * ((∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2)) / Wsum) := by
      dsimp only [φ]; rw [hN_rew, add_div, mul_div_cancel_right₀ _ hW_pos.ne', mul_div_assoc]
    have hB_nn : 0 ≤ ((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d := by
      have hNk1 : (0 : ℝ) ≤ (N : ℝ) - (k : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
        linarith
      nlinarith only [hNk1, sq_nonneg t, hd_nn]
    have hdiv_le : (∑ j ∈ J, ((t + W.x j) ^ 2 - (t + W.x l) ^ 2)) / Wsum ≤
        (((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d) / (((N : ℝ) - (k : ℝ)) * t) :=
      (div_le_div_of_nonneg_right hnum_sq (le_of_lt hW_pos)).trans
        (div_le_div_of_nonneg_left hB_nn (mul_pos hNk_pos ht_pos) hW_ge)
    have hφ_le : φ ≤ (1 - 2 * q) * t +
        q * ((((N : ℝ) - (k : ℝ) - 1) * t ^ 2 + W.d) / (((N : ℝ) - (k : ℝ)) * t)) := by
      rw [hφ_eq]; linarith only [mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hq_pos)]
    have hmul := mul_le_mul_of_nonneg_left hφ_le (le_of_lt (mul_pos hN_pos ht_pos))
    refine hmul.trans_eq ?_
    dsimp only [q]
    field_simp [hN_pos.ne', hNk_pos.ne', ht_pos.ne']
    ring
  have hbrack_nn : 0 ≤ ((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t := by
    have hH_mul : (k : ℝ) - 1 ≤ ((N : ℝ) - (k : ℝ)) * H := by
      have h1 := (div_le_iff₀ hNk_pos).mp hH_fl
      linarith only [h1]
    have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    nlinarith only [hH_mul, ht_lt1, hkm1_nn]
  have hpd_ge1 : p * W.d ≥ p * (N : ℝ) * t * (φ - q * H) + p * t * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) := by
    have hNq : (N : ℝ) * q = (N : ℝ) - (k : ℝ) := by dsimp only [q]; field_simp [hN_pos.ne']
    have hid : p * (N : ℝ) * t * (φ - q * H) + p * t * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) =
        p * ((N : ℝ) * t * φ - ((k : ℝ) - 1) * t ^ 2) := by
      linear_combination -p * t * H * hNq
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith only [hNtφ]) (le_of_lt hp_pos)
  have hpd_ge2 : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H + t) ≤ p * W.d := by
    have hpN : p * (N : ℝ) = (k : ℝ) := by dsimp only [p]; field_simp [hN_pos.ne']
    have h1 : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) ≤
        p * t * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) :=
      mul_le_mul_of_nonneg_right hφ_le_pt hbrack_nn
    have hid : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H + t) =
        (k : ℝ) * t * (φ - q * H) + (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H - ((k : ℝ) - 1) * t) := by ring
    have hkt : (k : ℝ) * t * (φ - q * H) = p * (N : ℝ) * t * (φ - q * H) := by rw [hpN]
    linarith only [hpd_ge1, h1, hid, hkt]
  have hpd_ge3 : (φ - q * H) * (((N : ℝ) - (k : ℝ)) * H) ≤ p * W.d := by
    have : 0 < (φ - q * H) * t := mul_pos (by linarith only [hle]) ht_pos
    linarith only [hpd_ge2, this]
  have hdiv : φ - q * H ≤ p * W.d / (((N : ℝ) - (k : ℝ)) * H) := by
    rw [le_div_iff₀ (mul_pos hNk_pos hH_pos)]
    exact hpd_ge3
  linarith only [hdiv]

/-- Antisymmetric cancellation and `(R, l)` grouping for positive-set exchanges. -/
lemma pos_exchange_group {N k : ℕ} (W : NormWeights N k)
    (φ : Finset (Fin N) → Fin N → Fin N → ℝ)
    (hφ_symm : ∀ R j l, φ R j l = φ R l j) :
    ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S),
      ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * φ (S.erase j) j l =
    ∑ R ∈ kSets N (k - 1),
      ∑ l ∈ (Rᶜ : Finset (Fin N)).filter (fun l => ssum W.x R + W.x l < 0),
        ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
          (W.x j - W.x l) * φ R j l := by
  have hk := W.hk; have hkN := W.hkN
  have hstep1 :
      ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S),
        ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * φ (S.erase j) j l =
      ∑ R ∈ kSets N (k - 1),
        ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
          ∑ l ∈ (Rᶜ : Finset (Fin N)), (W.x j - W.x l) * φ R j l := by
    let A1 := ((kSets N k).filter (fun S => 0 < ssum W.x S)).sigma (fun S => S)
    let B1 := (kSets N (k - 1)).sigma (fun R => (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j))
    let f1 : (_ : Finset (Fin N)) × Fin N → ℝ :=
      fun p => ∑ l ∈ (p.1ᶜ : Finset (Fin N)), (W.x p.2 - W.x l) * φ (p.1.erase p.2) p.2 l
    let g1 : (_ : Finset (Fin N)) × Fin N → ℝ :=
      fun q => ∑ l ∈ (q.1ᶜ : Finset (Fin N)), (W.x q.2 - W.x l) * φ q.1 q.2 l
    have hL1 : ∑ S ∈ (kSets N k).filter (fun S => 0 < ssum W.x S),
          ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * φ (S.erase j) j l = ∑ p ∈ A1, f1 p :=
      (Finset.sum_sigma _ _ f1).symm
    have hR1 : ∑ R ∈ kSets N (k - 1),
          ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
            ∑ l ∈ (Rᶜ : Finset (Fin N)), (W.x j - W.x l) * φ R j l = ∑ q ∈ B1, g1 q :=
      (Finset.sum_sigma _ _ g1).symm
    rw [hL1, hR1]
    refine Finset.sum_nbij'
      (fun p : (_ : Finset (Fin N)) × Fin N => ⟨p.1.erase p.2, p.2⟩)
      (fun q : (_ : Finset (Fin N)) × Fin N => ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨S, j⟩ hp
      simp only [A1, B1, Finset.mem_sigma, Finset.mem_filter, kSets, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_compl] at hp ⊢
      refine ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1.1], Finset.notMem_erase j S, ?_⟩
      have hs : ssum W.x (S.erase j) + W.x j = ssum W.x S := by
        unfold ssum; linarith [Finset.add_sum_erase S W.x hp.2]
      linarith [hp.1.2]
    · intro ⟨R, j⟩ hq
      simp only [A1, B1, Finset.mem_sigma, Finset.mem_filter, kSets, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_compl] at hq ⊢
      refine ⟨⟨by rw [Finset.card_insert_of_notMem hq.2.1, hq.1]; omega, ?_⟩, Finset.mem_insert_self j R⟩
      have hs : ssum W.x (insert j R) = W.x j + ssum W.x R := by
        unfold ssum; exact Finset.sum_insert hq.2.1
      linarith [hq.2.2]
    · intro ⟨S, j⟩ hp
      simp only [A1, Finset.mem_sigma] at hp
      exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
    · intro ⟨R, j⟩ hq
      simp only [B1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_compl] at hq
      exact Sigma.ext (Finset.erase_insert hq.2.1) (heq_of_eq rfl)
    · intro ⟨S, j⟩ hp
      simp only [A1, Finset.mem_sigma] at hp
      dsimp only [f1, g1]
      have hcompl : ((S.erase j)ᶜ : Finset (Fin N)) = insert j (Sᶜ : Finset (Fin N)) := by
        ext l; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
        by_cases hlj : l = j
        · subst hlj; simp [hp.2]
        · simp [hlj]
      rw [hcompl, Finset.sum_insert (by simp [hp.2])]
      simp
  rw [hstep1]
  refine Finset.sum_congr rfl (fun R hR => ?_)
  have hRc : R.card = k - 1 := (Finset.mem_powersetCard.mp hR).2
  set Jp := (Rᶜ : Finset (Fin N)).filter (fun i => 0 < ssum W.x R + W.x i)
  set Jn := (Rᶜ : Finset (Fin N)).filter (fun i => ssum W.x R + W.x i < 0)
  have hdisj : Disjoint Jp Jn := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Jp, Jn, Finset.mem_filter] at h1 h2; linarith
  have hunion : Jp ∪ Jn = (Rᶜ : Finset (Fin N)) := by
    ext i; simp only [Jp, Jn, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      have hiR : i ∉ R := Finset.mem_compl.mp hi
      have hins : insert i R ∈ kSets N k := by
        rw [kSets, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiR, hRc]; omega⟩
      have hne : ssum W.x R + W.x i ≠ 0 := by
        have := W.hnonzero (insert i R) hins
        unfold ssum at this ⊢; rw [Finset.sum_insert hiR] at this
        intro h0; exact this (by linarith)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; exact ⟨hi, hlt⟩
      · left; exact ⟨hi, hgt⟩
  have hsplit : ∀ j ∈ Jp, ∑ l ∈ (Rᶜ : Finset (Fin N)), (W.x j - W.x l) * φ R j l =
      (∑ l ∈ Jp, (W.x j - W.x l) * φ R j l) + ∑ l ∈ Jn, (W.x j - W.x l) * φ R j l := by
    intro j _; rw [← hunion, Finset.sum_union hdisj]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hzero : ∑ j ∈ Jp, ∑ l ∈ Jp, (W.x j - W.x l) * φ R j l = 0 := by
    have hneg : ∑ j ∈ Jp, ∑ l ∈ Jp, (W.x j - W.x l) * φ R j l =
        -(∑ j ∈ Jp, ∑ l ∈ Jp, (W.x j - W.x l) * φ R j l) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hφ_symm R j l]; ring
    linarith
  rw [hzero, zero_add, Finset.sum_comm]

/-- Lemma 3.2 upper bound `(3.7)`:
`d_+ ≤ ((N - k) / (N - 1)) * H + (μ + k / ((N - k)(N - 1) H)) * d`. -/
lemma lemma_3_2_ub {N k : ℕ} (W : NormWeights N k)
    (H : ℝ) (hH_x0 : W.x0 ≤ H) (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H) :
    W.dp ≤ (((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)) * H +
      (W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) * W.d := by
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hH_pos : 0 < H := lt_of_lt_of_le W.x0_pos hH_x0
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let q : ℝ := ((N : ℝ) - (k : ℝ)) / (N : ℝ)
  let M : ℝ := q * H + p * W.d / (((N : ℝ) - (k : ℝ)) * H)
  let Ppos := (kSets N k).filter (fun S => 0 < ssum W.x S)
  have hper1 : ∀ S ∈ kSets N k, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) = (N : ℝ) * ssum W.x S := by
    intro S hS
    have hSc : (S.card : ℝ) = (k : ℝ) := by exact_mod_cast (Finset.mem_powersetCard.mp hS).2
    have hcc : ((Sᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, Nat.cast_sub (le_of_lt hkN)]
    have hcs : ∑ l ∈ (Sᶜ : Finset (Fin N)), W.x l = -ssum W.x S := by
      have := Finset.sum_add_sum_compl S W.x; rw [W.hsum] at this; unfold ssum; linarith
    have hin : ∀ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) =
        ((N : ℝ) - (k : ℝ)) * W.x j + ssum W.x S := by
      intro j _; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcc, hcs]; ring
    rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hSc]
    change ((N : ℝ) - (k : ℝ)) * ssum W.x S + (k : ℝ) * ssum W.x S = (N : ℝ) * ssum W.x S
    ring
  have hper2 : ∀ S ∈ kSets N k,
      ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
      ((N : ℝ) - 1) * ((ssum W.x S) ^ 2 - lam N k * W.d) := by
    intro S hS
    have hSc : (S.card : ℝ) = (k : ℝ) := by exact_mod_cast (Finset.mem_powersetCard.mp hS).2
    have hcc : ((Sᶜ : Finset (Fin N)).card : ℝ) = (N : ℝ) - (k : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, Nat.cast_sub (le_of_lt hkN)]
    have hcs : ∑ l ∈ (Sᶜ : Finset (Fin N)), W.x l = -ssum W.x S := by
      have := Finset.sum_add_sum_compl S W.x; rw [W.hsum] at this; unfold ssum; linarith
    have hsq_split : (∑ j ∈ S, (W.x j) ^ 2) + ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2 = W.d :=
      Finset.sum_add_sum_compl S (fun i => (W.x i) ^ 2)
    have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [hN_pos.ne']; ring
    have hin : ∀ j ∈ S,
        ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
        ssum W.x S * (((N : ℝ) - (k : ℝ)) * W.x j + ssum W.x S) -
        p * ((N : ℝ) - (k : ℝ)) * (W.x j) ^ 2 - q * ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2 -
        W.x j * ssum W.x S := by
      intro j hj
      have her : ssum W.x (S.erase j) = ssum W.x S - W.x j := by
        unfold ssum; linarith [Finset.add_sum_erase S W.x hj]
      have hpt : ∀ l ∈ (Sᶜ : Finset (Fin N)),
          (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
          (ssum W.x S * W.x j - p * (W.x j) ^ 2) + (-ssum W.x S + W.x j) * W.x l - q * (W.x l) ^ 2 := by
        intro l _; rw [her]; dsimp only [p, q]; field_simp [hN_pos.ne']; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hcc, ← Finset.mul_sum, ← Finset.mul_sum, hcs]
      ring
    rw [Finset.sum_congr rfl hin, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hSc]
    have hsum1 : ∑ j ∈ S, ssum W.x S * (((N : ℝ) - (k : ℝ)) * W.x j + ssum W.x S) =
        (N : ℝ) * (ssum W.x S) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hSc]
      change ssum W.x S * (((N : ℝ) - (k : ℝ)) * ssum W.x S + (k : ℝ) * ssum W.x S) = _
      ring
    have hsum2 : ∑ j ∈ S, p * ((N : ℝ) - (k : ℝ)) * (W.x j) ^ 2 =
        p * ((N : ℝ) - (k : ℝ)) * ∑ j ∈ S, (W.x j) ^ 2 := by rw [← Finset.mul_sum]
    have hsum4 : ∑ j ∈ S, W.x j * ssum W.x S = (ssum W.x S) ^ 2 := by
      rw [← Finset.sum_mul]; change ssum W.x S * ssum W.x S = _; ring
    rw [hsum1, hsum2, hsum4]
    have hpNk : p * ((N : ℝ) - (k : ℝ)) = ((N : ℝ) - 1) * lam N k := by
      dsimp only [p]; unfold lam; field_simp [hN_pos.ne', hNm1_pos.ne']
    have hqk : q * (k : ℝ) = ((N : ℝ) - 1) * lam N k := by
      dsimp only [q]; unfold lam; field_simp [hN_pos.ne', hNm1_pos.ne']
    rw [hpNk]
    have hsub3 : (k : ℝ) * (q * ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2) =
        ((N : ℝ) - 1) * lam N k * ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2 := by
      linear_combination (∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x l) ^ 2) * hqk
    rw [hsub3]
    linear_combination -((N : ℝ) - 1) * lam N k * hsq_split
  have hG1 := pos_exchange_group W (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => rfl)
  have hG2 := pos_exchange_group W (fun R j l => ssum W.x R + q * (W.x j + W.x l)) (fun R j l => by ring)
  have hLHS1 : ∑ S ∈ Ppos, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * 1 =
      (N : ℝ) * (N.choose k : ℝ) * lam N k := by
    have h1 : ∀ S ∈ Ppos, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * 1 = (N : ℝ) * ssum W.x S := by
      intro S hS; simp_rw [mul_one]; exact hper1 S (Finset.mem_filter.mp hS).1
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hsum_pos : ∑ S ∈ Ppos, ssum W.x S = (N.choose k : ℝ) * lam N k := by
      have hnorm := W.hnorm; unfold avgK at hnorm
      have hsum_max : ∑ S ∈ kSets N k, max (ssum W.x S) 0 = ∑ S ∈ Ppos, ssum W.x S := by
        dsimp only [Ppos]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rcases lt_or_ge 0 (ssum W.x S) with hpos | hle
        · rw [if_pos hpos, max_eq_left (le_of_lt hpos)]
        · rw [if_neg (not_lt.mpr hle), max_eq_right hle]
      rw [← hsum_max]; field_simp [hC_pos.ne'] at hnorm ⊢; linarith
    rw [hsum_pos]; ring
  have hLHS2 : ∑ S ∈ Ppos, ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)),
        (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
      ((N : ℝ) - 1) * (N.choose k : ℝ) * lam N k * (W.dp - W.mu * W.d) := by
    have h2 : ∀ S ∈ Ppos,
        ∑ j ∈ S, ∑ l ∈ (Sᶜ : Finset (Fin N)), (W.x j - W.x l) * (ssum W.x (S.erase j) + q * (W.x j + W.x l)) =
        ((N : ℝ) - 1) * ((ssum W.x S) ^ 2 - lam N k * W.d) :=
      fun S hS => hper2 S (Finset.mem_filter.mp hS).1
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsq_pos : ∑ S ∈ Ppos, (ssum W.x S) ^ 2 = (N.choose k : ℝ) * lam N k * W.dp := by
      have hdp : W.dp = (∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) / lam N k := rfl
      have hsum_sq : ∑ S ∈ kSets N k, (max (ssum W.x S) 0) ^ 2 = ∑ S ∈ Ppos, (ssum W.x S) ^ 2 := by
        dsimp only [Ppos]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rcases lt_or_ge 0 (ssum W.x S) with hpos | hle
        · rw [if_pos hpos, max_eq_left (le_of_lt hpos)]
        · rw [if_neg (not_lt.mpr hle), max_eq_right hle, zero_pow two_ne_zero]
      rw [← hsum_sq]; field_simp [hC_pos.ne', hlam_pos.ne'] at hdp ⊢; linarith
    have hmu_eq : (Ppos.card : ℝ) = (N.choose k : ℝ) * W.mu := by
      dsimp only [NormWeights.mu, Ppos]; field_simp [hC_pos.ne']
    rw [hsq_pos, hmu_eq]; ring
  have hgroup_le :
      ∑ R ∈ kSets N (k - 1),
        ∑ l ∈ (Rᶜ : Finset (Fin N)).filter (fun l => ssum W.x R + W.x l < 0),
          ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
            (W.x j - W.x l) * (ssum W.x R + q * (W.x j + W.x l)) ≤
      M * ∑ R ∈ kSets N (k - 1),
        ∑ l ∈ (Rᶜ : Finset (Fin N)).filter (fun l => ssum W.x R + W.x l < 0),
          ∑ j ∈ (Rᶜ : Finset (Fin N)).filter (fun j => 0 < ssum W.x R + W.x j),
            (W.x j - W.x l) * 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun R hR => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun l hl => ?_)
    simp_rw [mul_one]
    have hRc : R.card = k - 1 := (Finset.mem_powersetCard.mp hR).2
    have hl' := Finset.mem_filter.mp hl
    exact lemma_3_2_group_bound W H hH_x0 hH_fl R hRc l (Finset.mem_compl.mp hl'.1) hl'.2
  rw [← hG2, hLHS2, ← hG1, hLHS1] at hgroup_le
  have hbase : ((N : ℝ) - 1) * (W.dp - W.mu * W.d) ≤ M * (N : ℝ) := by
    have hfac : 0 < (N.choose k : ℝ) * lam N k := mul_pos hC_pos hlam_pos
    nlinarith only [hgroup_le, hfac]
  have hdiv : W.dp - W.mu * W.d ≤ M * (N : ℝ) / ((N : ℝ) - 1) := by
    rw [le_div_iff₀ hNm1_pos]; linarith only [hbase]
  have hMN : M * (N : ℝ) / ((N : ℝ) - 1) =
      (((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)) * H +
      ((k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) * W.d := by
    dsimp only [M, p, q]
    field_simp [hN_pos.ne', hNm1_pos.ne', hNk_pos.ne', hH_pos.ne']
  rw [hMN] at hdiv
  linarith only [hdiv]

/-- Core spectral inequality of Proposition 3.3 for normalized weights with `2k < N` (`k ≥ 2`):
for both `u = w` and `u = 1 - w`, `u * ((r + e) * u - e) ≤ (1 - e) * (lam / d)`. -/
lemma prop_3_3_core {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (h2k : 2 * k < N) :
    let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
    let e : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1))
    let w : ℝ := W.dp / W.d
    w * ((r + e) * w - e) ≤ (1 - e) * (lam N k / W.d) ∧
    (1 - w) * ((r + e) * (1 - w) - e) ≤ (1 - e) * (lam N k / W.d) := by
  intro r e w
  have hk := W.hk; have hkN := W.hkN
  have h2kle : 2 * k ≤ N := le_of_lt h2k
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hd_pos : 0 < W.d := W.d_pos
  have hq1 : qEig N k 1 = r := qEig_one hk h2kle
  have hq2 : qEig N k 2 = e := qEig_two hk2 h2kle
  let oneVec : EuclideanSpace ℝ (KSet N k) := eInd (N := N) (k := k) ∅
  let fVec : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T : KSet N k => ssum W.x T.1)
  have hone_ofLp : ∀ T : KSet N k, oneVec.ofLp T = 1 := fun _ => by simp [oneVec, eInd]
  have hf_eq_sum : fVec = ∑ i : Fin N, W.x i • eInd (N := N) (k := k) {i} := by
    ext T
    simp only [fVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, eInd, Finset.singleton_subset_iff]
    unfold ssum
    have hfilt : (Finset.univ : Finset (Fin N)).filter (fun i => i ∈ T.1) = T.1 := by
      ext i; simp
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ T.1 <;> simp [hi]
  have hP_one : opP N k oneVec = oneVec := by
    have h := (opP_filtration h2kle).1 oneVec (Submodule.subset_span ⟨∅, le_rfl, rfl⟩)
    rwa [one_smul] at h
  have hP_f : opP N k fVec = (-r) • fVec := by
    rw [hf_eq_sum, map_sum]
    have hterm : ∀ i : Fin N, opP N k (W.x i • eInd (N := N) (k := k) {i}) =
        (r * W.x i) • oneVec + ((-r) * W.x i) • eInd (N := N) (k := k) {i} := by
      intro i
      rw [map_smul, opP_eInd h2kle {i} (by simpa using hk)]
      have hpow : ({i} : Finset (Fin N)).powerset = {∅, {i}} := by
        ext J; simp [Finset.subset_singleton_iff]
      rw [hpow, Finset.sum_pair (by simp : (∅ : Finset (Fin N)) ≠ {i})]
      simp only [Finset.card_singleton, hq1, Finset.card_empty, pow_zero, mul_one, pow_one,
        mul_neg_one, smul_add, smul_smul]
      change (W.x i * r) • oneVec + (W.x i * -r) • eInd {i} = _
      congr 1 <;> congr 1 <;> ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_smul]
    have hzero : (∑ i : Fin N, r * W.x i) = 0 := by rw [← Finset.mul_sum, W.hsum, mul_zero]
    rw [hzero, zero_smul, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul]
  have hsum_kset : ∀ g : Finset (Fin N) → ℝ,
      ∑ T : KSet N k, g T.1 = (N.choose k : ℝ) * avgK N k g := by
    intro g
    unfold avgK
    have h1 : ∑ T : KSet N k, g T.1 = ∑ S ∈ kSets N k, g S := by
      simpa [KSet, kSets] using (Finset.sum_coe_sort (kSets N k) g)
    rw [h1]; field_simp [hC_pos.ne']
  have hinner_one : inner ℝ oneVec oneVec = (N.choose k : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, hone_ofLp, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, KSet, nsmul_eq_mul]
    exact_mod_cast card_kSets N k
  have hinner_one_f : inner ℝ oneVec fVec = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, hone_ofLp, mul_one, fVec]
    rw [hsum_kset (ssum W.x), avgK_ssum hk (le_of_lt hkN) W.x, W.hsum, mul_zero, mul_zero]
  have hinner_f_f : inner ℝ fVec fVec = (N.choose k : ℝ) * lam N k * W.d := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, fVec]
    have h1 : ∑ T : KSet N k, ssum W.x T.1 * ssum W.x T.1 = ∑ T : KSet N k, (ssum W.x T.1) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, hsum_kset (fun S => (ssum W.x S) ^ 2), avgK_ssum_sq hk hkN W.hsum]
    change (N.choose k : ℝ) * (lam N k * W.d) = _; ring
  have hmain : ∀ (gVec : EuclideanSpace ℝ (KSet N k)) (s u : ℝ),
      (∀ T, 0 ≤ gVec.ofLp T) →
      (s = 1 ∨ s = -1) →
      inner ℝ oneVec gVec = (N.choose k : ℝ) * lam N k →
      inner ℝ fVec gVec = (s * u) * ((N.choose k : ℝ) * lam N k * W.d) →
      inner ℝ gVec gVec = u * ((N.choose k : ℝ) * lam N k * W.d) →
      u * ((r + e) * u - e) ≤ (1 - e) * (lam N k / W.d) := by
    intro gVec s u hg_nn hs h1g hfg hgg
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    let hVec : EuclideanSpace ℝ (KSet N k) := gVec - lam N k • oneVec - (s * u) • fVec
    have hmean_h : ∑ T : KSet N k, hVec.ofLp T = 0 := by
      have h1 : inner ℝ oneVec hVec = 0 := by
        dsimp only [hVec]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          h1g, hinner_one, hinner_one_f]; ring
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
      simpa [hone_ofLp, star_trivial] using h1
    have hinner_f_one : inner ℝ fVec oneVec = 0 := by rw [real_inner_comm, hinner_one_f]
    have horth_f : inner ℝ fVec hVec = 0 := by
      dsimp only [hVec]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hfg, hinner_f_one, hinner_f_f]; ring
    have horth_one : inner ℝ oneVec hVec = 0 := by
      dsimp only [hVec]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        h1g, hinner_one, hinner_one_f]; ring
    have hg_eq : gVec = lam N k • oneVec + (s * u) • fVec + hVec := by dsimp only [hVec]; abel
    have h1h : inner ℝ hVec oneVec = 0 := by rw [real_inner_comm, horth_one]
    have hfh : inner ℝ hVec fVec = 0 := by rw [real_inner_comm, horth_f]
    have hnorm_h : inner ℝ hVec hVec =
        (N.choose k : ℝ) * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2) := by
      have hexp : inner ℝ gVec gVec =
          (lam N k) ^ 2 * inner ℝ oneVec oneVec + (s * u) ^ 2 * inner ℝ fVec fVec + inner ℝ hVec hVec := by
        conv_lhs => rw [hg_eq]
        rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
          inner_add_right, inner_add_right, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial, hinner_one_f, hinner_f_one, horth_one, horth_f, h1h, hfh]
        ring
      rw [hgg, hinner_one, hinner_f_f] at hexp
      have hsu2 : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs2, one_mul]
      rw [hsu2] at hexp
      linarith only [hexp]
    have hPg_eq : inner ℝ gVec (opP N k gVec) =
        (lam N k) ^ 2 * inner ℝ oneVec oneVec - r * (s * u) ^ 2 * inner ℝ fVec fVec +
        inner ℝ hVec (opP N k hVec) := by
      conv_lhs => rw [hg_eq]
      rw [map_add, map_add, map_smul, map_smul, hP_one, hP_f, smul_smul]
      have h3 : inner ℝ oneVec (opP N k hVec) = 0 := by rw [opP_symm, hP_one, horth_one]
      have h4 : inner ℝ fVec (opP N k hVec) = 0 := by
        rw [opP_symm, hP_f, inner_smul_left]; simp [horth_f]
      rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, hinner_one_f, hinner_f_one, h1h, hfh, h3, h4]
      ring
    have hPg_nn : 0 ≤ inner ℝ gVec (opP N k gVec) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_nonneg (fun T _ => ?_)
      simp only [star_trivial]
      refine mul_nonneg ?_ (hg_nn T)
      change 0 ≤ (∑ T' : KSet N k, if Disjoint T.1 T'.1 then gVec.ofLp T' else 0) / ((N - k).choose k : ℝ)
      exact div_nonneg (Finset.sum_nonneg (fun T' _ => by split_ifs; exact hg_nn T'; exact le_rfl))
        (Nat.cast_nonneg _)
    have hPh_le : inner ℝ hVec (opP N k hVec) ≤ e * inner ℝ hVec hVec := by
      rw [← hq2]; exact opP_rayleigh_le hk2 h2kle hVec hmean_h
    rw [hinner_one, hinner_f_f, show (s * u) ^ 2 = u ^ 2 by rw [mul_pow, hs2, one_mul]] at hPg_eq
    have hcomb : 0 ≤ (N.choose k : ℝ) * ((lam N k) ^ 2 - r * u ^ 2 * lam N k * W.d +
        e * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2)) := by
      have hsub : e * inner ℝ hVec hVec =
          (N.choose k : ℝ) * (e * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2)) := by
        rw [hnorm_h]; ring
      linarith only [hPg_nn, hPg_eq, hPh_le, hsub]
    have hdiv1 : 0 ≤ (lam N k) ^ 2 - r * u ^ 2 * lam N k * W.d +
        e * (lam N k * W.d * u * (1 - u) - (lam N k) ^ 2) := by
      nlinarith only [hcomb, hC_pos]
    have hrearr : (u * ((r + e) * u - e)) * (lam N k * W.d) ≤ (1 - e) * (lam N k) ^ 2 := by
      linarith only [hdiv1]
    rw [← le_div_iff₀ (mul_pos hlam_pos hd_pos)] at hrearr
    refine hrearr.trans_eq ?_
    field_simp [hlam_pos.ne', hd_pos.ne']
  constructor
  · let fpVec : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T : KSet N k => max (ssum W.x T.1) 0)
    refine hmain fpVec 1 w (fun _ => le_max_right _ _) (Or.inl rfl) ?_ ?_ ?_
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, hone_ofLp, mul_one, fpVec]
      rw [hsum_kset (fun S => max (ssum W.x S) 0), W.hnorm]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, fVec, fpVec]
      have hpt : ∀ T : KSet N k, max (ssum W.x T.1) 0 * ssum W.x T.1 = (max (ssum W.x T.1) 0) ^ 2 := by
        intro T; rcases le_or_gt 0 (ssum W.x T.1) with h | h
        · rw [max_eq_left h]; ring
        · rw [max_eq_right (le_of_lt h)]; ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), hsum_kset (fun S => (max (ssum W.x S) 0) ^ 2)]
      have hdp : avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) = lam N k * W.dp := by
        unfold NormWeights.dp; field_simp [hlam_pos.ne']
      rw [hdp]; dsimp only [w]; field_simp [hd_pos.ne']
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, fpVec]
      have hpt : ∀ T : KSet N k, max (ssum W.x T.1) 0 * max (ssum W.x T.1) 0 = (max (ssum W.x T.1) 0) ^ 2 :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), hsum_kset (fun S => (max (ssum W.x S) 0) ^ 2)]
      have hdp : avgK N k (fun S => (max (ssum W.x S) 0) ^ 2) = lam N k * W.dp := by
        unfold NormWeights.dp; field_simp [hlam_pos.ne']
      rw [hdp]; dsimp only [w]; field_simp [hd_pos.ne']
  · let ymVec : EuclideanSpace ℝ (KSet N k) := WithLp.toLp 2 (fun T : KSet N k => max (-ssum W.x T.1) 0)
    have h1mw : 1 - w = W.dm / W.d := by
      dsimp only [w]; field_simp [hd_pos.ne']; linarith [W.dp_add_dm]
    refine hmain ymVec (-1) (1 - w) (fun _ => le_max_right _ _) (Or.inr rfl) ?_ ?_ ?_
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, hone_ofLp, mul_one, ymVec]
      rw [hsum_kset (fun S => max (-ssum W.x S) 0), W.avgK_neg_eq]
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, fVec, ymVec]
      have hpt : ∀ T : KSet N k, max (-ssum W.x T.1) 0 * ssum W.x T.1 = -((max (-ssum W.x T.1) 0) ^ 2) := by
        intro T; rcases le_or_gt 0 (-ssum W.x T.1) with h | h
        · rw [max_eq_left h]; ring
        · rw [max_eq_right (le_of_lt h)]; ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), Finset.sum_neg_distrib,
        hsum_kset (fun S => (max (-ssum W.x S) 0) ^ 2)]
      have hdm : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) = lam N k * W.dm := by
        unfold NormWeights.dm; field_simp [hlam_pos.ne']
      rw [hdm, h1mw]; field_simp [hd_pos.ne']
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, ymVec]
      have hpt : ∀ T : KSet N k, max (-ssum W.x T.1) 0 * max (-ssum W.x T.1) 0 = (max (-ssum W.x T.1) 0) ^ 2 :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun T _ => hpt T), hsum_kset (fun S => (max (-ssum W.x S) 0) ^ 2)]
      have hdm : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 2) = lam N k * W.dm := by
        unfold NormWeights.dm; field_simp [hlam_pos.ne']
      rw [hdm, h1mw]; field_simp [hd_pos.ne']

/-- Proposition 3.3 part 1 `(3.11)`: for `2k < N` (`k ≥ 2`) and `μ ≤ t * (k / N)`,
`1 + (1 + r) * w^2 ≤ (2 + r + t * (1 - r)) * w`. -/
lemma prop_3_3_w {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (h2k : 2 * k < N)
    (t : ℝ) (hmu : W.mu ≤ t * ((k : ℝ) / (N : ℝ))) :
    let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
    let w : ℝ := W.dp / W.d
    1 + (1 + r) * w ^ 2 ≤ (2 + r + t * (1 - r)) * w := by
  intro r w
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNk1_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  have hd_pos : 0 < W.d := W.d_pos
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hr_pos : 0 < r := div_pos hk_pos hNk_pos
  have hr_lt1 : r < 1 := by
    dsimp only [r]; rw [div_lt_one hNk_pos]
    have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
    linarith
  let e : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1))
  have he_le_r2 : e ≤ r ^ 2 := by
    dsimp only [e, r]
    rw [div_pow, div_le_div_iff₀ (mul_pos hNk_pos hNk1_pos) (sq_pos_of_pos hNk_pos)]
    have h2kr : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
    have hstep : (k : ℝ) * ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ)) ≤ (k : ℝ) ^ 2 * ((N : ℝ) - (k : ℝ) - 1) := by
      nlinarith only [hk_pos, h2kr]
    nlinarith only [hstep, hNk_pos]
  have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt hd_pos)
  have hw_le1 : w ≤ 1 := by
    dsimp only [w]; rw [div_le_one hd_pos]; linarith only [W.dp_add_dm, W.dm_nonneg]
  have hcore := (prop_3_3_core W hk2 h2k).2
  have hcs_h : lam N k / W.d ≤ w * (1 - w) := by
    have havg_nn : 0 ≤ avgK N k (fun S => (max (-ssum W.x S) 0 - lam N k + (1 - w) * ssum W.x S) ^ 2) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    have hexp : avgK N k (fun S => (max (-ssum W.x S) 0 - lam N k + (1 - w) * ssum W.x S) ^ 2) =
        lam N k * W.d * w * (1 - w) - (lam N k) ^ 2 := by
      have hpt : ∀ S ∈ kSets N k,
          (max (-ssum W.x S) 0 - lam N k + (1 - w) * ssum W.x S) ^ 2 =
          (1 - 2 * (1 - w)) * (max (-ssum W.x S) 0) ^ 2 + (1 - w) ^ 2 * (ssum W.x S) ^ 2 +
          (-2 * lam N k) * max (-ssum W.x S) 0 + (2 * (1 - w) * (-lam N k)) * ssum W.x S + (lam N k) ^ 2 := by
        intro S _
        have hfy : ssum W.x S * max (-ssum W.x S) 0 = -(max (-ssum W.x S) 0) ^ 2 := by
          rcases le_or_gt 0 (-ssum W.x S) with h | h
          · rw [max_eq_left h]; ring
          · rw [max_eq_right (le_of_lt h)]; ring
        linear_combination (2 * (1 - w)) * hfy
      unfold avgK
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, add_div, add_div, add_div, add_div,
        mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]
      have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
      have hcard : ((kSets N k).card : ℝ) = (N.choose k : ℝ) := by
        simp [kSets, Finset.card_powersetCard]
      rw [hcard, mul_div_cancel_left₀ _ hC_pos.ne']
      have hdm : (∑ S ∈ kSets N k, (max (-ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) = lam N k * W.dm := by
        unfold NormWeights.dm avgK; field_simp [hlam_pos.ne']
      have hf2 : (∑ S ∈ kSets N k, (ssum W.x S) ^ 2) / (N.choose k : ℝ) = lam N k * W.d :=
        avgK_ssum_sq hk hkN W.hsum
      have hy1 : (∑ S ∈ kSets N k, max (-ssum W.x S) 0) / (N.choose k : ℝ) = lam N k := W.avgK_neg_eq
      have hf1 : (∑ S ∈ kSets N k, ssum W.x S) / (N.choose k : ℝ) = 0 := by
        change avgK N k (ssum W.x) = 0; rw [avgK_ssum hk (le_of_lt hkN) W.x, W.hsum, mul_zero]
      rw [hdm, hf2, hy1, hf1]
      have hdm_eq : W.dm = (1 - w) * W.d := by
        dsimp only [w]; field_simp [hd_pos.ne']; linarith [W.dp_add_dm]
      rw [hdm_eq]; ring
    rw [hexp] at havg_nn
    rw [div_le_iff₀ hd_pos]
    nlinarith only [havg_nn, hlam_pos]
  have hr2_ineq : (1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) ≤ (1 - r ^ 2) * (lam N k / W.d) := by
    have hdiff : ((1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) - (1 - r ^ 2) * (lam N k / W.d)) -
        ((1 - w) * ((r + e) * (1 - w) - e) - (1 - e) * (lam N k / W.d)) =
        -(r ^ 2 - e) * (w * (1 - w) - lam N k / W.d) := by ring
    have hnonpos : -(r ^ 2 - e) * (w * (1 - w) - lam N k / W.d) ≤ 0 := by
      nlinarith only [he_le_r2, hcs_h]
    linarith only [hcore, hdiff, hnonpos]
  have hmu_pos := W.mu_pos_and_dp_ge.1
  have hdp_ge := W.mu_pos_and_dp_ge.2
  have hlam_d_le : lam N k / W.d ≤ W.mu * w := by
    dsimp only [w]
    rw [div_le_iff₀ hd_pos, mul_div_assoc', div_mul_cancel₀ _ hd_pos.ne']
    exact (div_le_iff₀ hmu_pos).mp hdp_ge |>.trans_eq (mul_comm _ _)
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith only [hr_pos, hr_lt1]
  have hstep : (1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) ≤ (1 - r ^ 2) * (t * ((k : ℝ) / (N : ℝ)) * w) := by
    refine hr2_ineq.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt h1r2_pos))
    exact hlam_d_le.trans (mul_le_mul_of_nonneg_right hmu hw_nn)
  have hkn_eq : (k : ℝ) / (N : ℝ) = r / (1 + r) := by
    dsimp only [r]; field_simp [hN_pos.ne', hNk_pos.ne']; ring
  rw [hkn_eq] at hstep
  have h1r_pos : 0 < 1 + r := by linarith only [hr_pos]
  have hfac : (1 - w) * ((r + r ^ 2) * (1 - w) - r ^ 2) = r * ((1 - w) * (1 - (1 + r) * w)) := by ring
  have hfacR : (1 - r ^ 2) * (t * (r / (1 + r)) * w) = r * (t * (1 - r) * w) := by
    field_simp [h1r_pos.ne']; ring
  rw [hfac, hfacR] at hstep
  have hcancel : (1 - w) * (1 - (1 + r) * w) ≤ t * (1 - r) * w := le_of_mul_le_mul_left hstep hr_pos
  linarith only [hcancel]

end MMSProof

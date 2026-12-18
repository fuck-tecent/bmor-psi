import Conjectures.PaperProblems.NonnegativeSubsetSums.Exchange

namespace MMSProof

open Finset BigOperators

/-- Proposition 3.3 part 2 (counting bound for `2k < N`, `k ≥ 2`):
for any weights with `0 ≤ ∑ x_i`, `((nonnegSets x k).card : ℝ) ≥ (k / (2 * (N - 1))) * C(N, k)`. -/
lemma prop_3_3_count {N k : ℕ} (hk2 : 2 ≤ k) (h2k : 2 * k < N)
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    ((k : ℝ) / (2 * ((N : ℝ) - 1))) * (N.choose k : ℝ) ≤ ((nonnegSets x k).card : ℝ) := by
  have hk : 1 ≤ k := by omega
  have hkN : k < N := by omega
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hNk1_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  by_cases hall : ∀ S ∈ kSets N k, 0 ≤ ssum x S
  · -- All `k`-sets are nonnegative, so `card = C(N, k)`!
    have heq : nonnegSets x k = kSets N k := by
      ext S; simp only [nonnegSets, Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hall S h⟩⟩
    rw [heq, show ((kSets N k).card : ℝ) = (N.choose k : ℝ) by simp [kSets, Finset.card_powersetCard]]
    have hfrac : (k : ℝ) / (2 * ((N : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by linarith only [hNm1_pos])]
      have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
      linarith
    nlinarith only [hfrac, hC_pos]
  · push Not at hall
    obtain ⟨Sneg, hSneg_mem, hSneg_lt⟩ := hall
    obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
    let y : Fin N → ℝ := x ∘ σ
    have hy_sum : 0 ≤ ∑ i : Fin N, y i := by
      have : ∑ i : Fin N, y i = ∑ i : Fin N, x i := Equiv.sum_comp σ x
      linarith
    have hy_max : ∀ i : Fin N, y i ≤ y ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩ :=
      fun i => hσ_anti (Nat.zero_le i.val)
    have hy_neg : ∃ S ∈ kSets N k, ssum y S < 0 := by
      refine ⟨Sneg.map σ.symm.toEmbedding, ?_, ?_⟩
      · rw [kSets, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hSneg_mem).2]⟩
      · unfold ssum at hSneg_lt ⊢; rw [Finset.sum_map]; simpa [y] using hSneg_lt
    have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := by
      refine Finset.card_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_
      · intro S hS
        rw [nonnegSets, Finset.mem_filter] at hS ⊢
        refine ⟨?_, ?_⟩
        · rw [kSets, Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS.1).2]⟩
        · unfold ssum; rw [Finset.sum_map]; exact hS.2
      · intro S₁ _ S₂ _ heq
        ext a
        have hmem : σ a ∈ S₁.map σ.toEmbedding ↔ σ a ∈ S₂.map σ.toEmbedding := by rw [heq]
        simpa [Finset.mem_map] using hmem
      · intro T hT
        rw [nonnegSets, Finset.mem_filter] at hT
        refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
        · rw [nonnegSets, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [kSets, Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT.1).2]⟩
          · unfold ssum at hT ⊢; rw [Finset.sum_map]; simpa [y] using hT.2
        · ext a; simp
    rw [← hcard_eq]
    obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
    have hcard_le : ((kSets N k).filter (fun S => 0 < ssum W.x S)).card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      rw [nonnegSets, Finset.mem_filter]
      exact ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    have hmu_le : W.mu * (N.choose k : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      have h1 : W.mu * (N.choose k : ℝ) = (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) := by
        unfold NormWeights.mu; field_simp [hC_pos.ne']
      rw [h1]; exact_mod_cast hcard_le
    let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
    let e : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1))
    let w : ℝ := W.dp / W.d
    have hcore := prop_3_3_core W hk2 h2k
    have hd_pos : 0 < W.d := W.d_pos
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp_ge := W.mu_pos_and_dp_ge.2
    have hlam_d_le : lam N k / W.d ≤ W.mu * w := by
      dsimp only [w]
      rw [div_le_iff₀ hd_pos, mul_div_assoc', div_mul_cancel₀ _ hd_pos.ne']
      exact (div_le_iff₀ hmu_pos).mp hdp_ge |>.trans_eq (mul_comm _ _)
    have he_lt_r : e < r := by
      dsimp only [e, r]
      rw [div_lt_div_iff₀ (mul_pos hNk_pos hNk1_pos) hNk_pos]
      have h2kr : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
      have hstep : (k : ℝ) * ((k : ℝ) - 1) < (k : ℝ) * ((N : ℝ) - (k : ℝ) - 1) := by
        nlinarith only [hk_pos, h2kr]
      nlinarith only [hstep, hNk_pos]
    have hr_lt1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one hNk_pos]
      have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
      linarith
    have h1me_pos : 0 < 1 - e := by linarith only [he_lt_r, hr_lt1]
    have he_nn : 0 ≤ e := by
      dsimp only [e]
      have hkm1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (by omega : 0 ≤ k - 1)
      positivity
    have hw_pos : 0 < w := by
      have hdp_pos : 0 < W.dp := lt_of_lt_of_le (div_pos (lam_pos hk hkN) hmu_pos) hdp_ge
      exact div_pos hdp_pos hd_pos
    have hmu_ge : (r - e) / (2 * (1 - e)) ≤ W.mu := by
      let u := max w (1 - w)
      have hu_ge_half : (1 : ℝ) / 2 ≤ u := by dsimp only [u]; rcases le_or_gt w (1/2) with h | h <;> [exact le_trans (by linarith) (le_max_right _ _); exact le_trans (le_of_lt h) (le_max_left _ _)]
      have hu_ge_w : w ≤ u := le_max_left _ _
      have hu_ineq : u * ((r + e) * u - e) ≤ (1 - e) * (W.mu * w) := by
        have hstep : u * ((r + e) * u - e) ≤ (1 - e) * (lam N k / W.d) := by
          dsimp only [u]; rcases le_total (1 - w) w with h | h
          · rw [max_eq_left h]; exact hcore.1
          · rw [max_eq_right h]; exact hcore.2
        exact hstep.trans (mul_le_mul_of_nonneg_left hlam_d_le (le_of_lt h1me_pos))
      have hbr_ge : (r - e) / 2 ≤ (r + e) * u - e := by
        have hre_pos : 0 < r + e := by linarith only [he_lt_r, he_nn]
        nlinarith only [hu_ge_half, hre_pos]
      have h1 : w * ((r - e) / 2) ≤ u * ((r + e) * u - e) := by
        have hbr_nn : 0 ≤ (r - e) / 2 := by linarith only [he_lt_r]
        nlinarith only [hu_ge_w, hbr_ge, hw_pos, hbr_nn]
      have h2 : (r - e) / 2 ≤ (1 - e) * W.mu := by
        nlinarith only [h1, hu_ineq, hw_pos]
      rw [div_le_iff₀ (by linarith only [h1me_pos])]
      linarith only [h2]
    have hratio : (r - e) / (2 * (1 - e)) = (k : ℝ) / (2 * ((N : ℝ) - 1)) := by
      have hnum : r - e = (k : ℝ) * ((N : ℝ) - 2 * (k : ℝ)) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1)) := by
        dsimp only [r, e]; field_simp [hNk_pos.ne', hNk1_pos.ne']; ring
      have hden : 1 - e = ((N : ℝ) - 1) * ((N : ℝ) - 2 * (k : ℝ)) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1)) := by
        dsimp only [e]; field_simp [hNk_pos.ne', hNk1_pos.ne']; ring
      have hN2k : (N : ℝ) - 2 * (k : ℝ) ≠ 0 := by
        have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
        linarith
      rw [hnum, hden, div_eq_div_iff
        (mul_ne_zero two_ne_zero (div_ne_zero (mul_ne_zero hNm1_pos.ne' hN2k) (mul_ne_zero hNk_pos.ne' hNk1_pos.ne')))
        (mul_ne_zero two_ne_zero hNm1_pos.ne')]
      ring
    rw [hratio] at hmu_ge
    exact (mul_le_mul_of_nonneg_right hmu_ge (le_of_lt hC_pos)).trans hmu_le

/-- Pointwise 5-term indicator identity for 4th-moment computation (for any `a b c d : Fin N`). -/
lemma fourth_moment_pt {N : ℕ} (b1 b2 b3 b4 : ℝ) (a b c d : Fin N) :
    let δ (u v : Fin N) : ℝ := if u = v then 1 else 0
    let E2 := δ a b + δ a c + δ a d + δ b c + δ b d + δ c d
    let E22 := δ a b * δ c d + δ a c * δ b d + δ a d * δ b c
    let E3 := δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d
    let E4 := δ a b * δ b c * δ c d
    (match ({a, b, c, d} : Finset (Fin N)).card with
      | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) =
      b4 + (b3 - b4) * E2 + (b2 - 2 * b3 + b4) * E22 + (b2 - 3 * b3 + 2 * b4) * E3 +
      ((b1 - b2) - 6 * (b2 - 2 * b3 + b4)) * E4 := by
  intro δ E2 E22 E3 E4
  dsimp only [E2, E22, E3, E4, δ]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      by_cases had : a = d
      · subst had; simp; ring
      · simp [had]; ring
    · by_cases had : a = d
      · subst had; simp [hac, Ne.symm hac]; ring
      · by_cases hcd : c = d
        · subst hcd; simp [hac]; ring
        · simp [hac, had, hcd]
  · by_cases hac : a = c
    · subst hac
      by_cases had : a = d
      · subst had; simp [hab, Ne.symm hab]; ring
      · by_cases hbd : b = d
        · subst hbd; simp [hab, Ne.symm hab]; ring
        · have hc3 : ({a, b, a, d} : Finset (Fin N)).card = 3 := by
            have hset : ({a, b, a, d} : Finset (Fin N)) = {a, b, d} := by ext x; simp; tauto
            rw [hset, Finset.card_insert_of_notMem (by simp [hab, had]),
              Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
          rw [hc3]; simp [hab, Ne.symm hab, had, hbd]
    · by_cases hbc : b = c
      · subst hbc
        by_cases had : a = d
        · subst had; simp [hab, Ne.symm hab]; ring
        · by_cases hbd : b = d
          · subst hbd; simp [hab]; ring
          · have hc3 : ({a, b, b, d} : Finset (Fin N)).card = 3 := by
              have hset : ({a, b, b, d} : Finset (Fin N)) = {a, b, d} := by ext x; simp
              rw [hset, Finset.card_insert_of_notMem (by simp [hab, had]),
                Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
            rw [hc3]; simp [hab, had, hbd]
      · by_cases had : a = d
        · subst had
          have hc3 : ({a, b, c, a} : Finset (Fin N)).card = 3 := by
            have hset : ({a, b, c, a} : Finset (Fin N)) = {a, b, c} := by ext x; simp; tauto
            rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
          rw [hc3]; simp [hab, Ne.symm hab, hac, Ne.symm hac, hbc]
        · by_cases hbd : b = d
          · subst hbd
            have hc3 : ({a, b, c, b} : Finset (Fin N)).card = 3 := by
              have hset : ({a, b, c, b} : Finset (Fin N)) = {a, b, c} := by ext x; simp; tauto
              rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
            rw [hc3]; simp [hab, hac, hbc, Ne.symm hbc]
          · by_cases hcd : c = d
            · subst hcd
              have hc3 : ({a, b, c, c} : Finset (Fin N)).card = 3 := by
                have hset : ({a, b, c, c} : Finset (Fin N)) = {a, b, c} := by ext x; simp
                rw [hset, Finset.card_insert_of_notMem (by simp [hab, hac]),
                  Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
              rw [hc3]; simp [hab, hac, hbc]
            · have hcard : ({a, b, c, d} : Finset (Fin N)).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
                  Finset.card_insert_of_notMem (by simp [hbc, hbd]),
                  Finset.card_insert_of_notMem (by simp [hcd]),
                  Finset.card_singleton]
              rw [hcard]; simp [hab, hac, had, hbc, hbd, hcd]

/-- Exact 4th-moment formula `avgK F^4` for zero-sum weights (`N ≥ 4`, `1 ≤ k < N`). -/
lemma avgK_ssum_fourth {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) (hN4 : 4 ≤ N)
    (x : Fin N → ℝ) (hsum : ∑ i : Fin N, x i = 0) :
    let θ : ℝ := ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1) / (((N : ℝ) - 2) * ((N : ℝ) - 3))
    avgK N k (fun S => (ssum x S) ^ 4) =
      lam N k * (3 * θ * (∑ i : Fin N, (x i) ^ 2) ^ 2 + (1 - 6 * θ) * ∑ i : Fin N, (x i) ^ 4) := by
  intro θ
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hNm2_pos : (0 : ℝ) < (N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < N))
  have hNm3_pos : (0 : ℝ) < (N : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast (by omega : 3 < N))
  let b1 : ℝ := (k : ℝ) / (N : ℝ)
  let b2 : ℝ := (k : ℝ) * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))
  let b3 : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))
  let b4 : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))
  have hcnt : ∀ (A : Finset (Fin N)), 1 ≤ A.card → A.card ≤ 4 →
      (((kSets N k).filter (fun S => A ⊆ S)).card : ℝ) / (N.choose k : ℝ) =
      match A.card with | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4 := by
    intro A hA1 hA4
    have hcard_eq : ((kSets N k).filter (fun S => A ⊆ S)).card =
        if A.card ≤ k then (N - A.card).choose (k - A.card) else 0 := by
      split_ifs with hAk
      · have hbij : ((kSets N k).filter (fun S => A ⊆ S)).card =
            ((Aᶜ : Finset (Fin N)).powersetCard (k - A.card)).card := by
          refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
          · intro S hS
            have hS' := Finset.mem_filter.mp hS
            rw [Finset.mem_powersetCard]
            refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS'.2,
              (Finset.mem_powersetCard.mp hS'.1).2]
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 := (Finset.mem_filter.mp hS₁).2
            have h2 := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
          · intro R hR
            rw [Finset.mem_powersetCard] at hR
            have hdisj : Disjoint R A := by
              rw [Finset.disjoint_left]; intro i hi; exact Finset.mem_compl.mp (hR.1 hi)
            refine ⟨R ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
            rw [Finset.card_union_of_disjoint hdisj, hR.2]; omega
        rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun S hS hAS => ?_))
        have := Finset.card_le_card hAS
        rw [(Finset.mem_powersetCard.mp hS).2] at this
        omega
    rw [hcard_eq]
    have hm_cases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
    have hstep1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    rcases hm_cases with h1 | h2 | h3 | h4
    · simp only [h1, if_pos hk]; dsimp only [b1]
      rw [div_eq_div_iff hC_pos.ne' hN_pos.ne']; linear_combination hstep1
    · simp only [h2]; dsimp only [b2]
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2]
        have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
          have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
          have ha : N - 2 + 1 = N - 1 := by omega
          have hb : k - 2 + 1 = k - 1 := by omega
          rw [ha, hb] at this; linarith
        have h2r : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) = ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
          have hc : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
              ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hk, Nat.cast_one] at hc
        rw [div_eq_div_iff hC_pos.ne' (mul_ne_zero hN_pos.ne' hNm1_pos.ne')]
        linear_combination (N : ℝ) * h2r + ((k : ℝ) - 1) * hstep1
      · rw [if_neg hk2]; have hk1 : k = 1 := by omega
        subst hk1; simp
    · simp only [h3]; dsimp only [b3]
      by_cases hk3 : 3 ≤ k
      · rw [if_pos hk3]
        have h2r : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) = ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
          have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
            have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
            have ha : N - 2 + 1 = N - 1 := by omega
            have hb : k - 2 + 1 = k - 1 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
              ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hk, Nat.cast_one] at hc
        have h3r : ((N : ℝ) - 2) * ((N - 3).choose (k - 3) : ℝ) = ((k : ℝ) - 2) * ((N - 2).choose (k - 2) : ℝ) := by
          have hnat : (N - 2) * (N - 3).choose (k - 3) = (k - 2) * (N - 2).choose (k - 2) := by
            have := Nat.add_one_mul_choose_eq (N - 3) (k - 3)
            have ha : N - 3 + 1 = N - 2 := by omega
            have hb : k - 3 + 1 = k - 2 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 2 : ℕ) : ℝ) * ((N - 3).choose (k - 3) : ℝ) =
              ((k - 2 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hc
        rw [div_eq_div_iff hC_pos.ne' (mul_ne_zero (mul_ne_zero hN_pos.ne' hNm1_pos.ne') hNm2_pos.ne')]
        linear_combination (N : ℝ) * ((N : ℝ) - 1) * h3r + (N : ℝ) * ((k : ℝ) - 2) * h2r +
          ((k : ℝ) - 1) * ((k : ℝ) - 2) * hstep1
      · rw [if_neg hk3]
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl <;> norm_num
    · simp only [h4]; dsimp only [b4]
      by_cases hk4 : 4 ≤ k
      · rw [if_pos hk4]
        have h2r : ((N : ℝ) - 1) * ((N - 2).choose (k - 2) : ℝ) = ((k : ℝ) - 1) * ((N - 1).choose (k - 1) : ℝ) := by
          have hnat : (N - 1) * (N - 2).choose (k - 2) = (k - 1) * (N - 1).choose (k - 1) := by
            have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
            have ha : N - 2 + 1 = N - 1 := by omega
            have hb : k - 2 + 1 = k - 1 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) =
              ((k - 1 : ℕ) : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hk, Nat.cast_one] at hc
        have h3r : ((N : ℝ) - 2) * ((N - 3).choose (k - 3) : ℝ) = ((k : ℝ) - 2) * ((N - 2).choose (k - 2) : ℝ) := by
          have hnat : (N - 2) * (N - 3).choose (k - 3) = (k - 2) * (N - 2).choose (k - 2) := by
            have := Nat.add_one_mul_choose_eq (N - 3) (k - 3)
            have ha : N - 3 + 1 = N - 2 := by omega
            have hb : k - 3 + 1 = k - 2 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 2 : ℕ) : ℝ) * ((N - 3).choose (k - 3) : ℝ) =
              ((k - 2 : ℕ) : ℝ) * ((N - 2).choose (k - 2) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hc
        have h4r : ((N : ℝ) - 3) * ((N - 4).choose (k - 4) : ℝ) = ((k : ℝ) - 3) * ((N - 3).choose (k - 3) : ℝ) := by
          have hnat : (N - 3) * (N - 4).choose (k - 4) = (k - 3) * (N - 3).choose (k - 3) := by
            have := Nat.add_one_mul_choose_eq (N - 4) (k - 4)
            have ha : N - 4 + 1 = N - 3 := by omega
            have hb : k - 4 + 1 = k - 3 := by omega
            rw [ha, hb] at this; linarith
          have hc : ((N - 3 : ℕ) : ℝ) * ((N - 4).choose (k - 4) : ℝ) =
              ((k - 3 : ℕ) : ℝ) * ((N - 3).choose (k - 3) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_ofNat] at hc
        rw [div_eq_div_iff hC_pos.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero hN_pos.ne' hNm1_pos.ne') hNm2_pos.ne') hNm3_pos.ne')]
        linear_combination (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * h4r +
          (N : ℝ) * ((N : ℝ) - 1) * ((k : ℝ) - 3) * h3r +
          (N : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * h2r +
          ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * hstep1
      · rw [if_neg hk4]
        have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk123 with rfl | rfl | rfl <;> norm_num
  have hexp4 : avgK N k (fun S => (ssum x S) ^ 4) =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        x a * x b * x c * x d *
          (match ({a, b, c, d} : Finset (Fin N)).card with
            | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) := by
    have hpt4 : ∀ S ∈ kSets N k, (ssum x S) ^ 4 =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          if ({a, b, c, d} : Finset (Fin N)) ⊆ S then x a * x b * x c * x d else 0 := by
      intro S _
      have h1 : (ssum x S) ^ 4 = (ssum x S) * ((ssum x S) * ((ssum x S) * (ssum x S))) := by ring
      rw [h1]
      have hs : ssum x S = ∑ i : Fin N, if i ∈ S then x i else 0 := by
        unfold ssum; rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [hs]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
      have hsub : ({a, b, c, d} : Finset (Fin N)) ⊆ S ↔ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S := by
        simp [Finset.insert_subset_iff]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
        simp [hsub, ha, hb, hc, hd, mul_assoc]
    unfold avgK
    rw [Finset.sum_congr rfl hpt4]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := kSets N k)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
    have hA1 : 1 ≤ ({a, b, c, d} : Finset (Fin N)).card :=
      Finset.card_pos.mpr ⟨a, by simp⟩
    have hA4 : ({a, b, c, d} : Finset (Fin N)).card ≤ 4 := by
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    rw [hcnt {a, b, c, d} hA1 hA4]
  rw [hexp4]
  let δ (u v : Fin N) : ℝ := if u = v then 1 else 0
  have hsum_zero : ∀ (f : Fin N → Fin N → Fin N → ℝ),
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * f b c d = 0 := by
    intro f
    have h1 : ∀ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * f b c d =
        x a * ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, f b c d := by
      intro a; simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.sum_mul, hsum, zero_mul]
  have hS0 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d = 0 := by
    simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * x d))
  have hpair_zero : ∀ (u : Fin N), ∑ v : Fin N, x v = 0 := fun _ => hsum
  have hS_E2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d) = 0 := by
    have h1 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a b = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * δ a b =
        (x a * x b * δ a b) * x c * x d by intros; ring]
      simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    have h2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a c = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * δ a c =
        (x a * x b * x c * δ a c) * x d by intros; ring]
      simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a d = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * δ a d =
        (x a * x b * δ a d * x d) * x c by intros; ring]
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      rw [← Finset.mul_sum, hsum, mul_zero]
    have h4 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b c = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * δ b c)))
    have h5 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b d = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * δ b d)))
    have h6 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ c d = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * δ c d)))
    have hsplit : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          x a * x b * x c * x d * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d) =
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a b) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a c) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ a d) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b c) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ b d) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * δ c d) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3, h4, h5, h6]; ring
  have hS_E3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d) = 0 := by
    have h1 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b c) = 0 := by
      simp_rw [show ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a b * δ b c) =
        (x a * x b * x c * (δ a b * δ b c)) * x d by intros; ring]
      simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
    have h2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b d) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      simp_rw [show ∀ c : Fin N, x a * x b * x c * x d * (δ a b * δ b d) =
        (x a * x b * x d * (δ a b * δ b d)) * x c by intros; ring]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have h3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ c d) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      simp_rw [show ∀ b : Fin N, x a * x b * x c * x d * (δ a c * δ c d) =
        (x a * x c * x d * (δ a c * δ c d)) * x b by intros; ring]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have h4 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ b c * δ c d) = 0 := by
      simpa [mul_assoc] using hsum_zero (fun b c d => x b * (x c * (x d * (δ b c * δ c d))))
    have hsplit : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          x a * x b * x c * x d * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d) =
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b c)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ b d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ c d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ b c * δ c d)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3, h4]; ring
  have hS_E22 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c) =
      3 * (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
    have hδ : ∀ u : Fin N, ∑ v : Fin N, x v * δ u v = x u := by
      intro u; dsimp only [δ]; simp [mul_ite]
    have h1 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ c d) =
        (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
      calc ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ c d)
          = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, (x a * (x b * δ a b)) * (x c * ∑ d : Fin N, x d * δ c d) := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_)))
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => by ring)
        _ = (∑ i : Fin N, x i * x i) * ∑ c : Fin N, x c * x c := by
              simp_rw [hδ, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hδ]
        _ = (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
              have hsq : ∀ i : Fin N, x i * x i = (x i) ^ 2 := fun i => by ring
              rw [Finset.sum_congr rfl (fun i _ => hsq i)]; ring
    have h2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ b d) =
        (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
      have hre : ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a c * δ b d) =
          (x a * (x c * δ a c)) * (x b * (x d * δ b d)) := by intros; ring
      simp_rw [hre, ← Finset.mul_sum, hδ]
      have hswap : ∀ a : Fin N,
          ∑ b : Fin N, ∑ c : Fin N, x a * (x c * δ a c) * (x b * x b) =
          ∑ c : Fin N, ∑ b : Fin N, x a * (x c * δ a c) * (x b * x b) := fun _ => Finset.sum_comm
      simp_rw [hswap, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hδ]
      simp_rw [show ∀ i : Fin N, x i * x i = (x i) ^ 2 by intro i; ring]; ring
    have h3 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a d * δ b c) =
        (∑ i : Fin N, (x i) ^ 2) ^ 2 := by
      have hre : ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a d * δ b c) =
          (x b * (x c * δ b c)) * (x a * (x d * δ a d)) := by intros; ring
      simp_rw [hre, ← Finset.mul_sum, hδ, ← Finset.sum_mul, ← Finset.mul_sum, hδ]
      simp_rw [show ∀ i : Fin N, x i * x i = (x i) ^ 2 by intro i; ring]; ring
    have hsplit : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          x a * x b * x c * x d * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c) =
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a b * δ c d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a c * δ b d)) +
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, x a * x b * x c * x d * (δ a d * δ b c)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3]; ring
  have hS_E4 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      x a * x b * x c * x d * (δ a b * δ b c * δ c d) = ∑ i : Fin N, (x i) ^ 4 := by
    have hδ : ∀ u : Fin N, ∑ v : Fin N, x v * δ u v = x u := by
      intro u; dsimp only [δ]; simp [mul_ite]
    have hre1 : ∀ a b c d : Fin N, x a * x b * x c * x d * (δ a b * δ b c * δ c d) =
        (x a * x b * x c * (δ a b * δ b c)) * (x d * δ c d) := by intros; ring
    simp_rw [hre1, ← Finset.mul_sum, hδ]
    have hre2 : ∀ a b c : Fin N, x a * x b * x c * (δ a b * δ b c) * x c =
        (x a * x b * δ a b) * ((x c) ^ 2 * δ b c) := by intros; ring
    simp_rw [hre2, ← Finset.mul_sum]
    have hδ2 : ∀ u : Fin N, ∑ v : Fin N, (x v) ^ 2 * δ u v = (x u) ^ 2 := by
      intro u; dsimp only [δ]; simp [mul_ite]
    simp_rw [hδ2]
    have hre3 : ∀ a b : Fin N, x a * x b * δ a b * (x b) ^ 2 = x a * ((x b) ^ 3 * δ a b) := by intros; ring
    simp_rw [hre3, ← Finset.mul_sum]
    have hδ3 : ∀ u : Fin N, ∑ v : Fin N, (x v) ^ 3 * δ u v = (x u) ^ 3 := by
      intro u; dsimp only [δ]; simp [mul_ite]
    simp_rw [hδ3]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsub_pt : ∀ a b c d : Fin N,
      x a * x b * x c * x d *
        (match ({a, b, c, d} : Finset (Fin N)).card with
          | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) =
      b4 * (x a * x b * x c * x d) +
      (b3 - b4) * (x a * x b * x c * x d * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d)) +
      (b2 - 2 * b3 + b4) * (x a * x b * x c * x d * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c)) +
      (b2 - 3 * b3 + 2 * b4) * (x a * x b * x c * x d * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d)) +
      ((b1 - b2) - 6 * (b2 - 2 * b3 + b4)) * (x a * x b * x c * x d * (δ a b * δ b c * δ c d)) := by
    intro a b c d
    rw [fourth_moment_pt b1 b2 b3 b4 a b c d]; ring
  have hpull4 : ∀ (c : ℝ) (f : Fin N → Fin N → Fin N → Fin N → ℝ),
      ∑ a : Fin N, ∑ b : Fin N, ∑ c' : Fin N, ∑ d : Fin N, c * f a b c' d =
      c * ∑ a : Fin N, ∑ b : Fin N, ∑ c' : Fin N, ∑ d : Fin N, f a b c' d := by
    intro c f; simp_rw [← Finset.mul_sum]
  simp_rw [hsub_pt, Finset.sum_add_distrib]
  rw [hpull4 b4, hpull4 (b3 - b4), hpull4 (b2 - 2 * b3 + b4), hpull4 (b2 - 3 * b3 + 2 * b4),
    hpull4 ((b1 - b2) - 6 * (b2 - 2 * b3 + b4)), hS0, hS_E2, hS_E22, hS_E3, hS_E4]
  have hid1 : b2 - 2 * b3 + b4 = lam N k * θ := by
    dsimp only [b2, b3, b4, θ]; unfold lam
    field_simp [hN_pos.ne', hNm1_pos.ne', hNm2_pos.ne', hNm3_pos.ne']; ring
  have hid2 : b1 - b2 = lam N k := by
    dsimp only [b1, b2]; unfold lam
    field_simp [hN_pos.ne', hNm1_pos.ne']; ring
  rw [hid1, hid2]; ring

/-- Lemma 3.4: 4th-moment bounds (`K ≤ max (3θ) (1 - 3θ)`, `E[Y^4]/λ ≤ K d^2 - d_+^3`, `d_+^3 + d_-^3 ≤ K d^2`, `d ≤ 4K`). -/
lemma lemma_3_4 {N k : ℕ} (W : NormWeights N k) (hN4 : 4 ≤ N) :
    let θ : ℝ := ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1) / (((N : ℝ) - 2) * ((N : ℝ) - 3))
    let K : ℝ := avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2)
    K ≤ max (3 * θ) (1 - 3 * θ) ∧
    avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k ≤ K * W.d ^ 2 - W.dp ^ 3 ∧
    W.dp ^ 3 + W.dm ^ 3 ≤ K * W.d ^ 2 ∧
    W.d ≤ 4 * K := by
  intro θ K
  have hk := W.hk; have hkN := W.hkN
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  have hd_pos : 0 < W.d := W.d_pos
  have hK_eq : K = 3 * θ + (1 - 6 * θ) * ((∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2) := by
    dsimp only [K]
    rw [avgK_ssum_fourth hk hkN hN4 W.x W.hsum]
    change lam N k * (3 * θ * W.d ^ 2 + (1 - 6 * θ) * ∑ i : Fin N, (W.x i) ^ 4) / (lam N k * W.d ^ 2) = _
    field_simp [hlam_pos.ne', hd_pos.ne']
  have hratio_nn : 0 ≤ (∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2 :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (sq_nonneg _)
  have hratio_le1 : (∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hd_pos)]
    have hle : ∑ i : Fin N, (W.x i) ^ 4 ≤ (∑ i : Fin N, (W.x i) ^ 2) ^ 2 := by
      have hsq_exp : (∑ i : Fin N, (W.x i) ^ 2) ^ 2 =
          ∑ i : Fin N, ((W.x i) ^ 4 + (W.x i) ^ 2 * ∑ j ∈ (Finset.univ.erase i), (W.x j) ^ 2) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.add_sum_erase Finset.univ (fun j => (W.x j) ^ 2) (Finset.mem_univ i)]
        ring
      rw [hsq_exp]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have : 0 ≤ (W.x i) ^ 2 * ∑ j ∈ Finset.univ.erase i, (W.x j) ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith
    exact hle
  have hK_ub : K ≤ max (3 * θ) (1 - 3 * θ) := by
    rw [hK_eq]
    by_cases h6 : 0 ≤ 1 - 6 * θ
    · have : 3 * θ + (1 - 6 * θ) * ((∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2) ≤ 3 * θ + (1 - 6 * θ) * 1 := by
        nlinarith only [h6, hratio_le1]
      exact (this.trans_eq (by ring)).trans (le_max_right _ _)
    · push Not at h6
      have : 3 * θ + (1 - 6 * θ) * ((∑ i : Fin N, (W.x i) ^ 4) / W.d ^ 2) ≤ 3 * θ := by
        nlinarith only [h6, hratio_nn]
      exact this.trans (le_max_left _ _)
  have h4_lb : ∀ (g : Finset (Fin N) → ℝ) (α : ℝ),
      (∀ S ∈ kSets N k, 0 ≤ g S) → 0 ≤ α →
      avgK N k g = lam N k → avgK N k (fun S => (g S) ^ 2) = lam N k * α →
      lam N k * α ^ 3 ≤ avgK N k (fun S => (g S) ^ 4) := by
    intro g α hg_nn hα_nn hg1 hg2
    have hpt : ∀ S ∈ kSets N k, 3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S ≤ (g S) ^ 4 := by
      intro S hS
      have h1 : (g S) ^ 4 - (3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S) =
          g S * (g S - α) ^ 2 * (g S + 2 * α) := by ring
      have hnn : 0 ≤ g S * (g S - α) ^ 2 * (g S + 2 * α) := by
        have := hg_nn S hS; positivity
      linarith only [h1, hnn]
    have havg : avgK N k (fun S => 3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S) ≤
        avgK N k (fun S => (g S) ^ 4) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
    have hlhs : avgK N k (fun S => 3 * α ^ 2 * (g S) ^ 2 - 2 * α ^ 3 * g S) = lam N k * α ^ 3 := by
      unfold avgK at hg1 hg2 ⊢
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_div, mul_div_assoc,
        mul_div_assoc, hg2, hg1]; ring
    linarith only [havg, hlhs]
  have hFp4 : lam N k * W.dp ^ 3 ≤ avgK N k (fun S => (max (ssum W.x S) 0) ^ 4) :=
    h4_lb (fun S => max (ssum W.x S) 0) W.dp (fun _ _ => le_max_right _ _) W.dp_nonneg W.hnorm
      (by unfold NormWeights.dp; field_simp [hlam_pos.ne'])
  have hYm4 : lam N k * W.dm ^ 3 ≤ avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) :=
    h4_lb (fun S => max (-ssum W.x S) 0) W.dm (fun _ _ => le_max_right _ _) W.dm_nonneg W.avgK_neg_eq
      (by unfold NormWeights.dm; field_simp [hlam_pos.ne'])
  have hsplit4 : avgK N k (fun S => (ssum W.x S) ^ 4) =
      avgK N k (fun S => (max (ssum W.x S) 0) ^ 4) +
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) := by
    unfold avgK; rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun S _ => ?_)
    rcases le_or_gt 0 (ssum W.x S) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  have hF4_eq : avgK N k (fun S => (ssum W.x S) ^ 4) = lam N k * K * W.d ^ 2 := by
    dsimp only [K]; field_simp [hlam_pos.ne', hd_pos.ne']
  have hY4_ub : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k ≤ K * W.d ^ 2 - W.dp ^ 3 := by
    rw [div_le_iff₀ hlam_pos]; linarith only [hsplit4, hF4_eq, hFp4]
  have hsum_cubes : W.dp ^ 3 + W.dm ^ 3 ≤ K * W.d ^ 2 := by
    have : lam N k * (W.dp ^ 3 + W.dm ^ 3) ≤ lam N k * (K * W.d ^ 2) := by
      linarith only [hsplit4, hF4_eq, hFp4, hYm4]
    exact le_of_mul_le_mul_left this hlam_pos
  have hd_le_4K : W.d ≤ 4 * K := by
    have hcube : W.d ^ 3 ≤ 4 * (W.dp ^ 3 + W.dm ^ 3) := by
      have hid : 4 * (W.dp ^ 3 + W.dm ^ 3) - (W.dp + W.dm) ^ 3 = 3 * (W.dp + W.dm) * (W.dp - W.dm) ^ 2 := by ring
      rw [W.dp_add_dm] at hid
      nlinarith only [hid, hd_pos, sq_nonneg (W.dp - W.dm)]
    have h3 : W.d ^ 3 ≤ 4 * K * W.d ^ 2 := by linarith only [hcube, hsum_cubes]
    have hd2 : 0 < W.d ^ 2 := sq_pos_of_pos hd_pos
    nlinarith only [h3, hd2]
  exact ⟨hK_ub, hY4_ub, hsum_cubes, hd_le_4K⟩

/-- Linearized polynomial Hölder inequality `(A.1)` (ZERO `Real.rpow`, ZERO `Real.sqrt`!):
for all `h ≥ 0` and any upper bound `K` on `E[F^4] / (lam * d^2)`,
`(1 - 1/k) * (d_+^3 + 3 h^2 d_- - K d^2) ≤ 3 h^2 x_0 + 2 h^3 (1 - x_0 bhat)`. -/
lemma holder_linear {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN4 : 4 ≤ N)
    (K h : ℝ) (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ K) (hh : 0 ≤ h) :
    (1 - 1 / (k : ℝ)) * (W.dp ^ 3 + 3 * h ^ 2 * W.dm - K * W.d ^ 2) ≤
      3 * h ^ 2 * W.x0 + 2 * h ^ 3 * (1 - W.x0 * W.bhat) := by
  have hk := W.hk; have hkN := W.hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1mv_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
  have hlam_pos : 0 < lam N k := lam_pos hk hkN
  let s : ℝ := W.x0 / (1 - 1 / (k : ℝ))
  have hs_nn : 0 ≤ s := div_nonneg (le_of_lt W.x0_pos) (le_of_lt h1mv_pos)
  have hpt : ∀ S ∈ kSets N k,
      let u := max (-ssum W.x S) 0
      let v := max (u - s) 0
      3 * h ^ 2 * (u ^ 2 - s * u) ≤ u ^ 4 + 2 * h ^ 3 * v := by
    intro S _ u v
    have hu_nn : 0 ≤ u := le_max_right _ _
    have hv_nn : 0 ≤ v := le_max_right _ _
    have hv_le_u : v ≤ u := max_le (by linarith only [hs_nn]) hu_nn
    have huv_ge : u ^ 2 - s * u ≤ u * v := by
      dsimp only [v]
      rcases le_or_gt 0 (u - s) with hge | hlt
      · rw [max_eq_left hge]; ring_nf; exact le_rfl
      · rw [max_eq_right (le_of_lt hlt)]; nlinarith only [hu_nn, hlt]
    have hpoly : 3 * h ^ 2 * (u * v) ≤ u ^ 4 + 2 * h ^ 3 * v := by
      have hid : u ^ 4 + 2 * h ^ 3 * v - 3 * h ^ 2 * (u * v) =
          (u - v) * u ^ 3 + v * (u - h) ^ 2 * (u + 2 * h) := by ring
      have hnn : 0 ≤ (u - v) * u ^ 3 + v * (u - h) ^ 2 * (u + 2 * h) := by
        have h1 : 0 ≤ u - v := by linarith only [hv_le_u]
        positivity
      linarith only [hid, hnn]
    nlinarith only [huv_ge, hpoly, sq_nonneg h]
  have havg : avgK N k (fun S => 3 * h ^ 2 * ((max (-ssum W.x S) 0) ^ 2 - s * max (-ssum W.x S) 0)) ≤
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4 + 2 * h ^ 3 * max (max (-ssum W.x S) 0 - s) 0) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
  have hL : avgK N k (fun S => 3 * h ^ 2 * ((max (-ssum W.x S) 0) ^ 2 - s * max (-ssum W.x S) 0)) / lam N k =
      3 * h ^ 2 * (W.dm - s) := by
    unfold avgK
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
    have hdm : (∑ S ∈ kSets N k, (max (-ssum W.x S) 0) ^ 2) / (N.choose k : ℝ) = lam N k * W.dm := by
      unfold NormWeights.dm avgK; field_simp [hlam_pos.ne']
    have hy1 : (∑ S ∈ kSets N k, max (-ssum W.x S) 0) / (N.choose k : ℝ) = lam N k := W.avgK_neg_eq
    rw [hdm, hy1]; field_simp [hlam_pos.ne']
  have hR_eq : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4 + 2 * h ^ 3 * max (max (-ssum W.x S) 0 - s) 0) / lam N k =
      avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k +
      2 * h ^ 3 * (avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) / lam N k) := by
    unfold avgK
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, add_div, mul_div_assoc, mul_div_assoc]
  have hdiv := div_le_div_of_nonneg_right havg (le_of_lt hlam_pos)
  rw [hL, hR_eq] at hdiv
  have hY4 := (lemma_3_4 W hN4).2.1
  have hY4_K : avgK N k (fun S => (max (-ssum W.x S) 0) ^ 4) / lam N k ≤ K * W.d ^ 2 - W.dp ^ 3 := by
    have : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) * W.d ^ 2 ≤ K * W.d ^ 2 :=
      mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    linarith only [hY4, this]
  have hs_eq : s = (k : ℝ) * W.x0 / ((k : ℝ) - 1) := by
    dsimp only [s]
    have hkm1 : (k : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      linarith
    field_simp [hk_pos.ne', hkm1, h1mv_pos.ne']
  have htail := (lemma_3_1 W).2 hk2
  have htail_div : avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) / lam N k ≤
      (1 - W.x0 * W.bhat) / (1 - 1 / (k : ℝ)) := by
    have h1 : (1 - 1 / (k : ℝ)) * (avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) / lam N k) ≤
        1 - W.x0 * W.bhat := by
      have : (1 - 1 / (k : ℝ)) * avgK N k (fun S => max (max (-ssum W.x S) 0 - s) 0) ≤
          lam N k * (1 - W.x0 * W.bhat) := by
        simpa only [hs_eq] using htail
      rw [mul_div_assoc', div_le_iff₀ hlam_pos]; linarith only [this]
    rwa [le_div_iff₀' h1mv_pos]
  have hcomb : 3 * h ^ 2 * (W.dm - s) ≤
      (K * W.d ^ 2 - W.dp ^ 3) + 2 * h ^ 3 * ((1 - W.x0 * W.bhat) / (1 - 1 / (k : ℝ))) := by
    have h2h3 : 0 ≤ 2 * h ^ 3 := by positivity
    nlinarith only [hdiv, hY4_K, htail_div, h2h3]
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1mv_pos)
  have hks : (1 - 1 / (k : ℝ)) * s = W.x0 := by
    dsimp only [s]; exact mul_div_cancel₀ W.x0 h1mv_pos.ne'
  have h2 : (1 - 1 / (k : ℝ)) * (2 * h ^ 3 * ((1 - W.x0 * W.bhat) / (1 - 1 / (k : ℝ)))) =
      2 * h ^ 3 * (1 - W.x0 * W.bhat) := by
    rw [← mul_assoc, mul_comm (1 - 1 / (k : ℝ)) (2 * h ^ 3), mul_assoc, mul_div_cancel₀ _ h1mv_pos.ne']
  have h3 : (1 - 1 / (k : ℝ)) * (3 * h ^ 2 * (W.dm - s)) =
      (1 - 1 / (k : ℝ)) * (3 * h ^ 2 * W.dm) - 3 * h ^ 2 * W.x0 := by
    linear_combination -(3 * h ^ 2) * hks
  linarith only [hmul, h2, h3]

/-- Cubed polynomial Hölder inequality `(3.15)` (ZERO `Real.rpow`!):
whenever `K ≤ 9 / 16` (e.g. `k ≥ 7`, `4k ≤ N ≤ 5k`),
`((1 - 1/k) * d_- - x_0)^3 ≤ (9/16) * (1 - 1/k) * d^2 * (1 - x_0 * bhat)^2`. -/
lemma holder_cubic {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN4 : 4 ≤ N)
    (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ 9 / 16) :
    ((1 - 1 / (k : ℝ)) * W.dm - W.x0) ^ 3 ≤
      (9 / 16) * (1 - 1 / (k : ℝ)) * W.d ^ 2 * (1 - W.x0 * W.bhat) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1mv_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
  let A : ℝ := (1 - 1 / (k : ℝ)) * W.dm - W.x0
  let B : ℝ := 1 - W.x0 * W.bhat
  let C : ℝ := (9 / 16) * (1 - 1 / (k : ℝ)) * W.d ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; linarith only [(lemma_3_1 W).1]
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hlin : ∀ h : ℝ, 0 ≤ h → 3 * h ^ 2 * A - 2 * h ^ 3 * B ≤ C := by
    intro h hh
    have h1 := holder_linear W hk2 hN4 (9 / 16) h hK hh
    have hdp3 : 0 ≤ (1 - 1 / (k : ℝ)) * W.dp ^ 3 := mul_nonneg (le_of_lt h1mv_pos) (pow_nonneg W.dp_nonneg 3)
    dsimp only [A, B, C]
    linarith only [h1, hdp3]
  change A ^ 3 ≤ C * B ^ 2
  rcases le_or_gt A 0 with hA_le | hA_pos
  · have h1 : A ^ 3 ≤ 0 := by nlinarith only [hA_le, sq_nonneg A]
    have h2 : 0 ≤ C * B ^ 2 := mul_nonneg hC_nn (sq_nonneg B)
    linarith only [h1, h2]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · exfalso
      let h : ℝ := 1 + C / (3 * A)
      have hh_ge1 : 1 ≤ h := by dsimp only [h]; have : 0 ≤ C / (3 * A) := div_nonneg hC_nn (by linarith); linarith
      have h1 := hlin h (by linarith only [hh_ge1])
      rw [← hB0, mul_zero, sub_zero] at h1
      have hsq : h ≤ h ^ 2 := by nlinarith only [hh_ge1]
      have h3hA : 3 * h * A = 3 * A + C := by dsimp only [h]; field_simp [hA_pos.ne']
      nlinarith only [h1, hsq, h3hA, hA_pos]
    · have h1 := hlin (A / B) (div_nonneg (le_of_lt hA_pos) (le_of_lt hB_pos))
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg B)
      have hL : (3 * (A / B) ^ 2 * A - 2 * (A / B) ^ 3 * B) * B ^ 2 = A ^ 3 := by
        field_simp [hB_pos.ne']; ring
      rw [hL] at hmul
      exact hmul

/-
  ========================================================================
  SECTION 5: EXACT BERNSTEIN ENGINE, LEMMA A.1, PROP 2.3, LEMMA 2.4, PROP 3.5
  ========================================================================
-/

/-- Degree-2 Bernstein positivity on `[0, 1]`. -/
lemma pos_of_deg2_bernstein (c0 c1 c2 s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 < c0) (h1 : 0 ≤ 2 * c0 + c1) (h2 : 0 < c0 + c1 + c2) :
    0 < c0 + c1 * s + c2 * s ^ 2 := by
  have hid : c0 + c1 * s + c2 * s ^ 2 =
      c0 * (1 - s) ^ 2 + (2 * c0 + c1) * s * (1 - s) + (c0 + c1 + c2) * s ^ 2 := by ring
  rw [hid]
  have h1ms : 0 ≤ 1 - s := by linarith only [hs1]
  have hmid : 0 ≤ (2 * c0 + c1) * s * (1 - s) := by positivity
  rcases le_or_gt (1 / 2 : ℝ) s with hs | hs
  · have : 0 < (c0 + c1 + c2) * s ^ 2 := by positivity
    have : 0 ≤ c0 * (1 - s) ^ 2 := by positivity
    linarith
  · have h1ms_pos : 0 < 1 - s := by linarith only [hs]
    have : 0 < c0 * (1 - s) ^ 2 := by positivity
    have : 0 ≤ (c0 + c1 + c2) * s ^ 2 := by positivity
    linarith

/-- Degree-4 Bernstein positivity on `[0, 1]`. -/
lemma pos_of_deg4_bernstein (c0 c1 c2 c3 c4 s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 < c0) (h1 : 0 ≤ 4 * c0 + c1) (h2 : 0 ≤ 6 * c0 + 3 * c1 + c2)
    (h3 : 0 ≤ 4 * c0 + 3 * c1 + 2 * c2 + c3) (h4 : 0 < c0 + c1 + c2 + c3 + c4) :
    0 < c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 := by
  have hid : c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 =
      c0 * (1 - s) ^ 4 + (4 * c0 + c1) * s * (1 - s) ^ 3 +
      (6 * c0 + 3 * c1 + c2) * s ^ 2 * (1 - s) ^ 2 +
      (4 * c0 + 3 * c1 + 2 * c2 + c3) * s ^ 3 * (1 - s) +
      (c0 + c1 + c2 + c3 + c4) * s ^ 4 := by ring
  rw [hid]
  have h1ms : 0 ≤ 1 - s := by linarith only [hs1]
  have hm1 : 0 ≤ (4 * c0 + c1) * s * (1 - s) ^ 3 := by positivity
  have hm2 : 0 ≤ (6 * c0 + 3 * c1 + c2) * s ^ 2 * (1 - s) ^ 2 := by positivity
  have hm3 : 0 ≤ (4 * c0 + 3 * c1 + 2 * c2 + c3) * s ^ 3 * (1 - s) := by positivity
  rcases le_or_gt (1 / 2 : ℝ) s with hs | hs
  · have : 0 < (c0 + c1 + c2 + c3 + c4) * s ^ 4 := by positivity
    have : 0 ≤ c0 * (1 - s) ^ 4 := by positivity
    linarith
  · have h1ms_pos : 0 < 1 - s := by linarith only [hs]
    have : 0 < c0 * (1 - s) ^ 4 := by positivity
    have : 0 ≤ (c0 + c1 + c2 + c3 + c4) * s ^ 4 := by positivity
    linarith

/-- Pure-real algebraic identity for `x0 * G(dhi)` in `concave_A1_contradiction`. -/
lemma concave_A1_hi_poly (v dp0 K_ub dhi h Q Ap Bp bhat0 a0 δ s x0 : ℝ)
    (hx0_pos : 0 < x0) (hx0_eq : x0 = a0 + δ * s) :
    x0 * ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - (Ap + Bp / x0)) * dhi - Q * x0) - K_ub * dhi ^ 2) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
    ((1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * a0 + 3 * h ^ 2 * ((1 - Ap) * dhi * a0 - Bp * dhi - Q * a0 ^ 2)) -
      (3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)) * a0) +
    ((1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * δ + 3 * h ^ 2 * ((1 - Ap) * dhi * δ - 2 * Q * a0 * δ)) -
      (6 * h ^ 2 * a0 + 2 * h ^ 3 - 4 * h ^ 3 * bhat0 * a0) * δ) * s +
    (((1 - v) * (-3 * h ^ 2 * Q) - (3 * h ^ 2 - 2 * h ^ 3 * bhat0)) * δ ^ 2) * s ^ 2 := by
  have h1 : x0 * ((1 - (Ap + Bp / x0)) * dhi - Q * x0) =
      (1 - Ap) * dhi * x0 - Bp * dhi - Q * x0 ^ 2 := by
    field_simp [hx0_pos.ne']; ring
  have h2 : x0 * ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - (Ap + Bp / x0)) * dhi - Q * x0) - K_ub * dhi ^ 2) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
      (1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * x0 + 3 * h ^ 2 * ((1 - Ap) * dhi * x0 - Bp * dhi - Q * x0 ^ 2)) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0)) * x0 := by
    linear_combination (1 - v) * (3 * h ^ 2) * h1
  rw [h2, hx0_eq]; ring

/-- Pure-real algebraic identity for `(Ap * x0 + Bp)^2 * G(d0_val)` in `concave_A1_contradiction`. -/
lemma concave_A1_lo_poly (v dp0 K_ub h Q Ap Bp bhat0 a0 δ s x0 : ℝ)
    (hx0_pos : 0 < x0) (_hP_pos : 0 < Ap + Bp / x0) (hPnum_pos : 0 < Ap * x0 + Bp)
    (hx0_eq : x0 = a0 + δ * s) :
    let d0_val : ℝ := (dp0 - Q * x0) / (Ap + Bp / x0)
    let p0 : ℝ := Ap * a0 + Bp
    let p1 : ℝ := Ap * δ
    let d0 : ℝ := a0 * (dp0 - Q * a0)
    let d1 : ℝ := δ * (dp0 - 2 * Q * a0)
    let d2 : ℝ := -Q * δ ^ 2
    let r0 : ℝ := 3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)
    let r1 : ℝ := (3 * h ^ 2 - 2 * h ^ 3 * bhat0) * δ
    let α : ℝ := (1 - v) * (dp0 ^ 3 - 3 * h ^ 2 * dp0)
    let β : ℝ := (1 - v) * (3 * h ^ 2)
    let γ : ℝ := -(1 - v) * K_ub
    (Ap * x0 + Bp) ^ 2 *
      ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - (Ap + Bp / x0)) * d0_val - Q * x0) - K_ub * d0_val ^ 2) -
        (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
    ((α - r0) * p0 ^ 2 + β * d0 * p0 + γ * d0 ^ 2) +
    ((α - r0) * (2 * p0 * p1) - r1 * p0 ^ 2 + β * (d0 * p1 + d1 * p0) + γ * (2 * d0 * d1)) * s +
    ((α - r0) * p1 ^ 2 - r1 * (2 * p0 * p1) + β * (d1 * p1 + d2 * p0) + γ * (d1 ^ 2 + 2 * d0 * d2)) * s ^ 2 +
    (-r1 * p1 ^ 2 + β * (d2 * p1) + γ * (2 * d1 * d2)) * s ^ 3 +
    (γ * d2 ^ 2) * s ^ 4 := by
  intro d0_val p0 p1 d0 d1 d2 r0 r1 α β γ
  have hdm0 : (1 - (Ap + Bp / x0)) * d0_val - Q * x0 = d0_val - dp0 := by
    dsimp only [d0_val]; field_simp [_hP_pos.ne']; ring
  rw [hdm0]
  have hd0_eq : d0_val = x0 * (dp0 - Q * x0) / (Ap * x0 + Bp) := by
    dsimp only [d0_val]; field_simp [hx0_pos.ne', _hP_pos.ne', hPnum_pos.ne']
  rw [hd0_eq]
  have hclear : (Ap * x0 + Bp) ^ 2 *
      ((1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * (x0 * (dp0 - Q * x0) / (Ap * x0 + Bp) - dp0) -
        K_ub * (x0 * (dp0 - Q * x0) / (Ap * x0 + Bp)) ^ 2) -
      (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) =
      (α - (3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0))) * (Ap * x0 + Bp) ^ 2 +
      β * (x0 * (dp0 - Q * x0)) * (Ap * x0 + Bp) +
      γ * (x0 * (dp0 - Q * x0)) ^ 2 := by
    dsimp only [α, β, γ]; field_simp [hPnum_pos.ne']; ring
  have hp_eq : Ap * x0 + Bp = p0 + p1 * s := by rw [hx0_eq]; dsimp only [p0, p1]; ring
  have hd_eq : x0 * (dp0 - Q * x0) = d0 + d1 * s + d2 * s ^ 2 := by rw [hx0_eq]; dsimp only [d0, d1, d2]; ring
  have hr_eq : 3 * h ^ 2 * x0 + 2 * h ^ 3 * (1 - bhat0 * x0) = r0 + r1 * s := by rw [hx0_eq]; dsimp only [r0, r1]; ring
  rw [hclear, hp_eq, hd_eq, hr_eq]
  ring

/-- Shared rigorous concave-quadratic `(A.1)` contradiction engine on `x0 ∈ [a0, a1]`.
Certifies `False` purely from 8 rational inequalities checked by `norm_num`! -/
lemma concave_A1_contradiction {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN4 : 4 ≤ N)
    (t_mu bhat0 K_ub h a0 a1 : ℝ)
    (ht_pos : 0 < t_mu) (hmu : W.mu ≤ t_mu * ((k : ℝ) / (N : ℝ)))
    (hbhat : bhat0 ≤ W.bhat)
    (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ K_ub)
    (hK_pos : 0 < K_ub) (hh_nn : 0 ≤ h)
    (hx0_lo : a0 ≤ W.x0) (hx0_hi : W.x0 ≤ a1)
    (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ a0)
    (ha0_pos : 0 < a0)
    (hg0 :
      let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
      let dp0 : ℝ := Q / t_mu
      let dhi : ℝ := 4 * K_ub
      let v : ℝ := 1 / (k : ℝ)
      let Ap : ℝ := t_mu * ((k : ℝ) / (N : ℝ))
      let Bp : ℝ := (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1))
      let δ : ℝ := a1 - a0
      let g0 : ℝ := (1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * a0 + 3 * h ^ 2 * ((1 - Ap) * dhi * a0 - Bp * dhi - Q * a0 ^ 2)) -
        (3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)) * a0
      let g1 : ℝ := (1 - v) * ((dp0 ^ 3 - K_ub * dhi ^ 2) * δ + 3 * h ^ 2 * ((1 - Ap) * dhi * δ - 2 * Q * a0 * δ)) -
        (6 * h ^ 2 * a0 + 2 * h ^ 3 - 4 * h ^ 3 * bhat0 * a0) * δ
      let g2 : ℝ := ((1 - v) * (-3 * h ^ 2 * Q) - (3 * h ^ 2 - 2 * h ^ 3 * bhat0)) * δ ^ 2
      0 < g0 ∧ 0 ≤ 2 * g0 + g1 ∧ 0 < g0 + g1 + g2)
    (hc0 :
      let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
      let dp0 : ℝ := Q / t_mu
      let v : ℝ := 1 / (k : ℝ)
      let Ap : ℝ := t_mu * ((k : ℝ) / (N : ℝ))
      let Bp : ℝ := (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1))
      let δ : ℝ := a1 - a0
      let p0 : ℝ := Ap * a0 + Bp
      let p1 : ℝ := Ap * δ
      let d0 : ℝ := a0 * (dp0 - Q * a0)
      let d1 : ℝ := δ * (dp0 - 2 * Q * a0)
      let d2 : ℝ := -Q * δ ^ 2
      let r0 : ℝ := 3 * h ^ 2 * a0 + 2 * h ^ 3 * (1 - bhat0 * a0)
      let r1 : ℝ := (3 * h ^ 2 - 2 * h ^ 3 * bhat0) * δ
      let α : ℝ := (1 - v) * (dp0 ^ 3 - 3 * h ^ 2 * dp0)
      let β : ℝ := (1 - v) * (3 * h ^ 2)
      let γ : ℝ := -(1 - v) * K_ub
      let c0 : ℝ := (α - r0) * p0 ^ 2 + β * d0 * p0 + γ * d0 ^ 2
      let c1 : ℝ := (α - r0) * (2 * p0 * p1) - r1 * p0 ^ 2 + β * (d0 * p1 + d1 * p0) + γ * (2 * d0 * d1)
      let c2 : ℝ := (α - r0) * p1 ^ 2 - r1 * (2 * p0 * p1) + β * (d1 * p1 + d2 * p0) + γ * (d1 ^ 2 + 2 * d0 * d2)
      let c3 : ℝ := -r1 * p1 ^ 2 + β * (d2 * p1) + γ * (2 * d1 * d2)
      let c4 : ℝ := γ * d2 ^ 2
      0 < c0 ∧ 0 ≤ 4 * c0 + c1 ∧ 0 ≤ 6 * c0 + 3 * c1 + c2 ∧
        0 ≤ 4 * c0 + 3 * c1 + 2 * c2 + c3 ∧ 0 < c0 + c1 + c2 + c3 + c4) :
    False := by
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have h1mv_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
  let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
  let dp0 : ℝ := Q / t_mu
  let dhi : ℝ := 4 * K_ub
  let v : ℝ := 1 / (k : ℝ)
  let Ap : ℝ := t_mu * ((k : ℝ) / (N : ℝ))
  let Bp : ℝ := (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1))
  let δ : ℝ := a1 - a0
  have hx0_pos : 0 < W.x0 := lt_of_lt_of_le ha0_pos hx0_lo
  have hP_pos : 0 < Ap + Bp / W.x0 := by
    have hAp : 0 < Ap := by dsimp only [Ap]; positivity
    have hBp : 0 < Bp := by dsimp only [Bp]; positivity
    positivity
  have hPnum_pos : 0 < Ap * W.x0 + Bp := by
    have hAp : 0 < Ap := by dsimp only [Ap]; positivity
    have hBp : 0 < Bp := by dsimp only [Bp]; positivity
    positivity
  have hs_ex : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ W.x0 = a0 + δ * s := by
    rcases eq_or_lt_of_le (hx0_lo.trans hx0_hi) with heq | hlt
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have : W.x0 = a0 := le_antisymm (heq ▸ hx0_hi) hx0_lo
      rw [this, mul_zero, add_zero]
    · have hδ_pos : 0 < δ := sub_pos.mpr hlt
      refine ⟨(W.x0 - a0) / δ, div_nonneg (sub_nonneg.mpr hx0_lo) (le_of_lt hδ_pos), ?_, ?_⟩
      · rw [div_le_one hδ_pos]; dsimp only [δ]; linarith only [hx0_hi]
      · dsimp only [δ]; field_simp [hδ_pos.ne']; ring
  obtain ⟨s, hs0, hs1, hx0_eq⟩ := hs_ex
  have hdp_ge : dp0 ≤ W.dp := by
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp := W.mu_pos_and_dp_ge.2
    have hlam_eq : lam N k / (t_mu * ((k : ℝ) / (N : ℝ))) = dp0 := by
      dsimp only [dp0, Q]; unfold lam
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', ht_pos.ne']
    rw [← hlam_eq]
    exact (div_le_div_of_nonneg_left (le_of_lt (lam_pos hk hkN)) hmu_pos hmu).trans hdp
  have hdp_le : W.dp ≤ Q * W.x0 + (Ap + Bp / W.x0) * W.d := by
    have hub := lemma_3_2_ub W W.x0 le_rfl (hH_fl.trans hx0_lo)
    have hcoeff : W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * W.x0) ≤ Ap + Bp / W.x0 := by
      have hBp_eq : (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * W.x0) = Bp / W.x0 := by
        dsimp only [Bp]; field_simp [hNk_pos.ne', hNm1_pos.ne', hx0_pos.ne']
      rw [hBp_eq]; linarith only [hmu]
    have hd_nn : 0 ≤ W.d := le_of_lt W.d_pos
    have hmul := mul_le_mul_of_nonneg_right hcoeff hd_nn
    linarith only [hub, hmul]
  let P : ℝ := Ap + Bp / W.x0
  let d0_val : ℝ := (dp0 - Q * W.x0) / P
  have hd_lo : d0_val ≤ W.d := by
    dsimp only [d0_val, P]; rw [div_le_iff₀ hP_pos]; linarith only [hdp_ge, hdp_le]
  have hd_hi : W.d ≤ dhi := by
    have h4 := (lemma_3_4 W hN4).2.2.2
    dsimp only [dhi]; linarith only [h4, hK]
  have hdm_ge : (1 - P) * W.d - Q * W.x0 ≤ W.dm := by
    linarith only [W.dp_add_dm, hdp_le]
  let G : ℝ → ℝ := fun d =>
    (1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - P) * d - Q * W.x0) - K_ub * d ^ 2) -
    (3 * h ^ 2 * W.x0 + 2 * h ^ 3 * (1 - bhat0 * W.x0))
  have hGW_le : G W.d ≤ 0 := by
    have hlin := holder_linear W hk2 hN4 K_ub h hK hh_nn
    have hdp0_nn : 0 ≤ dp0 := by dsimp only [dp0, Q]; positivity
    have hdp3 : dp0 ^ 3 ≤ W.dp ^ 3 := pow_le_pow_left₀ hdp0_nn hdp_ge 3
    have hdm_mul : 3 * h ^ 2 * ((1 - P) * W.d - Q * W.x0) ≤ 3 * h ^ 2 * W.dm :=
      mul_le_mul_of_nonneg_left hdm_ge (by positivity)
    have hb_mul : 2 * h ^ 3 * (1 - W.x0 * W.bhat) ≤ 2 * h ^ 3 * (1 - bhat0 * W.x0) := by
      have h1 : bhat0 * W.x0 ≤ W.x0 * W.bhat := by
        rw [mul_comm bhat0 W.x0]; exact mul_le_mul_of_nonneg_left hbhat (le_of_lt hx0_pos)
      exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
    have h1mv_mul : (1 - v) * (dp0 ^ 3 + 3 * h ^ 2 * ((1 - P) * W.d - Q * W.x0) - K_ub * W.d ^ 2) ≤
        (1 - v) * (W.dp ^ 3 + 3 * h ^ 2 * W.dm - K_ub * W.d ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hdp3, hdm_mul]) (le_of_lt h1mv_pos)
    dsimp only [G, v] at h1mv_mul ⊢
    linarith only [hlin, h1mv_mul, hb_mul]
  have hGhi_pos : 0 < G dhi := by
    have hdeg2 := pos_of_deg2_bernstein _ _ _ s hs0 hs1 hg0.1 hg0.2.1 hg0.2.2
    have hrew := concave_A1_hi_poly v dp0 K_ub dhi h Q Ap Bp bhat0 a0 δ s W.x0 hx0_pos hx0_eq
    have hmul_pos : 0 < W.x0 * G dhi := by dsimp only [G, P]; linarith only [hdeg2, hrew]
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hx0_pos)
  have hGlo_pos : 0 < G d0_val := by
    have hdeg4 := pos_of_deg4_bernstein _ _ _ _ _ s hs0 hs1 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2.1 hc0.2.2.2.2
    have hrew := concave_A1_lo_poly v dp0 K_ub h Q Ap Bp bhat0 a0 δ s W.x0 hx0_pos hP_pos hPnum_pos hx0_eq
    have hmul_pos : 0 < (Ap * W.x0 + Bp) ^ 2 * G d0_val := by
      dsimp only [G, d0_val, P]; exact lt_of_lt_of_eq hdeg4 hrew.symm
    exact pos_of_mul_pos_right hmul_pos (sq_nonneg _)
  rcases eq_or_lt_of_le (hd_lo.trans hd_hi) with heq | hlt
  · have : W.d = d0_val := le_antisymm (heq ▸ hd_hi) hd_lo
    rw [this] at hGW_le; linarith only [hGW_le, hGlo_pos]
  · have hconc : (dhi - d0_val) * G W.d =
        (dhi - W.d) * G d0_val + (W.d - d0_val) * G dhi +
        (1 - v) * K_ub * (dhi - d0_val) * (W.d - d0_val) * (dhi - W.d) := by
      dsimp only [G]; ring
    have hquad_nn : 0 ≤ (1 - v) * K_ub * (dhi - d0_val) * (W.d - d0_val) * (dhi - W.d) := by
      have h1 : 0 ≤ dhi - d0_val := by linarith only [hlt]
      have h2 : 0 ≤ W.d - d0_val := by linarith only [hd_lo]
      have h3 : 0 ≤ dhi - W.d := by linarith only [hd_hi]
      dsimp only [v]; positivity
    have hlin_pos : 0 < (dhi - W.d) * G d0_val + (W.d - d0_val) * G dhi := by
      rcases eq_or_lt_of_le hd_lo with hlo_eq | hlo_lt
      · rw [← hlo_eq, sub_self, zero_mul, add_zero]
        exact mul_pos (by linarith only [hlt]) hGlo_pos
      · have h1 : 0 ≤ (dhi - W.d) * G d0_val := mul_nonneg (by linarith only [hd_hi]) (le_of_lt hGlo_pos)
        have h2 : 0 < (W.d - d0_val) * G dhi := mul_pos (by linarith only [hlo_lt]) hGhi_pos
        linarith only [h1, h2]
    have hprod_pos : 0 < (dhi - d0_val) * G W.d := by linarith only [hconc, hquad_nn, hlin_pos]
    have hdiff_pos : 0 < dhi - d0_val := by linarith only [hlt]
    nlinarith only [hprod_pos, hdiff_pos, hGW_le]

end MMSProof

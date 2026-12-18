import Conjectures.PaperProblems.NonnegativeSubsetSums.Bernstein

namespace MMSProof

open Finset BigOperators

/-- Double-counting lower bound `(2.1)` combined with `prop_3_3_count`:
if `W : NormWeights N k` has `2 ≤ k`, `3 * k + 2 ≤ N`, and `μ ≤ t * (k / N)` with `t < 1`, then
`W.bhat ≥ 2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v))` (and `≥ (1 - t) * (3 + v) * (2 + v)`). -/
lemma bhat_lb_of_prop_3_3 {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (hN : 3 * k + 2 ≤ N)
    (t : ℝ) (hmu : W.mu ≤ t * ((k : ℝ) / (N : ℝ))) :
    let T : ℝ := (N : ℝ) / (k : ℝ)
    let v : ℝ := 1 / (k : ℝ)
    2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v)) ≤ W.bhat := by
  intro T v
  have hk : 1 ≤ k := by omega
  have hkN : k < N := by omega
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩
  let B1 := (kSets N k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets N k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  let P1 := (kSets N k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  let P := (kSets N k).filter (fun S => 0 < ssum W.x S)
  have hC1_pos : (0 : ℝ) < ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - 1)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdeg_B1 : ∀ S ∈ B1,
      ((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * ((N - k - 1).choose (k - 1) : ℝ) ≤
      ((P0.filter (fun T' => Disjoint S T')).card : ℝ) := by
    intro S hS
    have hS' := Finset.mem_filter.mp hS
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS'.1).2
    have hcompl_card : (Sᶜ : Finset (Fin N)).card = N - k := by
      rw [Finset.card_compl, Fintype.card_fin, hSc]
    let e : Fin (N - k) ≃ {i : Fin N // i ∈ (Sᶜ : Finset (Fin N))} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
    let y : Fin (N - k) → ℝ := fun j => W.x (e j).1
    have hy_sum : 0 ≤ ∑ j : Fin (N - k), y j := by
      have h1 : ∑ j : Fin (N - k), y j = ∑ i ∈ (Sᶜ : Finset (Fin N)), W.x i := by
        rw [← Finset.sum_coe_sort (Sᶜ : Finset (Fin N)) W.x]
        exact Equiv.sum_comp e (fun z : {i : Fin N // i ∈ (Sᶜ : Finset (Fin N))} => W.x z.1)
      have h2 := Finset.sum_add_sum_compl S W.x
      rw [W.hsum] at h2
      have hneg := hS'.2.2; unfold ssum at hneg
      linarith
    have hcnt := prop_3_3_count hk2 (by omega : 2 * k < N - k) y hy_sum
    have hinj : (nonnegSets y k).card ≤ (P0.filter (fun T' => Disjoint S T')).card := by
      refine Finset.card_le_card_of_injOn (fun R => R.image (fun j => (e j).1)) ?_ ?_
      · intro R hR
        rw [Finset.mem_coe, nonnegSets, Finset.mem_filter, kSets, Finset.mem_powersetCard] at hR
        rw [Finset.mem_coe, Finset.mem_filter]
        have he_inj : Function.Injective (fun j : Fin (N - k) => (e j).1) :=
          Subtype.val_injective.comp e.injective
        have hcard : (R.image (fun j => (e j).1)).card = k := by
          rw [Finset.card_image_of_injective R he_inj, hR.1.2]
        have hmem_k : R.image (fun j => (e j).1) ∈ kSets N k :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
        have hdisj : Disjoint S (R.image (fun j => (e j).1)) := by
          rw [Finset.disjoint_right]
          intro a ha; rw [Finset.mem_image] at ha; obtain ⟨j, _, rfl⟩ := ha
          exact Finset.mem_compl.mp (e j).2
        have hi0_not : i0 ∉ R.image (fun j => (e j).1) :=
          Finset.disjoint_left.mp hdisj hS'.2.1
        have hss : ssum W.x (R.image (fun j => (e j).1)) = ssum y R := by
          unfold ssum; rw [Finset.sum_image (fun a _ b _ hab => he_inj hab)]
        have hpos : 0 < ssum W.x (R.image (fun j => (e j).1)) := by
          have hne := W.hnonzero _ hmem_k
          have hnn : 0 ≤ ssum W.x (R.image (fun j => (e j).1)) := hss ▸ hR.2
          exact lt_of_le_of_ne hnn hne.symm
        exact ⟨Finset.mem_filter.mpr ⟨hmem_k, hi0_not, hpos⟩, hdisj⟩
      · intro R₁ _ R₂ _ heq
        have he_inj : Function.Injective (fun j : Fin (N - k) => (e j).1) :=
          Subtype.val_injective.comp e.injective
        exact Finset.image_injective he_inj heq
    have hid_c : ((k : ℝ) / (2 * (((N - k : ℕ) : ℝ) - 1))) * ((N - k).choose k : ℝ) =
        ((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * ((N - k - 1).choose (k - 1) : ℝ) := by
      have hnat : (N - k) * (N - k - 1).choose (k - 1) = k * (N - k).choose k := by
        have := Nat.add_one_mul_choose_eq (N - k - 1) (k - 1)
        have h1 : N - k - 1 + 1 = N - k := by omega
        have h2 : k - 1 + 1 = k := by omega
        rw [h1, h2] at this; linarith
      have hr : ((N : ℝ) - (k : ℝ)) * ((N - k - 1).choose (k - 1) : ℝ) = (k : ℝ) * ((N - k).choose k : ℝ) := by
        have hc : ((N - k : ℕ) : ℝ) * ((N - k - 1).choose (k - 1) : ℝ) = (k : ℝ) * ((N - k).choose k : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub (le_of_lt hkN)] at hc
      rw [Nat.cast_sub (le_of_lt hkN)]
      have hNk1_ne : (N : ℝ) - (k : ℝ) - 1 ≠ 0 := by
        have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
        linarith
      field_simp [hNk1_ne]; linear_combination -hr
    rw [← hid_c]
    exact hcnt.trans (by exact_mod_cast hinj)
  have hdeg_P0 : ∀ T' ∈ P0, (B1.filter (fun S => Disjoint S T')).card ≤ (N - k - 1).choose (k - 1) := by
    intro T' hT'
    have hT'' := Finset.mem_filter.mp hT'
    have hTc : T'.card = k := (Finset.mem_powersetCard.mp hT''.1).2
    have hcard_c : (((insert i0 T')ᶜ : Finset (Fin N)).powersetCard (k - 1)).card = (N - k - 1).choose (k - 1) := by
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
        Finset.card_insert_of_notMem hT''.2.1, hTc]; rfl
    rw [← hcard_c]
    refine Finset.card_le_card_of_injOn (fun S => S.erase i0) ?_ ?_
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      have hS' := Finset.mem_filter.mp hS.1
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun a ha => ?_, by rw [Finset.card_erase_of_mem hS'.2.1, (Finset.mem_powersetCard.mp hS'.1).2]⟩
      rw [Finset.mem_compl, Finset.mem_insert]; push Not
      exact ⟨(Finset.mem_erase.mp ha).1, Finset.disjoint_left.mp hS.2 (Finset.mem_of_mem_erase ha)⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1).2.1
      dsimp only at heq
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  have hdc : ∑ S ∈ B1, ((P0.filter (fun T' => Disjoint S T')).card : ℝ) =
      ∑ T' ∈ P0, ((B1.filter (fun S => Disjoint S T')).card : ℝ) := by
    have h1 : ∀ S ∈ B1, ((P0.filter (fun T' => Disjoint S T')).card : ℝ) =
        ∑ T' ∈ P0, if Disjoint S T' then (1 : ℝ) else 0 := by
      intro S _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∀ T' ∈ P0, ((B1.filter (fun S => Disjoint S T')).card : ℝ) =
        ∑ S ∈ B1, if Disjoint S T' then (1 : ℝ) else 0 := by
      intro T' _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hB1_P0 : ((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * (B1.card : ℝ) ≤ (P0.card : ℝ) := by
    have hlb : (B1.card : ℝ) * (((N - k : ℝ) / (2 * ((N - k : ℝ) - 1))) * ((N - k - 1).choose (k - 1) : ℝ)) ≤
        ∑ S ∈ B1, ((P0.filter (fun T' => Disjoint S T')).card : ℝ) := by
      have := Finset.sum_le_sum hdeg_B1
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hub : ∑ T' ∈ P0, ((B1.filter (fun S => Disjoint S T')).card : ℝ) ≤
        (P0.card : ℝ) * ((N - k - 1).choose (k - 1) : ℝ) := by
      have := Finset.sum_le_sum (fun T' hT' => (by exact_mod_cast hdeg_P0 T' hT' :
        ((B1.filter (fun S => Disjoint S T')).card : ℝ) ≤ ((N - k - 1).choose (k - 1) : ℝ)))
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hCsub_pos : (0 : ℝ) < ((N - k - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N - k - 1)
    nlinarith only [hlb, hub, hdc, hCsub_pos]
  have hP_eq : (P.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) - (B1.card : ℝ) + (P0.card : ℝ) := by
    have h1 : P.card = P1.card + P0.card := by
      have hd : Disjoint P1 P0 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, P0, Finset.mem_filter] at a b; exact b.2.1 a.2.1
      have hu : P1 ∪ P0 = P := by ext S; simp only [P1, P0, P, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have h2 : P1.card + B1.card = (N - 1).choose (k - 1) := by
      have hd : Disjoint P1 B1 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, B1, Finset.mem_filter] at a b; linarith
      have hu : P1 ∪ B1 = (kSets N k).filter (fun S => i0 ∈ S) := by
        ext S; simp only [P1, B1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hS, hi, _⟩ | ⟨hS, hi, _⟩) <;> exact ⟨hS, hi⟩
        · rintro ⟨hS, hi⟩; rcases lt_or_gt_of_ne (W.hnonzero S hS) with h | h <;> [right; left] <;> exact ⟨hS, hi, h⟩
      rw [← Finset.card_union_of_disjoint hd, hu, card_kSets_mem hk (le_of_lt hkN) i0]
    have h1r : (P.card : ℝ) = (P1.card : ℝ) + (P0.card : ℝ) := by exact_mod_cast h1
    have h2r : (P1.card : ℝ) + (B1.card : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by exact_mod_cast h2
    linarith only [h1r, h2r]
  have hP_le : (P.card : ℝ) ≤ t * ((N - 1).choose (k - 1) : ℝ) := by
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    have h1 : (P.card : ℝ) / (N.choose k : ℝ) ≤ t * ((k : ℝ) / (N : ℝ)) := hmu
    have h2 : (P.card : ℝ) ≤ t * ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) := (div_le_iff₀ hC_pos).mp h1
    have h3 : ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
    rw [mul_assoc, h3] at h2
    exact h2
  have hNk1_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  have hNk2_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 2 := by
    have : (k : ℝ) + 2 < (N : ℝ) := by exact_mod_cast (by omega : k + 2 < N)
    linarith
  have hbeta_ge : (1 - t) * (2 * ((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ) - 2)) ≤ W.beta := by
    have h1 : (1 - t) * ((N - 1).choose (k - 1) : ℝ) ≤ (B1.card : ℝ) - (P0.card : ℝ) := by
      linarith only [hP_eq, hP_le]
    have h2 : (B1.card : ℝ) - (P0.card : ℝ) ≤
        (((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * (B1.card : ℝ) := by
      have hcoef : 1 - ((N : ℝ) - (k : ℝ)) / (2 * ((N : ℝ) - (k : ℝ) - 1)) =
          ((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1)) := by
        field_simp [hNk1_pos.ne']; ring
      have hsub : (B1.card : ℝ) - (P0.card : ℝ) ≤
          (1 - ((N : ℝ) - (k : ℝ)) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * (B1.card : ℝ) := by
        linarith only [hB1_P0]
      rwa [hcoef] at hsub
    have h3 : (1 - t) * ((N - 1).choose (k - 1) : ℝ) ≤
        (((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * (B1.card : ℝ) := h1.trans h2
    have h4 : (1 - t) ≤ (((N : ℝ) - (k : ℝ) - 2) / (2 * ((N : ℝ) - (k : ℝ) - 1))) * W.beta := by
      have hdiv := div_le_div_of_nonneg_right h3 (le_of_lt hC1_pos)
      rw [mul_div_cancel_right₀ _ hC1_pos.ne', mul_div_assoc] at hdiv
      exact hdiv
    have hpos_f : 0 < 2 * ((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ) - 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h4 (le_of_lt hpos_f)
    refine hmul.trans_eq ?_
    field_simp [hNk1_pos.ne', hNk2_pos.ne']
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hmul := mul_le_mul_of_nonneg_left hbeta_ge (le_of_lt (div_pos hNm1_pos hk_pos))
  unfold NormWeights.bhat
  simp only [div_mul_eq_mul_div] at hmul
  refine le_trans ?_ hmul
  have hid : ((N : ℝ) - 1) / (k : ℝ) * ((1 - t) * (2 * ((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ) - 2))) =
      2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v)) := by
    dsimp only [T, v]
    have hTden : (N : ℝ) / (k : ℝ) - 1 - 2 * (1 / (k : ℝ)) ≠ 0 := by
      have : (N : ℝ) / (k : ℝ) - 1 - 2 * (1 / (k : ℝ)) = ((N : ℝ) - (k : ℝ) - 2) / (k : ℝ) := by
        field_simp [hk_pos.ne']
      rw [this]; exact div_ne_zero hNk2_pos.ne' hk_pos.ne'
    field_simp [hk_pos.ne', hNk2_pos.ne', hTden]; ring
  rw [← div_mul_eq_mul_div ((N : ℝ) - 1), hid]

/-- Helper 1 for `prop_2_3_ge5`: fourth-moment constant bound `K ≤ 2/3` for `k ≥ 5`, `3k+2 ≤ N < 4k`. -/
lemma prop_2_3_ge5_K_le {N k : ℕ} (hk5 : 5 ≤ k) (hN_lo : 3 * k + 2 ≤ N) (hN_hi : N < 4 * k)
    (W : NormWeights N k) :
    avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ 2 / 3 := by
  have hN4 : 4 ≤ N := by omega
  have hK_ub := (lemma_3_4 W hN4).1
  let θ : ℝ := ((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1) / (((N : ℝ) - 2) * ((N : ℝ) - 3))
  have hNm2 : (0 : ℝ) < (N : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < N))
  have hNm3 : (0 : ℝ) < (N : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast (by omega : 3 < N))
  let xk : ℝ := (k : ℝ) - 5
  have hxk_nn : 0 ≤ xk := by
    dsimp only [xk]
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    linarith
  have hk_eq : (k : ℝ) = xk + 5 := by dsimp only [xk]; ring
  have hN1 : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hN2 : (N : ℝ) ≤ 4 * (k : ℝ) - 1 := by
    have : (N : ℝ) + 1 ≤ 4 * (k : ℝ) := by exact_mod_cast hN_hi
    linarith
  have hθ_lo : 1 / 9 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) (mul_pos hNm2 hNm3)]
    let fN (u : ℝ) := 9 * ((k : ℝ) - 1) * (u - (k : ℝ) - 1) - (u - 2) * (u - 3)
    have hf1 : 0 ≤ fN (3 * (k : ℝ) + 2) := by dsimp only [fN]; rw [hk_eq]; nlinarith only [hxk_nn]
    have hf2 : 0 ≤ fN (4 * (k : ℝ) - 1) := by dsimp only [fN]; rw [hk_eq]; nlinarith only [hxk_nn]
    have hlen : 0 < (4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2) := by rw [hk_eq]; linarith only [hxk_nn]
    have hid : ((4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2)) * fN (N : ℝ) =
        ((4 * (k : ℝ) - 1) - (N : ℝ)) * fN (3 * (k : ℝ) + 2) +
        ((N : ℝ) - (3 * (k : ℝ) + 2)) * fN (4 * (k : ℝ) - 1) +
        ((4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2)) * ((N : ℝ) - (3 * (k : ℝ) + 2)) * ((4 * (k : ℝ) - 1) - (N : ℝ)) := by
      dsimp only [fN]; ring
    have h1 : 0 ≤ ((4 * (k : ℝ) - 1) - (N : ℝ)) * fN (3 * (k : ℝ) + 2) := mul_nonneg (by linarith only [hN2]) hf1
    have h2 : 0 ≤ ((N : ℝ) - (3 * (k : ℝ) + 2)) * fN (4 * (k : ℝ) - 1) := mul_nonneg (by linarith only [hN1]) hf2
    have h3 : 0 ≤ ((4 * (k : ℝ) - 1) - (3 * (k : ℝ) + 2)) * ((N : ℝ) - (3 * (k : ℝ) + 2)) * ((4 * (k : ℝ) - 1) - (N : ℝ)) := by
      have ha : 0 ≤ (N : ℝ) - (3 * (k : ℝ) + 2) := by linarith only [hN1]
      have hb : 0 ≤ (4 * (k : ℝ) - 1) - (N : ℝ) := by linarith only [hN2]
      positivity
    have hfN_nn : 0 ≤ fN (N : ℝ) := by nlinarith only [hid, h1, h2, h3, hlen]
    dsimp only [fN] at hfN_nn; linarith only [hfN_nn]
  have hθ_hi : θ ≤ 2 / 9 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (mul_pos hNm2 hNm3) (by norm_num : (0 : ℝ) < 9)]
    let dN : ℝ := (N : ℝ) - (3 * (k : ℝ) + 2)
    have hdN_nn : 0 ≤ dN := by dsimp only [dN]; linarith only [hN1]
    have hN_eq : (N : ℝ) = 3 * (k : ℝ) + 2 + dN := by dsimp only [dN]; ring
    have hid : 2 * (((N : ℝ) - 2) * ((N : ℝ) - 3)) - 9 * (((k : ℝ) - 1) * ((N : ℝ) - (k : ℝ) - 1)) =
        (3 * xk + 24) + (3 * xk + 22) * dN + 2 * dN ^ 2 := by
      rw [hN_eq, hk_eq]; ring
    have hpos : 0 ≤ (3 * xk + 24) + (3 * xk + 22) * dN + 2 * dN ^ 2 := by positivity
    linarith only [hid, hpos]
  exact hK_ub.trans (max_le (by linarith only [hθ_hi]) (by linarith only [hθ_lo]))

/-- Helper 2 for `prop_2_3_ge5`: affine functional `J(a)` is strictly positive at `a = 1/2` and `a = 7/10`. -/
lemma prop_2_3_ge5_J_pos {k : ℕ} (hk5 : 5 ≤ k) :
    let t : ℝ := 41 / 54
    let v : ℝ := 1 / (k : ℝ)
    let Q : ℝ := (2 * (k : ℝ) + 2) / (3 * (k : ℝ) + 1)
    let κ : ℝ := (1 - t) * (3 + v) * (2 + v)
    let J : ℝ → ℝ := fun a =>
      (1 - v) * ((48 / t) * (1 / t - a) - (24 / t) * Q + 1) + (54 * κ - 27) * a - 54
    0 < J (1 / 2) ∧ 0 < J (7 / 10) := by
  intro t v Q κ J
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h3k1_pos : (0 : ℝ) < 3 * (k : ℝ) + 1 := by positivity
  let xk : ℝ := (k : ℝ) - 5
  have hxk_nn : 0 ≤ xk := by
    dsimp only [xk]
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    linarith
  have hk_eq : (k : ℝ) = xk + 5 := by dsimp only [xk]; ring
  constructor
  · have hnum : J (1 / 2) * (2 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1)) =
        1907088 + 1320827 * xk + 344171 * xk ^ 2 + 31083 * xk ^ 3 := by
      dsimp only [J, κ, Q, t, v]
      field_simp [hk_pos.ne', h3k1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 2 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) < 1907088 + 1320827 * xk + 344171 * xk ^ 2 + 31083 * xk ^ 3 := by positivity
    nlinarith only [hnum, hden_pos, hpos]
  · have hnum : J (7 / 10) * (10 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1)) =
        28287856 + 10444277 * xk + 1124305 * xk ^ 2 + 32169 * xk ^ 3 := by
      dsimp only [J, κ, Q, t, v]
      field_simp [hk_pos.ne', h3k1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 10 * 41 ^ 2 * (k : ℝ) ^ 2 * (3 * (k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) < 28287856 + 10444277 * xk + 1124305 * xk ^ 2 + 32169 * xk ^ 3 := by positivity
    nlinarith only [hnum, hden_pos, hpos]

/-- Proposition 2.3 uniform proof for ALL `k ≥ 5`, `3k + 2 ≤ N < 4k` (Appendix A of Fan-Chen, sharpened from `k ≥ 8` to `k ≥ 5`!). -/
lemma prop_2_3_ge5 {N k : ℕ} (hk5 : 5 ≤ k) (hN_lo : 3 * k + 2 ≤ N) (hN_hi : N < 4 * k)
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) < ((nonnegSets x k).card : ℝ) := by
  by_contra hle; push Not at hle
  have hk : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkN : k < N := by omega
  have h2k : 2 * k < N := by omega
  have hN4 : 4 ≤ N := by omega
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin N → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin N, y i := by
    have : ∑ i : Fin N, y i = ∑ i : Fin N, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin N, y i ≤ y ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩ :=
    fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hle
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  let t : ℝ := 41 / 54
  let v : ℝ := 1 / (k : ℝ)
  let T : ℝ := (N : ℝ) / (k : ℝ)
  let S : ℝ := 3 + 2 * v
  let Q : ℝ := (S - 1) / (S - v)
  let QT : ℝ := (T - 1) / (T - v)
  let P : ℝ := t / S + 2 * v / ((S - 1) * (S - v))
  let κ : ℝ := (1 - t) * (3 + v) * (2 + v)
  have hmu : W.mu ≤ t * ((k : ℝ) / (N : ℝ)) := by
    have hcard_le : ((kSets N k).filter (fun S => 0 < ssum W.x S)).card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    unfold NormWeights.mu
    rw [div_le_iff₀ hC_pos]
    have hcard_r : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      exact_mod_cast hcard_le
    have h1 : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ t * ((N - 1).choose (k - 1) : ℝ) :=
      hcard_r.trans hle
    have h2 : t * ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = t * ((N - 1).choose (k - 1) : ℝ) := by
      have h3 : ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by
        rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
      rw [mul_assoc, h3]
    exact h1.trans_eq h2.symm
  let xk : ℝ := (k : ℝ) - 5
  have hxk_nn : 0 ≤ xk := by
    dsimp only [xk]
    have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    linarith
  have hk_eq : (k : ℝ) = xk + 5 := by dsimp only [xk]; ring
  have hT_ge_S : S ≤ T := by
    dsimp only [S, T, v]
    have : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
    rw [le_div_iff₀ hk_pos]; field_simp [hk_pos.ne']; linarith
  have hT_lt4 : T < 4 := by
    dsimp only [T]; rw [div_lt_iff₀ hk_pos]; exact_mod_cast hN_hi
  have hv_pos : 0 < v := div_pos one_pos hk_pos
  have hv_le : v ≤ 1 / 5 := by dsimp only [v]; rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 5)]; linarith only [hk_eq, hxk_nn]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_le]
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hSm1_pos : 0 < S - 1 := by dsimp only [S]; linarith only [hv_pos]
  have hSmv_pos : 0 < S - v := by dsimp only [S]; linarith only [hv_pos]
  have hTmv_pos : 0 < T - v := by linarith only [hT_ge_S, hSmv_pos]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_ge_S, hSm1_pos]
  have hbhat_ge : κ ≤ W.bhat := by
    have h1 := bhat_lb_of_prop_3_3 W hk2 hN_lo t hmu
    have hmono : (3 + v) * (2 + v) ≤ 2 * (T + v * (1 + v) / (T - 1 - 2 * v)) := by
      have hT2_pos : 0 < T - 1 - 2 * v := by dsimp only [S] at hT_ge_S; linarith only [hT_ge_S]
      have hS2 : S - 1 - 2 * v = 2 := by dsimp only [S]; ring
      have hdiff : 2 * (T + v * (1 + v) / (T - 1 - 2 * v)) - (3 + v) * (2 + v) =
          2 * (T - S) * (1 - v * (1 + v) / (2 * (T - 1 - 2 * v))) := by
        dsimp only [S]; field_simp [hT2_pos.ne']; ring
      have hbr : 0 ≤ 1 - v * (1 + v) / (2 * (T - 1 - 2 * v)) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        have h1 : 2 ≤ T - 1 - 2 * v := by dsimp only [S] at hT_ge_S; linarith only [hT_ge_S]
        have h2 : v * (1 + v) ≤ 1 := by nlinarith only [hv_pos, hv_le]
        linarith only [h1, h2]
      have : 0 ≤ 2 * (T - S) * (1 - v * (1 + v) / (2 * (T - 1 - 2 * v))) := by
        have : 0 ≤ T - S := by linarith only [hT_ge_S]
        positivity
      linarith only [hdiff, this]
    have h1mt : (0 : ℝ) < 1 - t := by dsimp only [t]; norm_num
    have h2 : κ ≤ 2 * (1 - t) * (T + v * (1 + v) / (T - 1 - 2 * v)) := by
      dsimp only [κ]; nlinarith only [hmono, h1mt]
    exact h2.trans h1
  have hκ_pos : 0 < κ := by dsimp only [κ, t]; positivity
  have hx0_le_invκ : W.x0 ≤ 1 / κ := by
    have h1 := (lemma_3_1 W).1
    have h2 : W.x0 * κ ≤ W.x0 * W.bhat := mul_le_mul_of_nonneg_left hbhat_ge (le_of_lt W.x0_pos)
    rw [le_div_iff₀ hκ_pos]; linarith only [h1, h2]
  have hx0_le_710 : W.x0 ≤ 7 / 10 := by
    have h1 : (10 / 7 : ℝ) ≤ κ := by
      dsimp only [κ, t]; nlinarith only [hv_pos]
    have h2 : 1 / κ ≤ 7 / 10 := by
      rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 10)]; linarith only [h1]
    exact hx0_le_invκ.trans h2
  have h3k1_pos : (0 : ℝ) < 3 * (k : ℝ) + 1 := by positivity
  have h3k2_pos : (0 : ℝ) < 3 * (k : ℝ) + 2 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hS_k : S = (3 * (k : ℝ) + 2) / (k : ℝ) := by
    dsimp only [S, v]; field_simp [hk_pos.ne']
  have hSm1_k : S - 1 = (2 * (k : ℝ) + 2) / (k : ℝ) := by
    rw [hS_k]; field_simp [hk_pos.ne']; ring
  have hSmv_k : S - v = (3 * (k : ℝ) + 1) / (k : ℝ) := by
    dsimp only [S, v]; field_simp [hk_pos.ne']; ring
  have hP_eq_k : P = t * (k : ℝ) / (3 * (k : ℝ) + 2) + (k : ℝ) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 1)) := by
    dsimp only [P]; rw [hSm1_k, hSmv_k, hS_k]; dsimp only [v]
    field_simp [hk_pos.ne', h3k1_pos.ne', h3k2_pos.ne', hk1_pos.ne']
  have hQ_eq_k : Q = (2 * (k : ℝ) + 2) / (3 * (k : ℝ) + 1) := by
    dsimp only [Q]; rw [hSm1_k, hSmv_k]
    field_simp [hk_pos.ne', h3k1_pos.ne']
  have hP_le_tQ2 : P ≤ t * Q / 2 := by
    rw [hP_eq_k, hQ_eq_k, ← sub_nonneg]
    have hnum : (t * ((2 * (k : ℝ) + 2) / (3 * (k : ℝ) + 1)) / 2 -
        (t * (k : ℝ) / (3 * (k : ℝ) + 2) + (k : ℝ) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 1)))) *
        (54 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1)) =
        822 + 158 * xk + 2 * xk ^ 2 := by
      dsimp only [t]; field_simp [h3k1_pos.ne', h3k2_pos.ne', hk1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 54 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) ≤ 822 + 158 * xk + 2 * xk ^ 2 := by positivity
    nlinarith only [hnum, hden_pos, hpos]
  have hP_lt_49 : P < (4 / 9 : ℝ) * (1 - t / 2) := by
    rw [hP_eq_k, ← sub_pos]
    have hnum : ((4 / 9 : ℝ) * (1 - t / 2) -
        (t * (k : ℝ) / (3 * (k : ℝ) + 2) + (k : ℝ) / (((k : ℝ) + 1) * (3 * (k : ℝ) + 1)))) *
        (486 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1)) =
        258 + 2338 * xk + 963 * xk ^ 2 + 99 * xk ^ 3 := by
      dsimp only [t]; field_simp [h3k1_pos.ne', h3k2_pos.ne', hk1_pos.ne']; rw [hk_eq]; ring
    have hden_pos : (0 : ℝ) < 486 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
    have hpos : (0 : ℝ) < 258 + 2338 * xk + 963 * xk ^ 2 + 99 * xk ^ 3 := by positivity
    nlinarith only [hnum, hden_pos, hpos]
  have hdp_ge_QTt : QT / t ≤ W.dp := by
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp := W.mu_pos_and_dp_ge.2
    have hlam_eq : lam N k / (t * ((k : ℝ) / (N : ℝ))) = QT / t := by
      dsimp only [QT, T, v]; unfold lam
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', hTmv_pos.ne']
    rw [← hlam_eq]
    exact (div_le_div_of_nonneg_left (le_of_lt (lam_pos hk hkN)) hmu_pos hmu).trans hdp
  have hQT_ge_Q : Q ≤ QT := by
    dsimp only [Q, QT]
    rw [div_le_div_iff₀ hSmv_pos hTmv_pos]
    nlinarith only [hT_ge_S, h1mv_pos]
  have hdp_ub : ∀ H : ℝ, W.x0 ≤ H → 1 / 2 ≤ H → W.dp ≤ QT * H + P * W.d := by
    intro H hHx hHhalf
    have hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H := by
      have : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNk_pos (by norm_num : (0 : ℝ) < 2)]
        have : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
        linarith
      exact this.trans hHhalf
    have hub := lemma_3_2_ub W H hHx hH_fl
    have hQT_eq : ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) = QT := by
      dsimp only [QT, T, v]; field_simp [hNm1_pos.ne', hk_pos.ne', hTmv_pos.ne']
    have hcoef_le : W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) ≤ P := by
      have h1 : W.mu ≤ t / S := by
        have : (k : ℝ) / (N : ℝ) ≤ 1 / S := by
          dsimp only [T] at hT_ge_S
          rw [div_le_div_iff₀ hN_pos hS_pos]
          have hTmul : S * (k : ℝ) ≤ (N : ℝ) := (le_div_iff₀ hk_pos).mp hT_ge_S
          linarith only [hTmul]
        have ht_nn : (0 : ℝ) ≤ t := by dsimp only [t]; norm_num
        exact hmu.trans (by
          have := mul_le_mul_of_nonneg_left this ht_nn
          rwa [mul_one_div] at this)
      have h2 : (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) ≤ 2 * v / ((S - 1) * (S - v)) := by
        have hrew : (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) =
            v / ((T - 1) * (T - v) * H) := by
          dsimp only [T, v]; field_simp [hk_pos.ne', hNk_pos.ne', hNm1_pos.ne', hTm1_pos.ne', hTmv_pos.ne', (by linarith only [hHhalf] : H ≠ 0)]
        rw [hrew]
        have hden : (S - 1) * (S - v) * (1 / 2) ≤ (T - 1) * (T - v) * H := by
          have ha : (S - 1) * (S - v) ≤ (T - 1) * (T - v) :=
            mul_le_mul (by linarith only [hT_ge_S]) (by linarith only [hT_ge_S]) (le_of_lt hSmv_pos) (le_of_lt hTm1_pos)
          exact mul_le_mul ha hHhalf (by norm_num) (by positivity)
        have hstep := div_le_div_of_nonneg_left (le_of_lt hv_pos) (by positivity) hden
        refine hstep.trans_eq ?_
        field_simp [hSm1_pos.ne', hSmv_pos.ne']
      dsimp only [P]; linarith only [h1, h2]
    rw [hQT_eq] at hub
    have hd_nn : 0 ≤ W.d := le_of_lt W.d_pos
    nlinarith only [hub, hcoef_le, hd_nn]
  have hx0_gt_half : 1 / 2 < W.x0 := by
    by_contra hle; push Not at hle
    let w : ℝ := W.dp / W.d
    have hd_pos : 0 < W.d := W.d_pos
    have hw_gt_49 : 4 / 9 < w := by
      have h311 := prop_3_3_w W hk2 h2k t hmu
      let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
      have hr_le : r ≤ 1 / 2 := by
        dsimp only [r]; rw [div_le_div_iff₀ hNk_pos (by norm_num : (0 : ℝ) < 2)]
        have : 3 * (k : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN_lo
        linarith
      have hr_gt_13 : 1 / 3 < r := by
        dsimp only [r]; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hNk_pos]
        have : (N : ℝ) < 4 * (k : ℝ) := by exact_mod_cast hN_hi
        linarith
      have hr_pos : 0 < r := div_pos hk_pos hNk_pos
      have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt hd_pos)
      by_contra hw_le; push Not at hw_le
      have hpoly : 0 < 1 + (1 + r) * w ^ 2 - (2 + r + t * (1 - r)) * w := by
        have h1 : (2 + r + t * (1 - r)) * w - (1 + (1 + r) * w ^ 2) =
            ((2 + r + t * (1 - r)) - (1 + r) * (w + 4 / 9)) * (w - 4 / 9) +
            ((2 + r + t * (1 - r)) * (4 / 9) - (1 + (1 + r) * (4 / 9) ^ 2)) := by ring
        have hslope : 0 ≤ (2 + r + t * (1 - r)) - (1 + r) * (w + 4 / 9) := by
          dsimp only [t]; nlinarith only [hr_pos, hr_le, hw_nn, hw_le]
        have h49 : (2 + r + t * (1 - r)) * (4 / 9) - (1 + (1 + r) * (4 / 9) ^ 2) < 0 := by
          dsimp only [t]; linarith only [hr_gt_13]
        have hprod : ((2 + r + t * (1 - r)) - (1 + r) * (w + 4 / 9)) * (w - 4 / 9) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hslope (by linarith only [hw_le])
        have hneg : (2 + r + t * (1 - r)) * w - (1 + (1 + r) * w ^ 2) < 0 := by
          rw [h1]; exact add_lt_of_le_of_neg hprod h49
        linarith only [hneg]
      dsimp only [r, w] at hpoly h311; linarith only [hpoly, h311]
    have hub := hdp_ub (1 / 2) hle le_rfl
    have hQT_le : QT ≤ t * W.dp := by
      have ht_pos : (0 : ℝ) < t := by dsimp only [t]; norm_num
      exact (div_le_iff₀ ht_pos).mp hdp_ge_QTt |>.trans_eq (mul_comm _ _)
    have hw_ub : (1 - t / 2) * w ≤ P := by
      have hQThalf : QT * (1 / 2) ≤ (t / 2) * W.dp := by
        have h := mul_le_mul_of_nonneg_right hQT_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hrew : t * W.dp * (1 / 2) = (t / 2) * W.dp := by ring
        linarith only [h, hrew]
      have h1 : W.dp ≤ (t / 2) * W.dp + P * W.d := by linarith only [hub, hQThalf]
      have h2 : (1 - t / 2) * W.dp ≤ P * W.d := by linarith only [h1]
      dsimp only [w]; rw [mul_div_assoc', div_le_iff₀ hd_pos]; linarith only [h2]
    have h1mt2 : (0 : ℝ) < 1 - t / 2 := by dsimp only [t]; norm_num
    nlinarith only [hw_gt_49, hw_ub, hP_lt_49, h1mt2]
  have hub := hdp_ub W.x0 le_rfl (le_of_lt hx0_gt_half)
  have ht_pos : (0 : ℝ) < t := by dsimp only [t]; norm_num
  have hP_pos : 0 < P := by dsimp only [P, t]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hd_ge : (2 / t) * (1 / t - W.x0) ≤ W.d := by
    have h1 : QT * (1 / t - W.x0) ≤ P * W.d := by
      have : QT * (1 / t - W.x0) = QT / t - QT * W.x0 := by ring
      linarith only [hdp_ge_QTt, hub, this]
    have h2 : Q * (1 / t - W.x0) ≤ (t * Q / 2) * W.d := by
      have h1tx : 0 < 1 / t - W.x0 := by dsimp only [t]; linarith only [hx0_le_710]
      have hqa : Q * (1 / t - W.x0) ≤ QT * (1 / t - W.x0) := mul_le_mul_of_nonneg_right hQT_ge_Q (le_of_lt h1tx)
      have hpd : P * W.d ≤ (t * Q / 2) * W.d := mul_le_mul_of_nonneg_right hP_le_tQ2 (le_of_lt W.d_pos)
      linarith only [hqa, h1, hpd]
    have h3 : (2 / t) * (1 / t - W.x0) * (t * Q / 2) = Q * (1 / t - W.x0) := by
      field_simp [ht_pos.ne']
    have htQ2_pos : 0 < t * Q / 2 := by positivity
    nlinarith only [h2, h3, htQ2_pos]
  have hdm_ge : (2 / t) * (1 / t - W.x0) - Q / t ≤ W.dm := by
    have h1 : W.dm = W.d - W.dp := by linarith only [W.dp_add_dm]
    have h2 : W.d - W.dp ≥ (1 - P) * W.d - QT * W.x0 := by linarith only [hub]
    have hdm1 : QT * ((1 / t - W.x0) / P - 1 / t) ≤ W.dm := by
      have hPd : QT * (1 / t - W.x0) ≤ P * W.d := by
        have : QT * (1 / t - W.x0) = QT / t - QT * W.x0 := by ring
        linarith only [hdp_ge_QTt, hub, this]
      have h1mP : 0 ≤ 1 - P := by dsimp only [t] at hP_lt_49; linarith only [hP_lt_49]
      have hd_lb_P : QT * (1 / t - W.x0) / P ≤ W.d := (div_le_iff₀ hP_pos).mpr (by linarith only [hPd])
      have hmul : (1 - P) * (QT * (1 / t - W.x0) / P) ≤ (1 - P) * W.d := mul_le_mul_of_nonneg_left hd_lb_P h1mP
      have hid : (1 - P) * (QT * (1 / t - W.x0) / P) - QT * W.x0 = QT * ((1 / t - W.x0) / P - 1 / t) := by
        field_simp [hP_pos.ne', ht_pos.ne']; ring
      linarith only [h1, h2, hmul, hid]
    have hbr_ge : (2 / (t * Q)) * (1 / t - W.x0) - 1 / t ≤ (1 / t - W.x0) / P - 1 / t := by
      have h1tx : 0 < 1 / t - W.x0 := by dsimp only [t]; linarith only [hx0_le_710]
      have hdiv := div_le_div_of_nonneg_left (le_of_lt h1tx) hP_pos hP_le_tQ2
      have hrew : (1 / t - W.x0) / (t * Q / 2) = (2 / (t * Q)) * (1 / t - W.x0) := by
        field_simp [ht_pos.ne', hQ_pos.ne']
      linarith only [hdiv, hrew]
    have hbr_pos : 0 ≤ (2 / (t * Q)) * (1 / t - W.x0) - 1 / t := by
      have hQ_le1 : Q ≤ 1 := by dsimp only [Q, S]; rw [div_le_one hSmv_pos]; linarith only [hv_le]
      have h1tx : 1 / 2 ≤ 1 / t - W.x0 := by dsimp only [t]; linarith only [hx0_le_710]
      have h1 : 1 / t ≤ (2 / (t * Q)) * (1 / 2) := by
        have : (2 / (t * Q)) * (1 / 2) = 1 / (t * Q) := by field_simp [ht_pos.ne', hQ_pos.ne']
        rw [this]; exact div_le_div_of_nonneg_left zero_le_one (mul_pos ht_pos hQ_pos) (by nlinarith only [ht_pos, hQ_le1])
      have h2 : (2 / (t * Q)) * (1 / 2) ≤ (2 / (t * Q)) * (1 / t - W.x0) := by
        have : 0 < 2 / (t * Q) := by positivity
        nlinarith only [h1tx, this]
      linarith only [h1, h2]
    have hstep : Q * ((2 / (t * Q)) * (1 / t - W.x0) - 1 / t) ≤ QT * ((1 / t - W.x0) / P - 1 / t) :=
      mul_le_mul hQT_ge_Q hbr_ge hbr_pos (le_of_lt (lt_of_lt_of_le hQ_pos hQT_ge_Q))
    have hrew : Q * ((2 / (t * Q)) * (1 / t - W.x0) - 1 / t) = (2 / t) * (1 / t - W.x0) - Q / t := by
      field_simp [ht_pos.ne', hQ_pos.ne']
    linarith only [hdm1, hstep, hrew]
  have hK_le : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ 2 / 3 :=
    prop_2_3_ge5_K_le hk5 hN_lo hN_hi W
  have hA1 := holder_linear W hk2 hN4 (2 / 3) 3 hK_le (by norm_num)
  have hd_le_83 : W.d ≤ 8 / 3 := by
    have h4 := (lemma_3_4 W hN4).2.2.2
    linarith only [h4, hK_le]
  have hd_ge_32 : 3 / 2 ≤ W.d := by
    have h1 : 3 / 2 ≤ (2 / t) * (1 / t - W.x0) := by dsimp only [t]; linarith only [hx0_le_710]
    linarith only [h1, hd_ge]
  have hKd2_le : (2 / 3 : ℝ) * W.d ^ 2 ≤ 3 * W.d - 3 := by
    have hid : (3 * W.d - 3) - (2 / 3 : ℝ) * W.d ^ 2 = (1 / 3 : ℝ) * (2 * W.d - 3) * (3 - W.d) := by ring
    have hnn : 0 ≤ (1 / 3 : ℝ) * (2 * W.d - 3) * (3 - W.d) := by nlinarith only [hd_ge_32, hd_le_83]
    linarith only [hid, hnn]
  have hdp3_ge : 3 * W.dp - 2 ≤ W.dp ^ 3 := by
    have hid : W.dp ^ 3 - (3 * W.dp - 2) = (W.dp - 1) ^ 2 * (W.dp + 2) := by ring
    have hnn : 0 ≤ (W.dp - 1) ^ 2 * (W.dp + 2) := by nlinarith only [W.dp_nonneg, sq_nonneg (W.dp - 1)]
    linarith only [hid, hnn]
  let J : ℝ → ℝ := fun a =>
    (1 - v) * ((48 / t) * (1 / t - a) - (24 / t) * Q + 1) + (54 * κ - 27) * a - 54
  have hJ_le : J W.x0 ≤ 0 := by
    have h1 : 24 * W.dm + 1 ≤ W.dp ^ 3 + 3 * (3 : ℝ) ^ 2 * W.dm - (2 / 3) * W.d ^ 2 := by
      have : W.dp + W.dm = W.d := W.dp_add_dm
      linarith only [hdp3_ge, hKd2_le, this]
    have h2 : (48 / t) * (1 / t - W.x0) - (24 / t) * Q + 1 ≤ 24 * W.dm + 1 := by
      have hrew : (48 / t) * (1 / t - W.x0) - (24 / t) * Q = 24 * ((2 / t) * (1 / t - W.x0) - Q / t) := by ring
      linarith only [hdm_ge, hrew]
    have h3 : (1 - v) * ((48 / t) * (1 / t - W.x0) - (24 / t) * Q + 1) ≤
        (1 - v) * (W.dp ^ 3 + 3 * (3 : ℝ) ^ 2 * W.dm - (2 / 3) * W.d ^ 2) :=
      mul_le_mul_of_nonneg_left (h2.trans h1) (le_of_lt h1mv_pos)
    have h4 : 3 * (3 : ℝ) ^ 2 * W.x0 + 2 * (3 : ℝ) ^ 3 * (1 - W.x0 * W.bhat) ≤
        54 - (54 * κ - 27) * W.x0 := by
      have hxb : W.x0 * κ ≤ W.x0 * W.bhat := mul_le_mul_of_nonneg_left hbhat_ge (le_of_lt W.x0_pos)
      linarith only [hxb]
    have hA1' : (1 - v) * (W.dp ^ 3 + 3 * (3 : ℝ) ^ 2 * W.dm - (2 / 3) * W.d ^ 2) ≤
        3 * (3 : ℝ) ^ 2 * W.x0 + 2 * (3 : ℝ) ^ 3 * (1 - W.x0 * W.bhat) := hA1
    have hJ_def : J W.x0 = (1 - v) * ((48 / t) * (1 / t - W.x0) - (24 / t) * Q + 1) + (54 * κ - 27) * W.x0 - 54 := rfl
    linarith only [hA1', h3, h4, hJ_def]
  have hJ_ends := prop_2_3_ge5_J_pos hk5
  have hJ_half : 0 < J (1 / 2) := by
    have h := hJ_ends.1; dsimp only [J]; rw [hQ_eq_k]; exact h
  have hJ_710 : 0 < J (7 / 10) := by
    have h := hJ_ends.2; dsimp only [J]; rw [hQ_eq_k]; exact h
  have haff : (7 / 10 - 1 / 2 : ℝ) * J W.x0 =
      (7 / 10 - W.x0) * J (1 / 2) + (W.x0 - 1 / 2) * J (7 / 10) := by
    dsimp only [J]; ring
  have hpos : 0 < (7 / 10 - W.x0) * J (1 / 2) + (W.x0 - 1 / 2) * J (7 / 10) := by
    have h1 : 0 ≤ (7 / 10 - W.x0) * J (1 / 2) := mul_nonneg (by linarith only [hx0_le_710]) (le_of_lt hJ_half)
    have h2 : 0 < (W.x0 - 1 / 2) * J (7 / 10) := mul_pos (by linarith only [hx0_gt_half]) hJ_710
    linarith only [h1, h2]
  linarith only [haff, hpos, hJ_le]

/-- Helper: rule out `W.x0 ≤ H` via either `(3.11)` or the 4th-moment inequality `dp0*(1 - 3w + 3w^2) ≤ K_ub * w`. -/
lemma x0_gt_of_w_contradiction {N k : ℕ} (W : NormWeights N k) (hk2 : 2 ≤ k) (h2k : 2 * k < N) (hN4 : 4 ≤ N)
    (t_mu K_ub H : ℝ) (ht_pos : 0 < t_mu) (hmu : W.mu ≤ t_mu * ((k : ℝ) / (N : ℝ)))
    (hK : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) ≤ K_ub)
    (hH_fl : ((k : ℝ) - 1) / ((N : ℝ) - (k : ℝ)) ≤ H) (hH_pos : 0 < H) (htH_lt1 : t_mu * H < 1)
    (hcontra :
      let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
      let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
      let dp0 : ℝ := Q / t_mu
      let u : ℝ := (t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) / (1 - t_mu * H)
      u ≤ 1 / 2 ∧ (0 < 1 + (1 + r) * u ^ 2 - (2 + r + t_mu * (1 - r)) * u ∨
        0 < dp0 * (1 - 3 * u + 3 * u ^ 2) - K_ub * u)) :
    H < W.x0 := by
  by_contra hle; push Not at hle
  have hk := W.hk; have hkN := W.hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hd_pos : 0 < W.d := W.d_pos
  let r : ℝ := (k : ℝ) / ((N : ℝ) - (k : ℝ))
  let Q : ℝ := ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)
  let dp0 : ℝ := Q / t_mu
  let w : ℝ := W.dp / W.d
  let u : ℝ := (t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) / (1 - t_mu * H)
  have hdp_ge : dp0 ≤ W.dp := by
    have hmu_pos := W.mu_pos_and_dp_ge.1
    have hdp := W.mu_pos_and_dp_ge.2
    have hlam_eq : lam N k / (t_mu * ((k : ℝ) / (N : ℝ))) = dp0 := by
      dsimp only [dp0, Q]; unfold lam
      field_simp [hN_pos.ne', hNm1_pos.ne', hk_pos.ne', ht_pos.ne']
    rw [← hlam_eq]
    exact (div_le_div_of_nonneg_left (le_of_lt (lam_pos hk hkN)) hmu_pos hmu).trans hdp
  have hw_le_u : w ≤ u := by
    have hub := lemma_3_2_ub W H hle hH_fl
    have hQ_le : Q * H ≤ t_mu * H * W.dp := by
      have : Q ≤ t_mu * W.dp := (div_le_iff₀ ht_pos).mp hdp_ge |>.trans_eq (mul_comm _ _)
      nlinarith only [this, hH_pos]
    have hcoef : W.mu + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) ≤
        t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H) := by
      linarith only [hmu]
    have h1 : (1 - t_mu * H) * W.dp ≤
        (t_mu * ((k : ℝ) / (N : ℝ)) + (k : ℝ) / (((N : ℝ) - (k : ℝ)) * ((N : ℝ) - 1) * H)) * W.d := by
      have h2 := mul_le_mul_of_nonneg_right hcoef (le_of_lt hd_pos)
      dsimp only [Q] at hQ_le; linarith only [hub, hQ_le, h2]
    dsimp only [w, u]
    rw [div_le_div_iff₀ hd_pos (by linarith only [htH_lt1])]
    linarith only [h1]
  have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt hd_pos)
  have hu_le : u ≤ 1 / 2 := hcontra.1
  rcases hcontra.2 with h311_bad | h4th_bad
  · have h311 := prop_3_3_w W hk2 h2k t_mu hmu
    have hr_pos : 0 < r := div_pos hk_pos hNk_pos
    have hr_lt1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one hNk_pos]
      have : 2 * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2k
      linarith
    have hdec : 1 + (1 + r) * u ^ 2 - (2 + r + t_mu * (1 - r)) * u ≤
        1 + (1 + r) * w ^ 2 - (2 + r + t_mu * (1 - r)) * w := by
      have hid : (1 + (1 + r) * w ^ 2 - (2 + r + t_mu * (1 - r)) * w) -
          (1 + (1 + r) * u ^ 2 - (2 + r + t_mu * (1 - r)) * u) =
          (u - w) * ((2 + r + t_mu * (1 - r)) - (1 + r) * (w + u)) := by ring
      have hslope : 0 ≤ (2 + r + t_mu * (1 - r)) - (1 + r) * (w + u) := by
        nlinarith only [hr_pos, hr_lt1, ht_pos, hw_nn, hw_le_u, hu_le]
      have : 0 ≤ (u - w) * ((2 + r + t_mu * (1 - r)) - (1 + r) * (w + u)) :=
        mul_nonneg (by linarith only [hw_le_u]) hslope
      linarith only [hid, this]
    dsimp only [r, w] at hdec h311; linarith only [h311_bad, hdec, h311]
  · -- 4th-moment bound: `dp0 * (1 - 3 w + 3 w^2) ≤ K_ub * w`, decreasing in `w` on `[0, 1/2]`!
    have h4th_w : dp0 * (1 - 3 * w + 3 * w ^ 2) ≤ K_ub * w := by
      have hcub := (lemma_3_4 W hN4).2.2.1
      have hcub_K : W.dp ^ 3 + W.dm ^ 3 ≤ K_ub * W.d ^ 2 := by
        have : avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) * W.d ^ 2 ≤ K_ub * W.d ^ 2 :=
          mul_le_mul_of_nonneg_right hK (sq_nonneg _)
        linarith only [hcub, this]
      have hid : W.dp ^ 3 + W.dm ^ 3 = W.d ^ 3 * (1 - 3 * w + 3 * w ^ 2) := by
        have hdm : W.dm = (1 - w) * W.d := by
          dsimp only [w]; field_simp [hd_pos.ne']; linarith only [W.dp_add_dm]
        have hdp : W.dp = w * W.d := by dsimp only [w]; field_simp [hd_pos.ne']
        rw [hdp, hdm]; ring
      rw [hid] at hcub_K
      have hd_poly : W.d * (1 - 3 * w + 3 * w ^ 2) ≤ K_ub := by
        have hd2 : 0 < W.d ^ 2 := sq_pos_of_pos hd_pos
        nlinarith only [hcub_K, hd2]
      have h13w_pos : 0 < 1 - 3 * w + 3 * w ^ 2 := by nlinarith only [sq_nonneg (w - 1 / 2)]
      have hmul := mul_le_mul_of_nonneg_right hd_poly hw_nn
      have hw_d : W.d * w = W.dp := by dsimp only [w]; field_simp [hd_pos.ne']
      have hL : W.d * (1 - 3 * w + 3 * w ^ 2) * w = W.dp * (1 - 3 * w + 3 * w ^ 2) := by
        linear_combination (1 - 3 * w + 3 * w ^ 2) * hw_d
      have hdp_m : dp0 * (1 - 3 * w + 3 * w ^ 2) ≤ W.dp * (1 - 3 * w + 3 * w ^ 2) :=
        mul_le_mul_of_nonneg_right hdp_ge (le_of_lt h13w_pos)
      linarith only [hmul, hL, hdp_m]
    have hK_nn : 0 ≤ K_ub := by
      have h1 : 0 ≤ avgK N k (fun S => (ssum W.x S) ^ 4) / (lam N k * W.d ^ 2) :=
        div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (Nat.cast_nonneg _))
          (by have := lam_pos hk hkN; positivity)
      exact h1.trans hK
    have hdp0_nn : 0 ≤ dp0 := by dsimp only [dp0, Q]; positivity
    have hdec : dp0 * (1 - 3 * u + 3 * u ^ 2) - K_ub * u ≤ dp0 * (1 - 3 * w + 3 * w ^ 2) - K_ub * w := by
      have hid : (dp0 * (1 - 3 * w + 3 * w ^ 2) - K_ub * w) -
          (dp0 * (1 - 3 * u + 3 * u ^ 2) - K_ub * u) =
          (u - w) * (dp0 * (3 - 3 * (w + u)) + K_ub) := by ring
      have hslope : 0 ≤ dp0 * (3 - 3 * (w + u)) + K_ub := by
        nlinarith only [hdp0_nn, hK_nn, hw_le_u, hu_le]
      have : 0 ≤ (u - w) * (dp0 * (3 - 3 * (w + u)) + K_ub) := mul_nonneg (by linarith only [hw_le_u]) hslope
      linarith only [hid, this]
    linarith only [h4th_bad, hdec, h4th_w]

/-- Proposition 2.3 small cases `(k, N) ∈ {(3, 11), (4, 14), (4, 15)}`. -/
lemma prop_2_3_small {N k : ℕ} (hcase : (k = 3 ∧ N = 11) ∨ (k = 4 ∧ N = 14) ∨ (k = 4 ∧ N = 15))
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) < ((nonnegSets x k).card : ℝ) := by
  by_contra hle; push Not at hle
  have hk : 1 ≤ k := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hk2 : 2 ≤ k := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hkN : k < N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h2k : 2 * k < N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hN4 : 4 ≤ N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h3k2 : 3 * k + 2 ≤ N := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin N → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin N, y i := by
    have : ∑ i : Fin N, y i = ∑ i : Fin N, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin N, y i ≤ y ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (le_of_lt hkN)⟩ :=
    fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hle
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hmu : W.mu ≤ (41 / 54 : ℝ) * ((k : ℝ) / (N : ℝ)) := by
    have hcard_le : ((kSets N k).filter (fun S => 0 < ssum W.x S)).card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hid1 : (N : ℝ) * ((N - 1).choose (k - 1) : ℝ) = (k : ℝ) * (N.choose k : ℝ) := by
      have hnat : N * (N - 1).choose (k - 1) = k * N.choose k := by
        have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
        have ha : N - 1 + 1 = N := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    unfold NormWeights.mu; rw [div_le_iff₀ hC_pos]
    have hcard_r : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      exact_mod_cast hcard_le
    have h1 : (((kSets N k).filter (fun S => 0 < ssum W.x S)).card : ℝ) ≤ (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) :=
      hcard_r.trans hle
    have h2 : (41 / 54 : ℝ) * ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) := by
      have h3 : ((k : ℝ) / (N : ℝ)) * (N.choose k : ℝ) = ((N - 1).choose (k - 1) : ℝ) := by
        rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
      rw [mul_assoc, h3]
    linarith only [h1, h2]
  have hbhat_raw := bhat_lb_of_prop_3_3 W hk2 h3k2 (41 / 54) hmu
  have hK_raw := (lemma_3_4 W hN4).1
  have hx0_bhat := (lemma_3_1 W).1
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `(k, N) = (3, 11)`: `bhat ≥ 455/243`, `K ≤ 7/12`, `x0 ∈ [1/2, 243/455]`, `h = 3`!
    have hb : (455 / 243 : ℝ) ≤ W.bhat := by norm_num at hbhat_raw; linarith
    have hK : avgK 11 3 (fun S => (ssum W.x S) ^ 4) / (lam 11 3 * W.d ^ 2) ≤ 7 / 12 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (1 / 2 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      (41 / 54) (7 / 12) (1 / 2) (by norm_num) hmu hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 243 / 455 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) (41 / 54) (455 / 243) (7 / 12) 3 (1 / 2) (243 / 455)
      (by norm_num) hmu hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- `(k, N) = (4, 14)`: `bhat ≥ 169/96`, `K ≤ 27/44`, `x0 ∈ [1/2, 96/169]`, `h = 3`!
    have hb : (169 / 96 : ℝ) ≤ W.bhat := by norm_num at hbhat_raw; linarith
    have hK : avgK 14 4 (fun S => (ssum W.x S) ^ 4) / (lam 14 4 * W.d ^ 2) ≤ 27 / 44 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (1 / 2 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      (41 / 54) (27 / 44) (1 / 2) (by norm_num) hmu hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inl (by norm_num)⟩
    have hx_hi : W.x0 ≤ 96 / 169 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) (41 / 54) (169 / 96) (27 / 44) 3 (1 / 2) (96 / 169)
      (by norm_num) hmu hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- `(k, N) = (4, 15)`: `bhat ≥ 455/243`, `K ≤ 15/26`, `x0 ∈ [1/2, 243/455]`, `h = 3`!
    have hb : (455 / 243 : ℝ) ≤ W.bhat := by norm_num at hbhat_raw; linarith
    have hK : avgK 15 4 (fun S => (ssum W.x S) ^ 4) / (lam 15 4 * W.d ^ 2) ≤ 15 / 26 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (1 / 2 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      (41 / 54) (15 / 26) (1 / 2) (by norm_num) hmu hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inl (by norm_num)⟩
    have hx_hi : W.x0 ≤ 243 / 455 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) (41 / 54) (455 / 243) (15 / 26) 3 (1 / 2) (243 / 455)
      (by norm_num) hmu hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Proposition 2.3 (valid for all `k ≥ 3`, `3k + 2 ≤ N < 4k`!):
`((nonnegSets x k).card : ℝ) > (41 / 54) * C(N - 1, k - 1)`. -/
lemma prop_2_3 {N k : ℕ} (hk3 : 3 ≤ k) (hN_lo : 3 * k + 2 ≤ N) (hN_hi : N < 4 * k)
    (x : Fin N → ℝ) (hsum : 0 ≤ ∑ i : Fin N, x i) :
    (41 / 54 : ℝ) * ((N - 1).choose (k - 1) : ℝ) < ((nonnegSets x k).card : ℝ) := by
  by_cases hk5 : 5 ≤ k
  · exact prop_2_3_ge5 hk5 hN_lo hN_hi x hsum
  · exact prop_2_3_small (by omega) x hsum

/-- Lemma 2.4 (Fan-Chen): for `k ≥ 7` and `4k < n < 5k`, if `W : NormWeights n k` has `0 < W.beta`
and `W.mu ≤ k / n` (i.e. `|G| ≤ C(n - 1, k - 1)`), then `16 / 9 + 1 / k < W.bhat`. -/
lemma lemma_2_4 {n k : ℕ} (W : NormWeights n k) (hk7 : 7 ≤ k) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (hbeta_pos : 0 < W.beta) (hmu : W.mu ≤ (k : ℝ) / (n : ℝ)) :
    16 / 9 + 1 / (k : ℝ) < W.bhat := by
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hn4k : 4 * k ≤ n := le_of_lt hn_lo
  have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNm1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : k < n))
  have hC1_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  have hC_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  let i0 : Fin n := ⟨0, by omega⟩
  let B1 := (kSets n k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  let P0' := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 ≤ ssum W.x S)
  let P1 := (kSets n k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  let P := (kSets n k).filter (fun S => 0 < ssum W.x S)
  have hP0_eq : P0' = P0 := by
    ext S; simp only [P0', P0, Finset.mem_filter]
    exact ⟨fun ⟨hS, hi, hle⟩ => ⟨hS, hi, lt_of_le_of_ne hle (W.hnonzero S hS).symm⟩,
           fun ⟨hS, hi, hlt⟩ => ⟨hS, hi, le_of_lt hlt⟩⟩
  have hB1_pos : 0 < B1.card := by
    by_contra h0; push Not at h0
    have hcard0 : B1.card = 0 := Nat.eq_zero_of_le_zero h0
    have hb0 : W.beta = 0 := by
      unfold NormWeights.beta
      have h0r : (((kSets n k).filter (fun S => (⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := W.hk; omega)) (le_of_lt W.hkN)⟩ : Fin n) ∈ S ∧ ssum W.x S < 0)).card : ℝ) = 0 := by
        exact_mod_cast hcard0
      rw [h0r, zero_div]
    linarith only [hbeta_pos, hb0]
  have hP_card : P.card + B1.card = (n - 1).choose (k - 1) + P0.card := by
    have h1 : P.card = P1.card + P0.card := by
      have hd : Disjoint P1 P0 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, P0, Finset.mem_filter] at a b; exact b.2.1 a.2.1
      have hu : P1 ∪ P0 = P := by ext S; simp only [P1, P0, P, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hu, Finset.card_union_of_disjoint hd]
    have h2 : P1.card + B1.card = (n - 1).choose (k - 1) := by
      have hd : Disjoint P1 B1 := by
        rw [Finset.disjoint_left]; intro S a b; simp only [P1, B1, Finset.mem_filter] at a b; linarith
      have hu : P1 ∪ B1 = (kSets n k).filter (fun S => i0 ∈ S) := by
        ext S; simp only [P1, B1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hS, hi, _⟩ | ⟨hS, hi, _⟩) <;> exact ⟨hS, hi⟩
        · rintro ⟨hS, hi⟩; rcases lt_or_gt_of_ne (W.hnonzero S hS) with h | h <;> [right; left] <;> exact ⟨hS, hi, h⟩
      rw [← Finset.card_union_of_disjoint hd, hu, card_kSets_mem (by omega) (by omega) i0]
    omega
  have hP_le : P.card ≤ (n - 1).choose (k - 1) := by
    have hid1 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
      have hnat : n * (n - 1).choose (k - 1) = k * n.choose k := by
        have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    have h1 : (P.card : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) := (div_le_iff₀ hC_pos).mp hmu
    have h2 : ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
    exact_mod_cast (h1.trans_eq h2)
  have hP0'_le_B1 : P0'.card ≤ B1.card := by rw [hP0_eq]; omega
  let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
  have hr_pos : 0 < r := div_pos hk_pos hNk_pos
  have hr_le_13 : r ≤ 1 / 3 := by
    dsimp only [r]; rw [div_le_div_iff₀ hNk_pos (by norm_num : (0 : ℝ) < 3)]
    have : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4k
    linarith
  have hbeta_le1 : W.beta ≤ 1 := by
    unfold NormWeights.beta
    rw [div_le_one hC1_pos]
    have hsub : B1 ⊆ (kSets n k).filter (fun S => i0 ∈ S) := by
      intro S hS; simp only [B1, Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_kSets_mem (by omega) (by omega) i0)
  have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  by_cases hn1 : n = 4 * k + 1
  · -- Case `n = 4 * k + 1`: use `lemma_2_2_strong` + `prop_2_1`!
    subst hn1
    have hglb : ∀ y : Fin (4 * k + 1 - k) → ℝ, 0 ≤ ∑ i, y i →
        (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) ≤
        ((nonnegSets y k).card : ℝ) := by
      intro y hy
      have heq_dim : 4 * k + 1 - k = 3 * k + 1 := by omega
      let e : Fin (3 * k + 1) ≃ Fin (4 * k + 1 - k) := finCongr heq_dim.symm
      let y' : Fin (3 * k + 1) → ℝ := y ∘ e
      have hy'_sum : 0 ≤ ∑ i : Fin (3 * k + 1), y' i := by
        have : ∑ i : Fin (3 * k + 1), y' i = ∑ i : Fin (4 * k + 1 - k), y i := Equiv.sum_comp e y
        linarith
      have h22 := lemma_2_2_strong hk2 y' hy'_sum
      have hcard_eq : (nonnegSets y' k).card = (nonnegSets y k).card := by
        refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
        · intro S hS; rw [nonnegSets, Finset.mem_filter] at hS ⊢
          exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS.1).2]⟩,
            by unfold ssum; rw [Finset.sum_map]; exact hS.2⟩
        · intro S₁ _ S₂ _ heq; ext a
          have hmem : e a ∈ S₁.map e.toEmbedding ↔ e a ∈ S₂.map e.toEmbedding := by rw [heq]
          simpa [Finset.mem_map] using hmem
        · intro T hT; rw [nonnegSets, Finset.mem_filter] at hT
          refine ⟨T.map e.symm.toEmbedding, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT.1).2]⟩,
              by unfold ssum at hT ⊢; rw [Finset.sum_map]; simpa [y'] using hT.2⟩, by ext a; simp⟩
      rw [← hcard_eq]
      have h22r : ((7 * k - 2 : ℕ) : ℝ) * ((3 * k - 2).choose k : ℝ) ≤
          4 * ((2 * k - 1 : ℕ) : ℝ) * ((nonnegSets y' k).card : ℝ) := by exact_mod_cast h22
      have hden : (0 : ℝ) < 4 * ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * (2 * k - 1))
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith only [h22r]
    have hp21 : (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) /
        ((4 * k + 1 - k - 1).choose (k - 1) : ℝ) ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) :=
      (prop_2_1 hk2 hn4k W.x (le_of_eq W.hsum.symm) W.hmax _ hglb hB1_pos hP0'_le_B1).2
    have hgr_gt : 41 / 54 + 5 / (24 * (k : ℝ)) <
        (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) /
        ((4 * k + 1 - k - 1).choose (k - 1) : ℝ) := by
      have hsub_eq : 4 * k + 1 - k - 1 = 3 * k := by omega
      rw [hsub_eq]
      have hratio_nat : 3 * k * (3 * k - 1) * (3 * k - 2).choose k =
          2 * (2 * k + 1) * (2 * k - 1) * (3 * k).choose (k - 1) := by
        have h1 : 3 * k * (3 * k - 1).choose (2 * k) = (2 * k + 1) * (3 * k).choose (2 * k + 1) := by
          have := Nat.add_one_mul_choose_eq (3 * k - 1) (2 * k)
          have ha : 3 * k - 1 + 1 = 3 * k := by omega
          rw [ha] at this; linarith
        have h2 : (3 * k - 1) * (3 * k - 2).choose (2 * k - 1) = (2 * k) * (3 * k - 1).choose (2 * k) := by
          have := Nat.add_one_mul_choose_eq (3 * k - 2) (2 * k - 1)
          have ha : 3 * k - 2 + 1 = 3 * k - 1 := by omega
          have hb : 2 * k - 1 + 1 = 2 * k := by omega
          rw [ha, hb] at this; linarith
        have h3 : (3 * k - 2).choose (2 * k - 1) * (2 * k - 1) = (3 * k - 2).choose (2 * k - 2) * k := by
          have := Nat.choose_succ_right_eq (3 * k - 2) (2 * k - 2)
          have ha : 2 * k - 2 + 1 = 2 * k - 1 := by omega
          have hb : 3 * k - 2 - (2 * k - 2) = k := by omega
          rw [ha, hb] at this; linarith
        have hsym1 : (3 * k).choose (2 * k + 1) = (3 * k).choose (k - 1) := by
          rw [← Nat.choose_symm (by omega : 2 * k + 1 ≤ 3 * k)]; congr 1; omega
        have hsym2 : (3 * k - 2).choose (2 * k - 2) = (3 * k - 2).choose k := by
          rw [← Nat.choose_symm (by omega : 2 * k - 2 ≤ 3 * k - 2)]; congr 1; omega
        rw [hsym1] at h1; rw [hsym2] at h3
        have hmul1 : (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1) =
            (3 * k) * (3 * k - 1) * k * (3 * k - 2).choose k := by
          calc (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1)
              = (3 * k) * (3 * k - 1) * ((3 * k - 2).choose (2 * k - 1) * (2 * k - 1)) := by ring
            _ = (3 * k) * (3 * k - 1) * ((3 * k - 2).choose k * k) := by rw [h3]
            _ = (3 * k) * (3 * k - 1) * k * (3 * k - 2).choose k := by ring
        have hmul2 : (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1) =
            2 * (2 * k + 1) * (2 * k - 1) * k * (3 * k).choose (k - 1) := by
          calc (3 * k) * (3 * k - 1) * (2 * k - 1) * (3 * k - 2).choose (2 * k - 1)
              = (2 * k - 1) * (3 * k) * ((3 * k - 1) * (3 * k - 2).choose (2 * k - 1)) := by ring
            _ = (2 * k - 1) * (3 * k) * ((2 * k) * (3 * k - 1).choose (2 * k)) := by rw [h2]
            _ = (2 * k - 1) * (2 * k) * (3 * k * (3 * k - 1).choose (2 * k)) := by ring
            _ = (2 * k - 1) * (2 * k) * ((2 * k + 1) * (3 * k).choose (k - 1)) := by rw [h1]
            _ = 2 * (2 * k + 1) * (2 * k - 1) * k * (3 * k).choose (k - 1) := by ring
        have hk0 : 0 < k := by omega
        have heq : k * (3 * k * (3 * k - 1) * (3 * k - 2).choose k) =
            k * (2 * (2 * k + 1) * (2 * k - 1) * (3 * k).choose (k - 1)) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hk0 heq
      have hc3k : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * k)]; push_cast; ring
      have hc2k : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      have hc7k : ((7 * k - 2 : ℕ) : ℝ) = 7 * (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 7 * k)]; push_cast; ring
      have hratio_r : ((3 * k - 2).choose k : ℝ) / ((3 * k).choose (k - 1) : ℝ) =
          (2 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) - 1)) / (3 * (k : ℝ) * (3 * (k : ℝ) - 1)) := by
        have hC3k_pos : (0 : ℝ) < ((3 * k).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ 3 * k)
        have h3km1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith only [hk1r]
        rw [div_eq_div_iff hC3k_pos.ne' (by positivity)]
        have hc : (3 * (k : ℝ)) * ((3 * k - 1 : ℕ) : ℝ) * ((3 * k - 2).choose k : ℝ) =
            2 * (2 * (k : ℝ) + 1) * ((2 * k - 1 : ℕ) : ℝ) * ((3 * k).choose (k - 1) : ℝ) := by exact_mod_cast hratio_nat
        rw [hc3k, hc2k] at hc
        linear_combination hc
      have hRHS_eq : (((7 * k - 2 : ℕ) : ℝ) / (4 * ((2 * k - 1 : ℕ) : ℝ))) * ((3 * k - 2).choose k : ℝ) /
          ((3 * k).choose (k - 1) : ℝ) =
          (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) := by
        rw [mul_div_assoc, hratio_r, hc7k, hc2k, div_mul_div_comm]
        have h2km1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith only [hk1r]
        have h3km1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith only [hk1r]
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hRHS_eq, ← sub_pos]
      have h3km1 : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith only [hk1r]
      have hnum : ((7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
          (41 / 54 + 5 / (24 * (k : ℝ)))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) =
          12 * (k : ℝ) ^ 2 + 137 * (k : ℝ) - 27 := by
        have ha : (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) *
            (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) = 36 * (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
        have hb : (5 / (24 * (k : ℝ))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) = 45 * (3 * (k : ℝ) - 1) := by
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
        calc ((7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
              (41 / 54 + 5 / (24 * (k : ℝ)))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1))
            = (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ) * (3 * (k : ℝ) - 1)) *
                (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
              (41 / 54 : ℝ) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
              (5 / (24 * (k : ℝ))) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) := by ring
          _ = 36 * (7 * (k : ℝ) - 2) * (2 * (k : ℝ) + 1) - (41 / 54 : ℝ) * (216 * (k : ℝ) * (3 * (k : ℝ) - 1)) -
                45 * (3 * (k : ℝ) - 1) := by rw [ha, hb]
          _ = 12 * (k : ℝ) ^ 2 + 137 * (k : ℝ) - 27 := by ring
      have hden_pos : (0 : ℝ) < 216 * (k : ℝ) * (3 * (k : ℝ) - 1) := by positivity
      have hpos : 0 < 12 * (k : ℝ) ^ 2 + 137 * (k : ℝ) - 27 := by nlinarith only [hk1r]
      nlinarith only [hnum, hden_pos, hpos]
    have hRHS_ub : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) ≤ 7 / 18 + (5 / 6) * W.beta := by
      have hid : (7 / 18 + (5 / 6) * W.beta) - ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) =
          (1 / 3 - r) * (5 + 4 * (1 / 3 + r) - (1 + 9 * (1 / 3 + r)) * W.beta) / 8 := by ring
      have hbr : 0 ≤ 5 + 4 * (1 / 3 + r) - (1 + 9 * (1 / 3 + r)) * W.beta := by
        have h1 : (1 + 9 * (1 / 3 + r)) * W.beta ≤ 1 + 9 * (1 / 3 + r) := by nlinarith only [hr_pos, hbeta_le1]
        linarith only [h1, hr_le_13]
      have hprod : 0 ≤ (1 / 3 - r) * (5 + 4 * (1 / 3 + r) - (1 + 9 * (1 / 3 + r)) * W.beta) / 8 := by
        have : 0 ≤ 1 / 3 - r := by linarith only [hr_le_13]
        positivity
      linarith only [hid, hprod]
    have hbeta_gt : 4 / 9 + 1 / (4 * (k : ℝ)) < W.beta := by
      have hrew : (5 / 6 : ℝ) * (1 / (4 * (k : ℝ))) = 5 / (24 * (k : ℝ)) := by ring
      linarith only [hgr_gt, hp21, hRHS_ub, hrew]
    have hbhat_eq : W.bhat = 4 * W.beta := by
      unfold NormWeights.bhat
      have hcast : ((4 * k + 1 : ℕ) : ℝ) - 1 = 4 * (k : ℝ) := by push_cast; ring
      rw [hcast]; field_simp [hk_pos.ne']
    rw [hbhat_eq]
    have h4 : 4 * (4 / 9 + 1 / (4 * (k : ℝ))) = 16 / 9 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    linarith only [hbeta_gt, h4]
  · -- Case `4 * k + 2 ≤ n < 5 * k`: use `prop_2_3` + `prop_2_1`!
    have hn2 : 4 * k + 2 ≤ n := by omega
    have hglb : ∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i →
        (41 / 54 : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
      intro y hy
      exact le_of_lt (prop_2_3 hk3 (by omega : 3 * k + 2 ≤ n - k) (by omega : n - k < 4 * k) y hy)
    have hp21 : (41 / 54 : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) / ((n - k - 1).choose (k - 1) : ℝ) ≤
        ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) :=
      (prop_2_1 hk2 hn4k W.x (le_of_eq W.hsum.symm) W.hmax _ hglb hB1_pos hP0'_le_B1).2
    have hCsub_pos : (0 : ℝ) < ((n - k - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - k - 1)
    rw [mul_div_cancel_right₀ _ hCsub_pos.ne'] at hp21
    by_contra hle; push Not at hle
    have hr_ub : r ≤ (k : ℝ) / (3 * (k : ℝ) + 2) := by
      dsimp only [r]
      refine div_le_div_of_nonneg_left (le_of_lt hk_pos) (by positivity) ?_
      have : 4 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hbeta_ub : W.beta ≤ (16 * (k : ℝ) + 9) / (9 * (4 * (k : ℝ) + 1)) := by
      have h1 : W.beta ≤ (16 / 9 + 1 / (k : ℝ)) * ((k : ℝ) / ((n : ℝ) - 1)) := by
        unfold NormWeights.bhat at hle
        have hmul : ((n : ℝ) - 1) * W.beta ≤ (16 / 9 + 1 / (k : ℝ)) * (k : ℝ) := (div_le_iff₀ hk_pos).mp hle
        rw [← mul_div_assoc, le_div_iff₀ hNm1_pos]
        linarith only [hmul]
      have h2 : (16 / 9 + 1 / (k : ℝ)) * ((k : ℝ) / ((n : ℝ) - 1)) = (16 * (k : ℝ) + 9) / (9 * ((n : ℝ) - 1)) := by
        field_simp [hk_pos.ne', hNm1_pos.ne']
      have h3 : (16 * (k : ℝ) + 9) / (9 * ((n : ℝ) - 1)) ≤ (16 * (k : ℝ) + 9) / (9 * (4 * (k : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have : 4 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      linarith only [h1, h2, h3]
    let r0 : ℝ := (k : ℝ) / (3 * (k : ℝ) + 2)
    let β0 : ℝ := (16 * (k : ℝ) + 9) / (9 * (4 * (k : ℝ) + 1))
    have hr0_le_13 : r0 ≤ 1 / 3 := by
      dsimp only [r0]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]; linarith only [hk_pos]
    have hβ0_le1 : β0 ≤ 1 := by
      dsimp only [β0]; rw [div_le_one (by positivity)]; linarith only [hk_pos]
    have hmono : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) ≤
        ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) := by
      have hstep1 : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) ≤
          ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β0) := by
        have ha : 0 ≤ (1 + r) / 8 := by positivity
        have hb : 0 ≤ 8 - 9 * r := by linarith only [hr_le_13]
        have h1 : (8 - 9 * r) * W.beta ≤ (8 - 9 * r) * β0 := mul_le_mul_of_nonneg_left hbeta_ub hb
        exact mul_le_mul_of_nonneg_left (by linarith only [h1]) ha
      have hstep2 : ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β0) ≤
          ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) := by
        have hid : ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) -
            ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * β0) =
            (r0 - r) * (5 + 4 * (r0 + r) - (1 + 9 * (r0 + r)) * β0) / 8 := by ring
        have hbr : 0 ≤ 5 + 4 * (r0 + r) - (1 + 9 * (r0 + r)) * β0 := by
          have h1 : (1 + 9 * (r0 + r)) * β0 ≤ 1 + 9 * (r0 + r) := by nlinarith only [hr_pos, hr_ub, hβ0_le1]
          linarith only [h1, hr_le_13, hr0_le_13]
        have hprod : 0 ≤ (r0 - r) * (5 + 4 * (r0 + r) - (1 + 9 * (r0 + r)) * β0) / 8 := by
          have : 0 ≤ r0 - r := by linarith only [hr_ub]
          positivity
        linarith only [hid, hprod]
      exact hstep1.trans hstep2
    have hlt41 : ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0) < 41 / 54 := by
      rw [← sub_pos]
      have h3k2 : (0 : ℝ) < 3 * (k : ℝ) + 2 := by positivity
      have h4k1 : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
      have hnum : (41 / 54 - ((1 + r0) / 8) * (1 + 4 * r0 + (8 - 9 * r0) * β0)) *
          (54 * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) ^ 2) =
          21 * (k : ℝ) ^ 2 - 127 * (k : ℝ) - 79 := by
        dsimp only [r0, β0]; field_simp [h3k2.ne', h4k1.ne']; ring
      have hden_pos : (0 : ℝ) < 54 * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) ^ 2 := by positivity
      have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
      have hpos : 0 < 21 * (k : ℝ) ^ 2 - 127 * (k : ℝ) - 79 := by
        have hid : 21 * (k : ℝ) ^ 2 - 127 * (k : ℝ) - 79 = ((k : ℝ) - 7) * (21 * (k : ℝ) + 20) + 61 := by ring
        nlinarith only [hid, hk7r]
      nlinarith only [hnum, hden_pos, hpos]
    linarith only [hp21, hmono, hlt41]

/-- Proposition 3.5 (Fan-Chen): MMS conjecture holds for ALL `k ≥ 7` and `4k < n < 5k`! -/
lemma prop_3_5 {n k : ℕ} (hk7 : 7 ≤ k) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  by_contra hlt; push Not at hlt
  have hk : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkN : k < n := by omega
  have h2k : 2 * k < n := by omega
  have hN4 : 4 ≤ n := by omega
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin n → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin n, y i := by
    have : ∑ i : Fin n, y i = ∑ i : Fin n, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin n, y i ≤ y ⟨0, by omega⟩ := fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hlt
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNm1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hkN)
  have hC_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hC1_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  let i0 : Fin n := ⟨0, by omega⟩
  let P := (kSets n k).filter (fun S => 0 < ssum W.x S)
  let B1 := (kSets n k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  have hP_lt : P.card < (n - 1).choose (k - 1) := by
    have hle : P.card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    exact lt_of_le_of_lt hle hlt
  have hbeta_pos : 0 < W.beta := by
    have hB1_pos : 0 < B1.card := by
      by_contra h0; push Not at h0
      have hcard0 : B1.card = 0 := Nat.eq_zero_of_le_zero h0
      have hsub : (kSets n k).filter (fun S => i0 ∈ S) ⊆ P := by
        intro S hS
        have hS' := Finset.mem_filter.mp hS
        rw [Finset.mem_filter]
        refine ⟨hS'.1, ?_⟩
        rcases lt_or_gt_of_ne (W.hnonzero S hS'.1) with hneg | hpos
        · exfalso
          have hmem : S ∈ B1 := Finset.mem_filter.mpr ⟨hS'.1, hS'.2, hneg⟩
          have : 0 < B1.card := Finset.card_pos.mpr ⟨S, hmem⟩
          omega
        · exact hpos
      have hge := Finset.card_le_card hsub
      rw [card_kSets_mem hk (le_of_lt hkN) i0] at hge
      omega
    exact div_pos (by exact_mod_cast hB1_pos) hC1_pos
  have hmu_le : W.mu ≤ (k : ℝ) / (n : ℝ) := by
    have hid1 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
      have hnat : n * (n - 1).choose (k - 1) = k * n.choose k := by
        have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have ha : n - 1 + 1 = n := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb] at this; linarith
      exact_mod_cast hnat
    unfold NormWeights.mu; rw [div_le_iff₀ hC_pos]
    have h1 : (P.card : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast le_of_lt hP_lt
    have h2 : ((k : ℝ) / (n : ℝ)) * (n.choose k : ℝ) = ((n - 1).choose (k - 1) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hid1, mul_div_cancel_left₀ _ hN_pos.ne']
    linarith only [h1, h2]
  let v : ℝ := 1 / (k : ℝ)
  let T : ℝ := (n : ℝ) / (k : ℝ)
  let κ : ℝ := 16 / 9 + v
  have hv0 : 0 ≤ v := by dsimp only [v]; positivity
  have hv7 : v ≤ 1 / 7 := by
    have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
    dsimp only [v]; rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 7)]; linarith only [hk7r]
  have hT_lo : 4 + v ≤ T := by
    dsimp only [T, v]; have : 4 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * k + 1 ≤ n)
    rw [le_div_iff₀ hk_pos]; field_simp [hk_pos.ne']; linarith
  have hT_hi : T ≤ 5 := by
    dsimp only [T]; rw [div_le_iff₀ hk_pos]; exact_mod_cast le_of_lt hn_hi
  have hbhat_gt : κ < W.bhat := lemma_2_4 W hk7 hn_lo hn_hi hbeta_pos hmu_le
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith only [hv0]
  have hx0_ub : W.x0 ≤ 1 / κ := by
    have h1 := (lemma_3_1 W).1
    have h2 : W.x0 * κ ≤ W.x0 * W.bhat := mul_le_mul_of_nonneg_left (le_of_lt hbhat_gt) (le_of_lt W.x0_pos)
    rw [le_div_iff₀ hκ_pos]; linarith only [h1, h2]
  have hK_le : avgK n k (fun S => (ssum W.x S) ^ 4) / (lam n k * W.d ^ 2) ≤ 9 / 16 := by
    have hK_ub := (lemma_3_4 W hN4).1
    let θ : ℝ := ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 1) / (((n : ℝ) - 2) * ((n : ℝ) - 3))
    have hNm2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < n))
    have hNm3 : (0 : ℝ) < (n : ℝ) - 3 := sub_pos.mpr (by exact_mod_cast (by omega : 3 < n))
    have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
    have hn4r : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hn_lo
    have hn5r : (n : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast le_of_lt hn_hi
    have hθ_hi : θ ≤ 3 / 16 := by
      dsimp only [θ]; rw [div_le_div_iff₀ (mul_pos hNm2 hNm3) (by norm_num : (0 : ℝ) < 16)]
      let m : ℝ := (n : ℝ) - 4 * (k : ℝ)
      have hm0 : 0 ≤ m := by dsimp only [m]; linarith only [hn4r]
      have hn_eq : (n : ℝ) = 4 * (k : ℝ) + m := by dsimp only [m]; ring
      have hid : 3 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) - 16 * (((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 1)) =
          2 + 4 * (k : ℝ) + 8 * (k : ℝ) * m + m + 3 * m ^ 2 := by rw [hn_eq]; ring
      have hpos : 0 ≤ 2 + 4 * (k : ℝ) + 8 * (k : ℝ) * m + m + 3 * m ^ 2 := by positivity
      linarith only [hid, hpos]
    have hθ_lo : 7 / 48 ≤ θ := by
      dsimp only [θ]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 48) (mul_pos hNm2 hNm3)]
      let fN (u : ℝ) := 48 * ((k : ℝ) - 1) * (u - (k : ℝ) - 1) - 7 * (u - 2) * (u - 3)
      have hf1 : 0 ≤ fN (4 * (k : ℝ)) := by
        dsimp only [fN]; nlinarith only [hk7r]
      have hf2 : 0 ≤ fN (5 * (k : ℝ)) := by
        dsimp only [fN]
        have hid : 48 * ((k : ℝ) - 1) * (5 * (k : ℝ) - (k : ℝ) - 1) - 7 * (5 * (k : ℝ) - 2) * (5 * (k : ℝ) - 3) =
            ((k : ℝ) - 7) * (17 * (k : ℝ) + 54) + 384 := by ring
        nlinarith only [hid, hk7r]
      have hid : (k : ℝ) * fN (n : ℝ) =
          (5 * (k : ℝ) - (n : ℝ)) * fN (4 * (k : ℝ)) + ((n : ℝ) - 4 * (k : ℝ)) * fN (5 * (k : ℝ)) +
          7 * (k : ℝ) * ((n : ℝ) - 4 * (k : ℝ)) * (5 * (k : ℝ) - (n : ℝ)) := by
        dsimp only [fN]; ring
      have h1 : 0 ≤ (5 * (k : ℝ) - (n : ℝ)) * fN (4 * (k : ℝ)) := mul_nonneg (by linarith only [hn5r]) hf1
      have h2 : 0 ≤ ((n : ℝ) - 4 * (k : ℝ)) * fN (5 * (k : ℝ)) := mul_nonneg (by linarith only [hn4r]) hf2
      have h3 : 0 ≤ 7 * (k : ℝ) * ((n : ℝ) - 4 * (k : ℝ)) * (5 * (k : ℝ) - (n : ℝ)) := by
        have ha : 0 ≤ (n : ℝ) - 4 * (k : ℝ) := by linarith only [hn4r]
        have hb : 0 ≤ 5 * (k : ℝ) - (n : ℝ) := by linarith only [hn5r]
        positivity
      nlinarith only [hid, h1, h2, h3, hk_pos]
    exact hK_ub.trans (max_le (by linarith only [hθ_hi]) (by linarith only [hθ_lo]))
  have hw_ge : 2 / 5 ≤ W.dp / W.d := by
    have h311 := prop_3_3_w W hk2 h2k 1 (by simpa using hmu_le)
    let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
    let w : ℝ := W.dp / W.d
    have hr_gt : 1 / 4 < r := by
      dsimp only [r]; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNk_pos]
      have : (n : ℝ) < 5 * (k : ℝ) := by exact_mod_cast hn_hi
      linarith
    have h54 : 1 + (5 / 4 : ℝ) * w ^ 2 ≤ 3 * w := by
      have : (5 / 4 : ℝ) * w ^ 2 ≤ (1 + r) * w ^ 2 := by nlinarith only [hr_gt, sq_nonneg w]
      dsimp only [r, w] at h311 this ⊢; linarith only [h311, this]
    have hw_nn : 0 ≤ w := div_nonneg W.dp_nonneg (le_of_lt W.d_pos)
    by_contra hlt_w; push Not at hlt_w
    have hid : 1 + (5 / 4 : ℝ) * w ^ 2 - 3 * w = (2 / 5 - w) * (5 / 2 - (5 / 4) * w) := by ring
    have hpos : 0 < (2 / 5 - w) * (5 / 2 - (5 / 4) * w) := by nlinarith only [hw_nn, hlt_w]
    dsimp only [w] at h54 hid hpos; linarith only [h54, hid, hpos]
  have hT_pos : 0 < T := by linarith only [hT_lo, hv0]
  have hTm1_pos : 0 < T - 1 := by linarith only [hT_lo, hv0]
  have hTmv_pos : 0 < T - v := by linarith only [hT_lo, hv0]
  have hLB : (T - 1) / (T - v) + κ * (W.x0 - v * ((T - 1) / (T - v))) ^ 2 / (T * (T - 1)) ≤ W.dp := by
    let Q : ℝ := (T - 1) / (T - v)
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let t : ℝ := W.mu / p
    have hp_pos : 0 < p := div_pos hk_pos hN_pos
    have ht_le1 : t ≤ 1 := (div_le_one hp_pos).mpr hmu_le
    have hQ_eq : Q = ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) := by
      dsimp only [Q, T, v]; field_simp [hk_pos.ne', hNm1_pos.ne', hTmv_pos.ne']
    have hlam_eq : lam n k = p * Q := by
      rw [hQ_eq]; dsimp only [p]; unfold lam; field_simp [hN_pos.ne', hNm1_pos.ne']
    have hlb := lemma_3_2_lb W Q
    have hqγ : (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * W.gamma = p * (W.beta - (1 - t)) := by
      have hdecomp := W.mu_decomp
      have hmu_eq : W.mu = p * t := by dsimp only [t]; field_simp [hp_pos.ne']
      dsimp only [p] at hmu_eq ⊢; linarith only [hdecomp, hmu_eq]
    have hcoeff_γ : (((n : ℝ) - 1) / (n : ℝ)) * W.gamma = (p / Q) * (W.beta - (1 - t)) := by
      have h1 : (((n : ℝ) - 1) / (n : ℝ)) * W.gamma = (1 / Q) * ((((n : ℝ) - (k : ℝ)) / (n : ℝ)) * W.gamma) := by
        rw [hQ_eq]; field_simp [hN_pos.ne', hNk_pos.ne', hNm1_pos.ne']
      rw [h1, hqγ]; ring
    have hrew : 2 * Q - W.mu * Q ^ 2 / lam n k + (((n : ℝ) - 1) / (n : ℝ)) * W.gamma * (W.x0 - Q / (k : ℝ)) ^ 2 =
        Q + (p / Q) * W.beta * (W.x0 - v * Q) ^ 2 + (1 - t) * (Q - (p / Q) * (W.x0 - v * Q) ^ 2) := by
      have hvQ : Q / (k : ℝ) = v * Q := by dsimp only [v]; ring
      have hmu_eq : W.mu = p * t := by dsimp only [t]; field_simp [hp_pos.ne']
      rw [hcoeff_γ, hlam_eq, hmu_eq, hvQ]
      have hQ_pos : 0 < Q := div_pos hTm1_pos hTmv_pos
      field_simp [hp_pos.ne', hQ_pos.ne']; ring
    rw [hrew] at hlb
    have hterm_nn : 0 ≤ (1 - t) * (Q - (p / Q) * (W.x0 - v * Q) ^ 2) := by
      have hQ_ge : 3 / 4 ≤ Q := by
        rw [hQ_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNm1_pos]
        have : 4 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * k + 1 ≤ n)
        linarith
      have hp_le : p ≤ 1 / 4 := by
        dsimp only [p]; rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 4)]
        have : 4 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hn_lo
        linarith
      have hQ_le1 : Q ≤ 1 := by
        rw [hQ_eq, div_le_one hNm1_pos]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hvQ_nn : 0 ≤ v * Q := by positivity
      have hvQ_le1 : v * Q ≤ 1 := by nlinarith only [hv0, hv7, hQ_le1]
      have hx0_le1 : W.x0 ≤ 1 := (abs_le.mp (W.abs_le_one ⟨0, by omega⟩)).2
      have hx0_pos : 0 < W.x0 := W.x0_pos
      have hdiff_sq : (W.x0 - v * Q) ^ 2 ≤ 1 := by
        have h1 : -1 ≤ W.x0 - v * Q := by linarith only [hx0_pos, hvQ_le1]
        have h2 : W.x0 - v * Q ≤ 1 := by linarith only [hx0_le1, hvQ_nn]
        nlinarith only [h1, h2]
      have hQ_pos : 0 < Q := by linarith only [hQ_ge]
      have hfrac_le : (p / Q) * (W.x0 - v * Q) ^ 2 ≤ 1 / 3 := by
        have h1 : p / Q ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hp_le, hQ_ge]
        nlinarith only [h1, hdiff_sq, sq_nonneg (W.x0 - v * Q), hp_pos, hQ_pos]
      have hbr : 0 ≤ Q - (p / Q) * (W.x0 - v * Q) ^ 2 := by linarith only [hQ_ge, hfrac_le]
      exact mul_nonneg (by linarith only [ht_le1]) hbr
    have hpb_eq : (p / Q) * W.beta = W.bhat / (T * (T - 1)) := by
      rw [hQ_eq]; dsimp only [p, T]; unfold NormWeights.bhat
      field_simp [hN_pos.ne', hNm1_pos.ne', hNk_pos.ne', hk_pos.ne', hT_pos.ne', hTm1_pos.ne']
    have hκ_step : κ * (W.x0 - v * Q) ^ 2 / (T * (T - 1)) ≤ (p / Q) * W.beta * (W.x0 - v * Q) ^ 2 := by
      rw [hpb_eq, show W.bhat / (T * (T - 1)) * (W.x0 - v * Q) ^ 2 = W.bhat * (W.x0 - v * Q) ^ 2 / (T * (T - 1)) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hbhat_gt) (sq_nonneg _)) (by positivity)
    linarith only [hlb, hterm_nn, hκ_step]
  have hUB : ∀ H : ℝ, W.x0 ≤ H → (1 - v) / (T - 1) ≤ H →
      W.dp ≤ (1 / T + v / (H * (T - 1) * (T - v))) * W.d + ((T - 1) / (T - v)) * H := by
    intro H hHx hHfl
    have hH_fl' : ((k : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) ≤ H := by
      have heq : (1 - v) / (T - 1) = ((k : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) := by
        dsimp only [T, v]; field_simp [hk_pos.ne', hNk_pos.ne', hTm1_pos.ne']
      rwa [← heq]
    have hub := lemma_3_2_ub W H hHx hH_fl'
    have hH_pos : 0 < H := lt_of_lt_of_le W.x0_pos hHx
    have hQT_eq : ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) = (T - 1) / (T - v) := by
      dsimp only [T, v]; field_simp [hk_pos.ne', hNm1_pos.ne', hTmv_pos.ne']
    have hmu_T : W.mu ≤ 1 / T := by
      dsimp only [T]; rwa [one_div_div]
    have hv_eq : (k : ℝ) / (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1) * H) = v / (H * (T - 1) * (T - v)) := by
      dsimp only [T, v]; field_simp [hk_pos.ne', hNk_pos.ne', hNm1_pos.ne', hH_pos.ne', hTm1_pos.ne', hTmv_pos.ne']
    rw [hQT_eq, hv_eq] at hub
    have hd_nn : 0 ≤ W.d := le_of_lt W.d_pos
    nlinarith only [hub, hmu_T, hd_nn]
  have hA1 := lemma_A_1 v T W.x0 W.dp W.dm W.d hv0 hv7 hT_lo hT_hi (le_of_lt W.x0_pos) hx0_ub
    W.dp_add_dm.symm W.d_pos W.dp_nonneg W.dm_nonneg hw_ge hLB hUB
  have hhc := holder_cubic W hk2 hN4 hK_le
  have h1m_le : (1 - W.x0 * W.bhat) ^ 2 ≤ (1 - κ * W.x0) ^ 2 := by
    have h1 : 0 ≤ 1 - W.x0 * W.bhat := by linarith only [(lemma_3_1 W).1]
    have hxb : κ * W.x0 < W.x0 * W.bhat := by
      rw [mul_comm κ W.x0]; exact mul_lt_mul_of_pos_left hbhat_gt W.x0_pos
    have h2 : 1 - W.x0 * W.bhat ≤ 1 - κ * W.x0 := by linarith only [hxb]
    nlinarith only [h1, h2]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv7]
  have hRHS_le : (9 / 16 : ℝ) * (1 - v) * W.d ^ 2 * (1 - W.x0 * W.bhat) ^ 2 ≤
      (9 / 16 : ℝ) * (1 - v) * W.d ^ 2 * (1 - κ * W.x0) ^ 2 :=
    mul_le_mul_of_nonneg_left h1m_le (by positivity)
  dsimp only [v, κ] at hA1 hRHS_le
  linarith only [hA1, hhc, hRHS_le]

end MMSProof

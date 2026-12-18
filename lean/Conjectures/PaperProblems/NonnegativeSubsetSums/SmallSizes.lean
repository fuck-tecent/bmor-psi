import Conjectures.PaperProblems.NonnegativeSubsetSums.IntermediateSizes

namespace MMSProof

open Finset BigOperators

/-
  ========================================================================
  SECTION 6: ALL 14 FINITE CASES (k in {3, 4, 5, 6}), MAIN INDUCTION, OMA.solution
  ========================================================================
-/

/-- Fast factorial evaluation of `Nat.choose` (avoids recursive blowup for `n ≤ 25`). -/
lemma nat_choose_eq_of_fac {n k v : ℕ} (hk : k ≤ n)
    (h : n.factorial / (k.factorial * (n - k).factorial) = v) : n.choose k = v := by
  rw [Nat.choose_eq_factorial_div_factorial hk]; exact h

/-- Shared setup for finite cases `3 ≤ k`, `4k < n < 5k`:
extracts normalized weights `W` with `0 < W.beta`, `W.mu ≤ k / n`, and `prop_2_1`. -/
lemma finite_case_setup {n k : ℕ} (hk3 : 3 ≤ k) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i)
    (hlt : (nonnegSets x k).card < (n - 1).choose (k - 1)) :
    ∃ W : NormWeights n k,
      0 < W.beta ∧ W.mu ≤ (k : ℝ) / (n : ℝ) ∧
      ∀ (g_lb : ℝ),
        (∀ y : Fin (n - k) → ℝ, 0 ≤ ∑ i, y i → g_lb ≤ ((nonnegSets y k).card : ℝ)) →
        let r : ℝ := (k : ℝ) / ((n : ℝ) - (k : ℝ))
        let ω : ℝ := r * (1 - r) / 2
        let gr : ℝ := g_lb / ((n - k - 1).choose (k - 1) : ℝ)
        (0 ≤ gr - (1 + ω) * W.beta →
          (gr - (1 + ω) * W.beta) ^ 2 ≤ ((1 + r) / 2) ^ 2 * r * (1 - W.beta) * (1 - r * W.beta)) ∧
        gr ≤ ((1 + r) / 8) * (1 + 4 * r + (8 - 9 * r) * W.beta) := by
  have hk : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkN : k < n := by omega
  have hn4k : 4 * k ≤ n := le_of_lt hn_lo
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm x
  let y : Fin n → ℝ := x ∘ σ
  have hy_sum : 0 ≤ ∑ i : Fin n, y i := by
    have : ∑ i : Fin n, y i = ∑ i : Fin n, x i := Equiv.sum_comp σ x; linarith
  have hy_max : ∀ i : Fin n, y i ≤ y ⟨0, by omega⟩ := fun i => hσ_anti (Nat.zero_le i.val)
  have hcard_eq : (nonnegSets y k).card = (nonnegSets x k).card := nonnegSets_card_comp_equiv x σ
  rw [← hcard_eq] at hlt
  obtain ⟨W, hW_neg⟩ := exists_normWeights hk hkN y hy_sum hy_max
  have hN_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hkN)
  have hC1_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  let i0 : Fin n := ⟨0, by omega⟩
  let P := (kSets n k).filter (fun S => 0 < ssum W.x S)
  let B1 := (kSets n k).filter (fun S => i0 ∈ S ∧ ssum W.x S < 0)
  let P0 := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 < ssum W.x S)
  let P0' := (kSets n k).filter (fun S => i0 ∉ S ∧ 0 ≤ ssum W.x S)
  let P1 := (kSets n k).filter (fun S => i0 ∈ S ∧ 0 < ssum W.x S)
  have hP0_eq : P0' = P0 := by
    ext S; simp only [P0', P0, Finset.mem_filter]
    exact ⟨fun ⟨hS, hi, hle⟩ => ⟨hS, hi, lt_of_le_of_ne hle (W.hnonzero S hS).symm⟩,
           fun ⟨hS, hi, hlt'⟩ => ⟨hS, hi, le_of_lt hlt'⟩⟩
  have hP_lt : P.card < (n - 1).choose (k - 1) := by
    have hle : P.card ≤ (nonnegSets y k).card := by
      refine Finset.card_le_card (fun S hS => ?_)
      have hS' := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hS'.1, hW_neg.2.2 S hS'.1 hS'.2⟩
    exact lt_of_le_of_lt hle hlt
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
      rw [← Finset.card_union_of_disjoint hd, hu, card_kSets_mem hk (le_of_lt hkN) i0]
    omega
  have hB1_pos : 0 < B1.card := by omega
  have hP0'_le_B1 : P0'.card ≤ B1.card := by rw [hP0_eq]; omega
  have hbeta_pos : 0 < W.beta := div_pos (by exact_mod_cast hB1_pos) hC1_pos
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
  refine ⟨W, hbeta_pos, hmu_le, ?_⟩
  intro g_lb hg
  exact prop_2_1 hk2 hn4k W.x (le_of_eq W.hsum.symm) W.hmax g_lb hg hB1_pos hP0'_le_B1

/-- Integer ceiling lower bound on `g(3k + 1, k)` from `lemma_2_2_strong`. -/
lemma g_3k1_ge_of_strong {k g_min : ℕ} (hk2 : 2 ≤ k)
    (hceil : 4 * (2 * k - 1) * (g_min - 1) < (7 * k - 2) * (3 * k - 2).choose k)
    (y : Fin (4 * k + 1 - k) → ℝ) (hy : 0 ≤ ∑ i, y i) :
    (g_min : ℝ) ≤ ((nonnegSets y k).card : ℝ) := by
  have heq : 4 * k + 1 - k = 3 * k + 1 := by omega
  let e : Fin (3 * k + 1) ≃ Fin (4 * k + 1 - k) := finCongr heq.symm
  let y' : Fin (3 * k + 1) → ℝ := y ∘ e
  have hy' : 0 ≤ ∑ i : Fin (3 * k + 1), y' i := by
    have : ∑ i : Fin (3 * k + 1), y' i = ∑ i : Fin (4 * k + 1 - k), y i := Equiv.sum_comp e y
    linarith
  have h22 := lemma_2_2_strong hk2 y' hy'
  have hcard_eq : (nonnegSets y' k).card = (nonnegSets y k).card := by
    refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
    · intro S hS; rw [nonnegSets, Finset.mem_filter] at hS ⊢
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hS.1).2]⟩,
        by unfold ssum; rw [Finset.sum_map]; exact hS.2⟩
    · intro S₁ _ S₂ _ heq'; ext a
      have hmem : e a ∈ S₁.map e.toEmbedding ↔ e a ∈ S₂.map e.toEmbedding := by rw [heq']
      simpa [Finset.mem_map] using hmem
    · intro T hT; rw [nonnegSets, Finset.mem_filter] at hT
      refine ⟨T.map e.symm.toEmbedding, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT.1).2]⟩,
          by unfold ssum at hT ⊢; rw [Finset.sum_map]; simpa [y'] using hT.2⟩, by ext a; simp⟩
  rw [← hcard_eq]
  have hnat : g_min ≤ (nonnegSets y' k).card := by
    by_contra hlt; push Not at hlt
    have h1 : (nonnegSets y' k).card ≤ g_min - 1 := by omega
    have h2 : 4 * (2 * k - 1) * (nonnegSets y' k).card ≤ 4 * (2 * k - 1) * (g_min - 1) :=
      Nat.mul_le_mul_left _ h1
    omega
  exact_mod_cast hnat

/-- Finite cases `k ∈ {3, 4}`, `4k < n < 5k`: `(3,13), (3,14), (4,17), (4,18), (4,19)`. -/
lemma mms_small_k34 {n k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hn_lo : 4 * k < n) (hn_hi : n < 5 * k)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, _hbeta_pos, hmu_le, hp21⟩ := finite_case_setup hk3 hn_lo hn_hi x hsum hlt
  have hx0_bhat := (lemma_3_1 W).1
  have hK_raw := (lemma_3_4 W (by omega : 4 ≤ n)).1
  have hcases : (k = 3 ∧ n = 13) ∨ (k = 3 ∧ n = 14) ∨ (k = 4 ∧ n = 17) ∨ (k = 4 ∧ n = 18) ∨ (k = 4 ∧ n = 19) := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (3, 13): `g(10,3) ≥ 34`, `bhat ≥ 16904/6201`, `x0 ∈ [5/18, 6201/16904]`, `h = 2`!
    have hch1 : (3 * 3 - 2).choose 3 = 35 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (13 - 3 - 1).choose (3 - 1) = 36 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (34 : ℝ) (g_3k1_ge_of_strong (k := 3) (g_min := 34) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (16904 / 6201 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 13 3 (fun S => (ssum W.x S) ^ 4) / (lam 13 3 * W.d ^ 2) ≤ 28 / 55 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (5 / 18 : ℝ) ≤ W.x0 := by
      have h1 : lam 13 3 ≤ (3 : ℝ) * W.x0 * W.mu := W.x0_ge_lam_div_k_mu
      have hlam : lam 13 3 = 5 / 26 := by unfold lam; norm_num
      have hx0_pos : 0 < W.x0 := W.x0_pos
      have h2 : (3 : ℝ) * W.x0 * W.mu ≤ (3 : ℝ) * W.x0 * ((3 : ℝ) / (13 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa using hmu_le) (by positivity)
      linarith only [h1, hlam, h2]
    have hx_hi : W.x0 ≤ 6201 / 16904 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (16904 / 6201) (28 / 55) 2 (5 / 18) (6201 / 16904)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) hx_lo hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (3, 14): Prop 2.1 quadratic gives `beta ≥ 489/1000`, `bhat ≥ 2119/1000`, split `[341/1000, 2/5]` & `[2/5, 1000/2119]`!
    have hC_pos : (0 : ℝ) < ((14 - 3 - 1).choose (3 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hq := (hp21 ((41 / 54 : ℝ) * ((14 - 3 - 1).choose (3 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).1
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hq
    have hbeta : (489 / 1000 : ℝ) ≤ W.beta := by
      by_contra hlt_b; push Not at hlt_b
      have hpos_arg : 0 ≤ (41 / 54 : ℝ) -
          (1 + ((3 : ℝ) / ((14 : ℝ) - (3 : ℝ))) * (1 - (3 : ℝ) / ((14 : ℝ) - (3 : ℝ))) / 2) * W.beta := by
        norm_num; linarith
      have hq' := hq hpos_arg
      norm_num at hq'
      let dt : ℝ := 489 / 1000 - W.beta
      have hdt : 0 < dt := by dsimp only [dt]; linarith only [hlt_b]
      have hbw : W.beta = 489 / 1000 - dt := by dsimp only [dt]; ring
      rw [hbw] at hq'
      nlinarith only [hq', hdt, sq_nonneg dt]
    have hb : (2119 / 1000 : ℝ) ≤ W.bhat := by unfold NormWeights.bhat; norm_num; linarith
    have hK : avgK 14 3 (fun S => (ssum W.x S) ^ 4) / (lam 14 3 * W.d ^ 2) ≤ 6 / 11 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (341 / 1000 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (6 / 11) (341 / 1000) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 1000 / 2119 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    rcases le_or_gt W.x0 (2 / 5) with hle | hgt
    · exact concave_A1_contradiction W (by omega) (by omega) 1 (2119 / 1000) (6 / 11) (3 / 2) (341 / 1000) (2 / 5)
        (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hle (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact concave_A1_contradiction W (by omega) (by omega) 1 (2119 / 1000) (6 / 11) 2 (2 / 5) (1000 / 2119)
        (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hgt) hx_hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  · -- (4, 17): `g(13,4) ≥ 195`, `bhat ≥ 7759/3179`, `x0 ∈ [7/25, 3179/7759]`, `h = 2`!
    have hch1 : (3 * 4 - 2).choose 4 = 210 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (17 - 4 - 1).choose (4 - 1) = 220 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (195 : ℝ) (g_3k1_ge_of_strong (k := 4) (g_min := 195) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (7759 / 3179 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 17 4 (fun S => (ssum W.x S) ^ 4) / (lam 17 4 * W.d ^ 2) ≤ 18 / 35 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (7 / 25 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (18 / 35) (7 / 25) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 3179 / 7759 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (7759 / 3179) (18 / 35) 2 (7 / 25) (3179 / 7759)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (4, 18): `bhat ≥ 74647/36936`, `K ≤ 41/80`, `x0 ∈ [37/100, 36936/74647]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((18 - 4 - 1).choose (4 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((18 - 4 - 1).choose (4 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (74647 / 36936 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 18 4 (fun S => (ssum W.x S) ^ 4) / (lam 18 4 * W.d ^ 2) ≤ 41 / 80 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (37 / 100 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (41 / 80) (37 / 100) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 36936 / 74647 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (74647 / 36936) (41 / 80) 2 (37 / 100) (36936 / 74647)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (4, 19): `bhat ≥ 2333/1064`, `K ≤ 73/136`, `x0 ∈ [41/100, 1064/2333]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((19 - 4 - 1).choose (4 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((19 - 4 - 1).choose (4 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (2333 / 1064 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 19 4 (fun S => (ssum W.x S) ^ 4) / (lam 19 4 * W.d ^ 2) ≤ 73 / 136 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (41 / 100 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (73 / 136) (41 / 100) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 1064 / 2333 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (2333 / 1064) (73 / 136) 2 (41 / 100) (1064 / 2333)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Finite cases `k = 5`, `20 < n < 25`: `(5,21), (5,22), (5,23), (5,24)`. -/
lemma mms_small_k5 {n : ℕ} (hn_lo : 20 < n) (hn_hi : n < 25)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose 4 ≤ (nonnegSets x 5).card := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, _hbeta_pos, hmu_le, hp21⟩ := finite_case_setup (k := 5) (by omega) (by omega) (by omega) x hsum hlt
  have hx0_bhat := (lemma_3_1 W).1
  have hK_raw := (lemma_3_4 W (by omega : 4 ≤ n)).1
  have hcases : n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- (5, 21): `g(16,5) ≥ 1180`, `bhat ≥ 1107760/475839`, `K ≤ 10/19`, `x0 ∈ [59/200, 475839/1107760]`, `h = 2`!
    have hch1 : (3 * 5 - 2).choose 5 = 1287 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (21 - 5 - 1).choose (5 - 1) = 1365 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (1180 : ℝ) (g_3k1_ge_of_strong (k := 5) (g_min := 1180) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (1107760 / 475839 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 21 5 (fun S => (ssum W.x S) ^ 4) / (lam 21 5 * W.d ^ 2) ≤ 10 / 19 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (59 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (10 / 19) (59 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 475839 / 1107760 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (1107760 / 475839) (10 / 19) 2 (59 / 200) (475839 / 1107760)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (5, 22): `bhat ≥ 12709/6435`, `K ≤ 48/95`, `x0 ∈ [19/50, 6435/12709]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((22 - 5 - 1).choose (5 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((22 - 5 - 1).choose (5 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (12709 / 6435 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 22 5 (fun S => (ssum W.x S) ^ 4) / (lam 22 5 * W.d ^ 2) ≤ 48 / 95 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (19 / 50 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (48 / 95) (19 / 50) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 6435 / 12709 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (12709 / 6435) (48 / 95) 2 (19 / 50) (6435 / 12709)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (5, 23): `bhat ≥ 2188/1035`, `K ≤ 18/35`, `x0 ∈ [83/200, 1035/2188]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((23 - 5 - 1).choose (5 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((23 - 5 - 1).choose (5 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (2188 / 1035 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 23 5 (fun S => (ssum W.x S) ^ 4) / (lam 23 5 * W.d ^ 2) ≤ 18 / 35 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (83 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (18 / 35) (83 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 1035 / 2188 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (2188 / 1035) (18 / 35) 2 (83 / 200) (1035 / 2188)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (5, 24): `bhat ≥ 195109/86670`, `K ≤ 41/77`, `x0 ∈ [11/25, 86670/195109]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((24 - 5 - 1).choose (5 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((24 - 5 - 1).choose (5 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (195109 / 86670 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 24 5 (fun S => (ssum W.x S) ^ 4) / (lam 24 5 * W.d ^ 2) ≤ 41 / 77 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (11 / 25 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (41 / 77) (11 / 25) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 86670 / 195109 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (195109 / 86670) (41 / 77) 2 (11 / 25) (86670 / 195109)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Finite cases `k = 6`, `24 < n < 30`: `(6,25), (6,26), (6,27), (6,28), (6,29)`. -/
lemma mms_small_k6 {n : ℕ} (hn_lo : 24 < n) (hn_hi : n < 30)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, x i) :
    (n - 1).choose 5 ≤ (nonnegSets x 6).card := by
  by_contra hlt; push Not at hlt
  obtain ⟨W, _hbeta_pos, hmu_le, hp21⟩ := finite_case_setup (k := 6) (by omega) (by omega) (by omega) x hsum hlt
  have hx0_bhat := (lemma_3_1 W).1
  have hK_raw := (lemma_3_4 W (by omega : 4 ≤ n)).1
  have hcases : n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- (6, 25): `g(19,6) ≥ 7280`, `bhat ≥ 84386/37485`, `K ≤ 135/253`, `x0 ∈ [61/200, 37485/84386]`, `h = 2`!
    have hch1 : (3 * 6 - 2).choose 6 = 8008 := nat_choose_eq_of_fac (by omega) (by decide)
    have hch2 : (25 - 6 - 1).choose (6 - 1) = 8568 := nat_choose_eq_of_fac (by omega) (by decide)
    have hlin := (hp21 (7280 : ℝ) (g_3k1_ge_of_strong (k := 6) (g_min := 7280) (by omega) (by rw [hch1]; decide))).2
    rw [hch2] at hlin
    have hb : (84386 / 37485 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 25 6 (fun S => (ssum W.x S) ^ 4) / (lam 25 6 * W.d ^ 2) ≤ 135 / 253 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (61 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (135 / 253) (61 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 37485 / 84386 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (84386 / 37485) (135 / 253) 2 (61 / 200) (37485 / 84386)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 26): `bhat ≥ 108475/55809`, `K ≤ 95/184`, `x0 ∈ [37/100, 55809/108475]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((26 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((26 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (108475 / 55809 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 26 6 (fun S => (ssum W.x S) ^ 4) / (lam 26 6 * W.d ^ 2) ≤ 95 / 184 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (37 / 100 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (95 / 184) (37 / 100) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 55809 / 108475 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (108475 / 55809) (95 / 184) 2 (37 / 100) (55809 / 108475)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 27): `bhat ≥ 57083/27702`, `K ≤ 1/2`, `x0 ∈ [21/50, 27702/57083]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((27 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((27 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (57083 / 27702 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 27 6 (fun S => (ssum W.x S) ^ 4) / (lam 27 6 * W.d ^ 2) ≤ 1 / 2 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (21 / 50 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (1 / 2) (21 / 50) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 27702 / 57083 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (57083 / 27702) (1 / 2) 2 (21 / 50) (27702 / 57083)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 28): `bhat ≥ 5575/2562`, `K ≤ 67/130`, `x0 ∈ [87/200, 2562/5575]`, `h = 2`!
    have hC_pos : (0 : ℝ) < ((28 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((28 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (5575 / 2562 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 28 6 (fun S => (ssum W.x S) ^ 4) / (lam 28 6 * W.d ^ 2) ≤ 67 / 130 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (87 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (67 / 130) (87 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 2562 / 5575 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    exact concave_A1_contradiction W (by omega) (by omega) 1 (5575 / 2562) (67 / 130) 2 (87 / 200) (2562 / 5575)
      (by norm_num) (by simpa using hmu_le) hb hK (by norm_num) (by norm_num) (le_of_lt hx_lo) hx_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · -- (6, 29): closed purely by `91/200 < x0 ≤ 30537/69937`!
    have hC_pos : (0 : ℝ) < ((29 - 6 - 1).choose (6 - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hlin := (hp21 ((41 / 54 : ℝ) * ((29 - 6 - 1).choose (6 - 1) : ℝ))
      (fun y hy => le_of_lt (prop_2_3 (by omega) (by omega) (by omega) y hy))).2
    rw [mul_div_cancel_right₀ _ hC_pos.ne'] at hlin
    have hb : (69937 / 30537 : ℝ) ≤ W.bhat := by
      unfold NormWeights.bhat; norm_num at hlin ⊢; linarith
    have hK : avgK 29 6 (fun S => (ssum W.x S) ^ 4) / (lam 29 6 * W.d ^ 2) ≤ 62 / 117 := by
      norm_num at hK_raw; exact hK_raw
    have hx_lo : (91 / 200 : ℝ) < W.x0 := x0_gt_of_w_contradiction W (by omega) (by omega) (by omega)
      1 (62 / 117) (91 / 200) (by norm_num) (by simpa using hmu_le) hK (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, Or.inr (by norm_num)⟩
    have hx_hi : W.x0 ≤ 30537 / 69937 := by nlinarith only [hx0_bhat, hb, W.x0_pos]
    linarith only [hx_lo, hx_hi]

/-- Main theorem: Manickam-Miklos-Singhi conjecture for all `k ≥ 1`, `n ≥ 4k`, and `0 ≤ ∑ x`. -/
lemma mms_all : ∀ (n k : ℕ), 1 ≤ k → 4 * k ≤ n →
    ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → (n - 1).choose (k - 1) ≤ (nonnegSets x k).card := by
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  intro k hk hn x hx
  by_cases hk1 : k = 1
  · subst hk1; exact mms_k1 (by omega) x hx
  by_cases hk2 : k = 2
  · subst hk2; exact mms_k2 (by omega) x hx
  by_cases hn4 : n = 4 * k
  · exact mms_of_dvd hk (by omega) ⟨4, by omega⟩ x hx
  by_cases hn5 : 5 * k ≤ n
  · exact mms_step_sub hk (by omega) (fun y hy => ih (n - k) (by omega) k hk (by omega) y hy) x hx
  by_cases hk7 : 7 ≤ k
  · exact prop_3_5 hk7 (by omega) (by omega) x hx
  by_cases hk4 : k ≤ 4
  · exact mms_small_k34 (by omega) hk4 (by omega) (by omega) x hx
  by_cases hk5 : k = 5
  · subst hk5; exact mms_small_k5 (by omega) (by omega) x hx
  · have hk6 : k = 6 := by omega
    subst hk6; exact mms_small_k6 (by omega) (by omega) x hx

end MMSProof

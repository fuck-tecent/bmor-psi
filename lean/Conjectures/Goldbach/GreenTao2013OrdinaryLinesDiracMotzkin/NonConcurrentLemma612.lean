import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.NonConcurrentLemma611

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-! ### Green-Tao Lemma 6.12 (split into clean helper lemmas) -/

set_option maxRecDepth 8000 in
/-- Helper for Fact 1 of Lemma 6.12: if `lk` passes through `A = meet li lj`,
    then fewer than `δ * n^2` pairs in `Xi × Xj` have `join` meeting `P ∩ lk \ {A}`. -/
private lemma lemma_6_12_fact1 {P : Finset RP2} {li lj lk q1 q2 : RP2}
    {Xi Xj : Finset RP2} {Γk : Finset (RP2 × RP2)} {m : ℕ} {ε' : ℝ}
    (hε' : 0 < ε') (hm_pos : 0 < m)
    (hij : li ≠ lj) (hkj : lk ≠ lj) (hki : lk ≠ li) (hconc : incident (meet li lj) lk)
    (hXi_grid : IsMultiGrid P.card li q1 q2 Xi)
    (hXi_le_n : Xi.card ≤ P.card) (hXj_le_n : Xj.card ≤ P.card)
    (hXi_mem : ∀ x ∈ Xi, x ∈ P ∧ incident x li ∧ x ≠ meet li lj)
    (hXj_mem : ∀ x ∈ Xj, x ∈ P ∧ incident x lj ∧ x ≠ meet li lj)
    (hΓk_sub : Γk ⊆ Xi ×ˢ Xj)
    (hΓk_hit : ∀ p ∈ Γk, ∃ xk ∈ P, incident xk lk ∧ incident xk (join p.1 p.2) ∧ xk ≠ meet li lj)
    (hm_n : (m : ℝ) ^ 10000 ≤ (P.card : ℝ))
    (hε'_n : ε'⁻¹ ^ 1000 ≤ (P.card : ℝ))
    (hn_big : (2 : ℝ) ^ 20000 ≤ (P.card : ℝ)) :
    (Γk.card : ℝ) < (ε' / 1000 * ε' ^ 2 / (m : ℝ)) * (P.card : ℝ) ^ 2 := by
  set n := P.card
  set δ : ℝ := ε' / 1000 * ε' ^ 2 / (m : ℝ)
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 20000).trans hn_big
  have hn_pos : 0 < n := by exact_mod_cast (by linarith only [hn1] : (0 : ℝ) < n)
  have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_big
  have h2_10 : ((2 : ℝ) ^ 10) ^ 1000 ≤ (n : ℝ) := by rw [← pow_mul]; exact h2k
  have hm_1000 : (m : ℝ) ^ 1000 ≤ (n : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    exact (pow_le_pow_right₀ hm1 (by omega : 1000 ≤ 10000)).trans hm_n
  have hδ_pos : 0 < δ := by positivity
  have hδ_inv : δ⁻¹ = 1000 * (m : ℝ) * ε'⁻¹ ^ 3 := by
    dsimp only [δ]; field_simp [ne_of_gt hε', ne_of_gt hm_posR]
  have hδ_n1 : (1024 * (δ / 2)⁻¹ ^ 11) ^ 10 ≤ (n : ℝ) := by
    have hinv2 : (δ / 2)⁻¹ = 2000 * (m : ℝ) * ε'⁻¹ ^ 3 := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, hδ_inv]; ring
    rw [hinv2]
    have h2000 : (2000 : ℝ) ≤ ((2 : ℝ) ^ 10) ^ 2 := by norm_num
    have hbase : 1024 * (2000 * (m : ℝ) * ε'⁻¹ ^ 3) ^ 11 ≤
        ((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ 2 * (m : ℝ) ^ 1 * ε'⁻¹ ^ 3) ^ 11 := by
      rw [show (1024 : ℝ) = ((2 : ℝ) ^ 10) ^ 1 by norm_num, pow_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith only [h2000, show (0 : ℝ) ≤ (m : ℝ) * ε'⁻¹ ^ 3 by positivity]) 11
    have hpow := pow_le_pow_left₀ (by positivity) hbase 10
    have hr : (((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ 2 * (m : ℝ) ^ 1 * ε'⁻¹ ^ 3) ^ 11) ^ 10 =
        ((2 : ℝ) ^ 10) ^ 230 * (m : ℝ) ^ 110 * ε'⁻¹ ^ 330 := by
      rw [pow_mul_pow_mul_pow]
      have h1 : ((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ (2 * 11) * (m : ℝ) ^ (1 * 11) * ε'⁻¹ ^ (3 * 11)) =
          ((2 : ℝ) ^ 10) ^ 23 * (m : ℝ) ^ 11 * ε'⁻¹ ^ 33 := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add]
      rw [h1, pow_mul_pow_mul_pow]
    rw [hr] at hpow
    exact hpow.trans (mul_pow_le_of_le_pow (by positivity) (by positivity) (by positivity)
      hn1 (by omega : 0 < 1000) h2_10 hm_1000 hε'_n (pa := 230) (pb := 110) (pc := 330) (by omega))
  have hδ_n2 : 4 ≤ δ * (n : ℝ) := by
    have h1 : 4 * δ⁻¹ ≤ (n : ℝ) := by
      rw [hδ_inv]
      have h4000 : (4000 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      have h2_12 : ((2 : ℝ) ^ 12) ^ 1000 ≤ (n : ℝ) := by
        rw [← pow_mul]; exact (pow_le_pow_right₀ (by norm_num) (by omega : 12000 ≤ 20000)).trans hn_big
      have h3 := mul_pow_le_of_le_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 12) (by positivity) (by positivity)
        hn1 (by omega : 0 < 1000) h2_12 hm_1000 hε'_n (pa := 1) (pb := 1) (pc := 3) (by omega)
      have h4 : 4 * (1000 * (m : ℝ) * ε'⁻¹ ^ 3) ≤ ((2 : ℝ) ^ 12) ^ 1 * (m : ℝ) ^ 1 * ε'⁻¹ ^ 3 := by
        nlinarith only [h4000, show (0 : ℝ) ≤ (m : ℝ) * ε'⁻¹ ^ 3 by positivity]
      exact h4.trans h3
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
    rwa [← mul_assoc, mul_comm δ 4, mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ_pos), mul_one] at h2
  have hδ_n3 : (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 < ((1 / 16 : ℝ) * δ ^ 2 * (n : ℝ)) ^ 210 := by
    suffices h42 : (1120 * δ⁻¹ ^ 2) ^ 42 < (n : ℝ) by
      have h210 : ((1120 * δ⁻¹ ^ 2) ^ 42) ^ 5 < (n : ℝ) ^ 5 :=
        pow_lt_pow_left₀ h42 (by positivity) (by omega)
      rw [← pow_mul] at h210
      have hmul := mul_lt_mul_of_pos_right h210
        (by positivity : (0 : ℝ) < ((1 / 16 : ℝ) * δ ^ 2) ^ 210 * (n : ℝ) ^ 205)
      have hL : (1120 * δ⁻¹ ^ 2) ^ 210 * (((1 / 16 : ℝ) * δ ^ 2) ^ 210 * (n : ℝ) ^ 205) =
          (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 := by
        have : (1120 * δ⁻¹ ^ 2) * ((1 / 16 : ℝ) * δ ^ 2) = 70 := by field_simp [ne_of_gt hδ_pos]; norm_num
        rw [← mul_assoc, ← mul_pow, this]
      have hR : (n : ℝ) ^ 5 * (((1 / 16 : ℝ) * δ ^ 2) ^ 210 * (n : ℝ) ^ 205) =
          ((1 / 16 : ℝ) * δ ^ 2 * (n : ℝ)) ^ 210 := by
        rw [← mul_assoc, mul_comm ((n : ℝ) ^ 5), mul_assoc, ← pow_add, ← mul_pow]
      rwa [hL, hR] at hmul
    have hstep : ∀ c : ℝ, 0 ≤ c → c ^ 1000 ≤ (n : ℝ) → (1120 : ℝ) * 1000 ^ 2 < c ^ 4 →
        (1120 * δ⁻¹ ^ 2) ^ 42 < (n : ℝ) := by
      intro c hc hc_n h1
      have hbase : 1120 * δ⁻¹ ^ 2 < c ^ 4 * (m : ℝ) ^ 2 * ε'⁻¹ ^ 6 := by
        rw [hδ_inv]
        have h2 : 1120 * (1000 * (m : ℝ) * ε'⁻¹ ^ 3) ^ 2 = (1120 * 1000 ^ 2) * ((m : ℝ) ^ 2 * ε'⁻¹ ^ 6) := by ring
        have hpos : (0 : ℝ) < (m : ℝ) ^ 2 * ε'⁻¹ ^ 6 := by positivity
        rw [h2]; have h := mul_lt_mul_of_pos_right h1 hpos; linarith only [h]
      have h42_lt : (1120 * δ⁻¹ ^ 2) ^ 42 < c ^ (4 * 42) * (m : ℝ) ^ (2 * 42) * ε'⁻¹ ^ (6 * 42) := by
        have := pow_lt_pow_left₀ hbase (by positivity) (by omega : 42 ≠ 0)
        rwa [pow_mul_pow_mul_pow] at this
      have hle_n := mul_pow_le_of_le_pow hc (by positivity) (by positivity)
        hn1 (by omega : 0 < 1000) hc_n hm_1000 hε'_n (pa := 4 * 42) (pb := 2 * 42) (pc := 6 * 42) (by omega)
      exact lt_of_lt_of_le h42_lt hle_n
    exact hstep ((2 : ℝ) ^ 10) (by positivity) h2_10 (by norm_num)
  exact concurrent_triple_pair_bound hn_pos hij hkj.symm hki hconc hδ_pos hXi_grid
    hXi_le_n hXj_le_n ((Finset.card_erase_le).trans (Finset.card_filter_le _ _))
    (fun x hx => ⟨(hXi_mem x hx).2.1, (hXi_mem x hx).2.2⟩)
    (fun x hx => ⟨(hXj_mem x hx).2.1, (hXj_mem x hx).2.2⟩)
    (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2, Finset.ne_of_mem_erase hx⟩)
    hΓk_sub
    (fun p hp => by
      obtain ⟨xk, hxkP, hxk_lk, hxk_j, hxkA⟩ := hΓk_hit p hp
      exact ⟨xk, Finset.mem_erase.mpr ⟨hxkA, Finset.mem_filter.mpr ⟨hxkP, hxk_lk⟩⟩, hxk_j⟩)
    hδ_n1 hδ_n2 hδ_n3

set_option maxRecDepth 8000 in
/-- Helper for Fact 2 of Lemma 6.12: if `lk` does not pass through `A = meet li lj` and `δ * n^2 ≤ |Γk|`,
    then the multi-grids on `li` and `lj` must have reference pairs `{A, C}` and `{A, B}`. -/
private lemma lemma_6_12_fact2 {P : Finset RP2} {li lj lk q1 q2 r1 r2 : RP2}
    {Xi Xj : Finset RP2} {Γk : Finset (RP2 × RP2)} {m : ℕ} {ε' : ℝ}
    (hε' : 0 < ε') (hm_pos : 0 < m)
    (hij : li ≠ lj) (hkj : lk ≠ lj) (hki : lk ≠ li) (hnc_k : ¬ incident (meet li lj) lk)
    (hXi_grid : IsMultiGrid P.card li q1 q2 Xi) (hXj_grid : IsMultiGrid P.card lj r1 r2 Xj)
    (hXi_le_n : Xi.card ≤ P.card) (hXj_le_n : Xj.card ≤ P.card)
    (hXi_mem : ∀ x ∈ Xi, x ∈ P ∧ incident x li ∧ x ≠ meet li lj)
    (hXj_mem : ∀ x ∈ Xj, x ∈ P ∧ incident x lj ∧ x ≠ meet li lj)
    (hΓk_sub : Γk ⊆ Xi ×ˢ Xj)
    (hΓk_hit : ∀ p ∈ Γk, ∃ xk ∈ P, incident xk lk ∧ incident xk (join p.1 p.2) ∧
      xk ≠ meet lj lk ∧ xk ≠ meet lk li)
    (hge : (ε' / 1000 * ε' ^ 2 / (m : ℝ)) * (P.card : ℝ) ^ 2 ≤ Γk.card)
    (hm_n : (m : ℝ) ^ 10000 ≤ (P.card : ℝ))
    (hε'_n : ε'⁻¹ ^ 1000 ≤ (P.card : ℝ))
    (hn_big : (2 : ℝ) ^ 20000 ≤ (P.card : ℝ)) :
    ((q1 = meet li lj ∧ q2 = meet lk li) ∨ (q1 = meet lk li ∧ q2 = meet li lj)) ∧
    ((r1 = meet li lj ∧ r2 = meet lj lk) ∨ (r1 = meet lj lk ∧ r2 = meet li lj)) := by
  set n := P.card
  set A := meet li lj
  set δ : ℝ := ε' / 1000 * ε' ^ 2 / (m : ℝ)
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 20000).trans hn_big
  have hn_pos : 0 < n := by exact_mod_cast (by linarith only [hn1] : (0 : ℝ) < n)
  have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_big
  have h2_10 : ((2 : ℝ) ^ 10) ^ 1000 ≤ (n : ℝ) := by rw [← pow_mul]; exact h2k
  have hm_1000 : (m : ℝ) ^ 1000 ≤ (n : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    exact (pow_le_pow_right₀ hm1 (by omega : 1000 ≤ 10000)).trans hm_n
  have hδ_pos : 0 < δ := by positivity
  have hδ_inv : δ⁻¹ = 1000 * (m : ℝ) * ε'⁻¹ ^ 3 := by
    dsimp only [δ]; field_simp [ne_of_gt hε', ne_of_gt hm_posR]
  let Xi0 := Xi.erase (meet lk li)
  let Xj0 := Xj.erase (meet lj lk)
  let Xk0 := ((linePoints P lk).erase (meet lj lk)).erase (meet lk li)
  let Γ0 := Γk.filter (fun p => p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)
  have hΓ0_card : (δ / 2) * (n : ℝ) ^ 2 ≤ Γ0.card := by
    have hbad : (Γk.filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk))).card ≤ 2 * n := by
      have hsub : Γk.filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)) ⊆
          ({meet lk li} ×ˢ Xj) ∪ (Xi ×ˢ {meet lj lk}) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpΓ, hnot⟩
        have hp_prod := Finset.mem_product.mp (hΓk_sub hpΓ)
        by_cases h1 : p.1 = meet lk li
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨by simp [h1], hp_prod.2⟩)
        · have h2 : p.2 = meet lj lk := by by_contra h2; exact hnot ⟨h1, h2⟩
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hp_prod.1, by simp [h2]⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one] at hle; omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := Γk) (fun p => p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)
    have hsplitR : (Γ0.card : ℝ) + ((Γk.filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk))).card : ℝ) = Γk.card := by
      exact_mod_cast hsplit
    have hbadR : ((Γk.filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk))).card : ℝ) ≤ 2 * n := by exact_mod_cast hbad
    have h4δ : 4 * δ⁻¹ ≤ (n : ℝ) := by
      rw [hδ_inv]
      have h4000 : (4000 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      have h2_12 : ((2 : ℝ) ^ 12) ^ 1000 ≤ (n : ℝ) := by
        rw [← pow_mul]; exact (pow_le_pow_right₀ (by norm_num) (by omega : 12000 ≤ 20000)).trans hn_big
      have h3 := mul_pow_le_of_le_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 12) (by positivity) (by positivity)
        hn1 (by omega : 0 < 1000) h2_12 hm_1000 hε'_n (pa := 1) (pb := 1) (pc := 3) (by omega)
      have h4 : 4 * (1000 * (m : ℝ) * ε'⁻¹ ^ 3) ≤ ((2 : ℝ) ^ 12) ^ 1 * (m : ℝ) ^ 1 * ε'⁻¹ ^ 3 := by
        nlinarith only [h4000, show (0 : ℝ) ≤ (m : ℝ) * ε'⁻¹ ^ 3 by positivity]
      exact h4.trans h3
    have h2n : 2 * (n : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left h4δ (le_of_lt hδ_pos)
      rw [← mul_assoc, mul_comm δ 4, mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ_pos), mul_one] at h1
      nlinarith only [h1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    linarith only [hge, hsplitR, hbadR, h2n]
  have hδ_n : (1024 * ((δ / 2) / 4)⁻¹ ^ 11) ^ 10 ≤ (n : ℝ) := by
    have hinv8 : ((δ / 2) / 4)⁻¹ = 8000 * (m : ℝ) * ε'⁻¹ ^ 3 := by
      rw [div_div, div_eq_mul_inv, mul_inv, inv_inv, hδ_inv]; ring
    rw [hinv8]
    have h8000 : (8000 : ℝ) ≤ ((2 : ℝ) ^ 10) ^ 2 := by norm_num
    have hbase : 1024 * (8000 * (m : ℝ) * ε'⁻¹ ^ 3) ^ 11 ≤
        ((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ 2 * (m : ℝ) ^ 1 * ε'⁻¹ ^ 3) ^ 11 := by
      rw [show (1024 : ℝ) = ((2 : ℝ) ^ 10) ^ 1 by norm_num, pow_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith only [h8000, show (0 : ℝ) ≤ (m : ℝ) * ε'⁻¹ ^ 3 by positivity]) 11
    have hpow := pow_le_pow_left₀ (by positivity) hbase 10
    have hr : (((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ 2 * (m : ℝ) ^ 1 * ε'⁻¹ ^ 3) ^ 11) ^ 10 =
        ((2 : ℝ) ^ 10) ^ 230 * (m : ℝ) ^ 110 * ε'⁻¹ ^ 330 := by
      rw [pow_mul_pow_mul_pow]
      have h1 : ((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ (2 * 11) * (m : ℝ) ^ (1 * 11) * ε'⁻¹ ^ (3 * 11)) =
          ((2 : ℝ) ^ 10) ^ 23 * (m : ℝ) ^ 11 * ε'⁻¹ ^ 33 := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add]
      rw [h1, pow_mul_pow_mul_pow]
    rw [hr] at hpow
    exact hpow.trans (mul_pow_le_of_le_pow (by positivity) (by positivity) (by positivity) hn1
      (by omega : 0 < 1000) h2_10 hm_1000 hε'_n (pa := 230) (pb := 110) (pc := 330) (by omega))
  obtain ⟨Xi', hXi'sub, Xj', hXj'sub, hXi'grid, hXj'grid, hXi'card, hXj'card⟩ :=
    bsg_extract_ratio_grids hn_pos hij hkj.symm hki hnc_k (by linarith only [hδ_pos] : 0 < δ / 2)
      ((Finset.card_erase_le).trans hXi_le_n)
      ((Finset.card_erase_le).trans hXj_le_n)
      ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _)))
      (fun x hx => ⟨(hXi_mem x (Finset.mem_of_mem_erase hx)).2.1, (hXi_mem x (Finset.mem_of_mem_erase hx)).2.2, Finset.ne_of_mem_erase hx⟩)
      (fun x hx => ⟨(hXj_mem x (Finset.mem_of_mem_erase hx)).2.1, (hXj_mem x (Finset.mem_of_mem_erase hx)).2.2, Finset.ne_of_mem_erase hx⟩)
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).2,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpΓ, h1, h2⟩
        have hp_prod := Finset.mem_product.mp (hΓk_sub hpΓ)
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h1, hp_prod.1⟩, Finset.mem_erase.mpr ⟨h2, hp_prod.2⟩⟩)
      hΓ0_card
      (fun p hp => by
        obtain ⟨xk, hxkP, hxk_lk, hxk_j, hxkB, hxkC⟩ := hΓk_hit p (Finset.mem_filter.mp hp).1
        exact ⟨xk, Finset.mem_erase.mpr ⟨hxkC, Finset.mem_erase.mpr ⟨hxkB, Finset.mem_filter.mpr ⟨hxkP, hxk_lk⟩⟩⟩, hxk_j⟩)
      hδ_n
  have hgt210 : (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 < ((1 / 256 : ℝ) * δ ^ 2 * (n : ℝ)) ^ 210 := by
    suffices h42 : (17920 * δ⁻¹ ^ 2) ^ 42 < (n : ℝ) by
      have h210 : ((17920 * δ⁻¹ ^ 2) ^ 42) ^ 5 < (n : ℝ) ^ 5 :=
        pow_lt_pow_left₀ h42 (by positivity) (by omega)
      rw [← pow_mul] at h210
      have hmul := mul_lt_mul_of_pos_right h210
        (by positivity : (0 : ℝ) < ((1 / 256 : ℝ) * δ ^ 2) ^ 210 * (n : ℝ) ^ 205)
      have hL : (17920 * δ⁻¹ ^ 2) ^ 210 * (((1 / 256 : ℝ) * δ ^ 2) ^ 210 * (n : ℝ) ^ 205) =
          (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 := by
        have : (17920 * δ⁻¹ ^ 2) * ((1 / 256 : ℝ) * δ ^ 2) = 70 := by field_simp [ne_of_gt hδ_pos]; norm_num
        rw [← mul_assoc, ← mul_pow, this]
      have hR : (n : ℝ) ^ 5 * (((1 / 256 : ℝ) * δ ^ 2) ^ 210 * (n : ℝ) ^ 205) =
          ((1 / 256 : ℝ) * δ ^ 2 * (n : ℝ)) ^ 210 := by
        rw [← mul_assoc, mul_comm ((n : ℝ) ^ 5), mul_assoc, ← pow_add, ← mul_pow]
      rwa [hL, hR] at hmul
    have hstep : ∀ c : ℝ, 0 ≤ c → c ^ 1000 ≤ (n : ℝ) → (17920 : ℝ) * 1000 ^ 2 < c ^ 4 →
        (17920 * δ⁻¹ ^ 2) ^ 42 < (n : ℝ) := by
      intro c hc hc_n h1
      have hbase : 17920 * δ⁻¹ ^ 2 < c ^ 4 * (m : ℝ) ^ 2 * ε'⁻¹ ^ 6 := by
        rw [hδ_inv]
        have h2 : 17920 * (1000 * (m : ℝ) * ε'⁻¹ ^ 3) ^ 2 = (17920 * 1000 ^ 2) * ((m : ℝ) ^ 2 * ε'⁻¹ ^ 6) := by ring
        have hpos : (0 : ℝ) < (m : ℝ) ^ 2 * ε'⁻¹ ^ 6 := by positivity
        rw [h2]; have h := mul_lt_mul_of_pos_right h1 hpos; linarith only [h]
      have h42_lt : (17920 * δ⁻¹ ^ 2) ^ 42 < c ^ (4 * 42) * (m : ℝ) ^ (2 * 42) * ε'⁻¹ ^ (6 * 42) := by
        have := pow_lt_pow_left₀ hbase (by positivity) (by omega : 42 ≠ 0)
        rwa [pow_mul_pow_mul_pow] at this
      have hle_n := mul_pow_le_of_le_pow hc (by positivity) (by positivity) hn1
        (by omega : 0 < 1000) hc_n hm_1000 hε'_n (pa := 4 * 42) (pb := 2 * 42) (pc := 6 * 42) (by omega)
      exact lt_of_lt_of_le h42_lt hle_n
    exact hstep ((2 : ℝ) ^ 10) (by positivity) h2_10 (by norm_num)
  constructor
  · by_contra hineq
    have hle := inequivalent_multigrid_inter_le hn_pos hXi_grid hXi'grid hineq
    have hinter : Xi ∩ Xi' = Xi' := Finset.inter_eq_right.mpr (hXi'sub.trans (Finset.erase_subset _ _))
    rw [hinter] at hle
    have hleR : (Xi'.card : ℝ) ^ 210 ≤ (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hle
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h
    have hlow : (1 / 256 : ℝ) * δ ^ 2 * (n : ℝ) ≤ Xi'.card := by
      have hc : (1 / 64 : ℝ) * (δ / 2) ^ 2 * (n : ℝ) = (1 / 256 : ℝ) * δ ^ 2 * (n : ℝ) := by ring
      linarith only [hXi'card, hc]
    exact not_le.mpr hgt210 ((pow_le_pow_left₀ (by positivity) hlow 210).trans hleR)
  · by_contra hineq
    have hle := inequivalent_multigrid_inter_le hn_pos hXj_grid hXj'grid hineq
    have hinter : Xj ∩ Xj' = Xj' := Finset.inter_eq_right.mpr (hXj'sub.trans (Finset.erase_subset _ _))
    rw [hinter] at hle
    have hleR : (Xj'.card : ℝ) ^ 210 ≤ (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hle
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h
    have hlow : (1 / 256 : ℝ) * δ ^ 2 * (n : ℝ) ≤ Xj'.card := by
      have hc : (1 / 64 : ℝ) * (δ / 2) ^ 2 * (n : ℝ) = (1 / 256 : ℝ) * δ ^ 2 * (n : ℝ) := by ring
      linarith only [hXj'card, hc]
    exact not_le.mpr hgt210 ((pow_le_pow_left₀ (by positivity) hlow 210).trans hleR)

/-- Helper: symmetry of `IsRatioGrid` in the two reference points `(q1, q2)`. -/
private lemma isRatioGrid_swap {n : ℕ} {l q1 q2 : RP2} {Y : Finset RP2}
    (hY : IsRatioGrid n l q1 q2 Y) : IsRatioGrid n l q2 q1 Y := by
  rcases hY with ⟨h12, hq1, hq2, hmem, ⟨sgn, hsgn, hpos⟩, hdiff⟩
  have hinv_ratio : ∀ y ∈ Y, projRatio q2 q1 y = (projRatio q1 q2 y)⁻¹ := by
    intro y hy
    obtain ⟨hy_l, hy1, hy2⟩ := hmem y hy
    obtain ⟨hr_ne, c, hc, hrepy⟩ := projRatio_spec h12 hq1 hq2 hy_l hy1 hy2
    have hlin : repV y = vadd (smul3 (c * projRatio q1 q2 y) (repV q2)) (smul3 c (repV q1)) := by
      rw [hrepy]; simp only [smul3, vadd, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    rw [projRatio_eq_of_lincomb h12.symm hlin]
    field_simp [hc, hr_ne]
  refine ⟨h12.symm, hq2, hq1, fun y hy => ⟨(hmem y hy).1, (hmem y hy).2.2, (hmem y hy).2.1⟩,
    ⟨sgn, hsgn, fun y hy => by
      rw [hinv_ratio y hy]
      have hrew : sgn * (projRatio q1 q2 y)⁻¹ = (sgn * projRatio q1 q2 y)⁻¹ := by
        rw [mul_inv, show sgn⁻¹ = sgn by rcases hsgn with rfl | rfl <;> norm_num]
      rw [hrew]; exact inv_pos.mpr (hpos y hy)⟩, ?_⟩
  have heq_diff : Finset.image₂ (· - ·) (Y.image (fun y => Real.log |projRatio q2 q1 y|))
      (Y.image (fun y => Real.log |projRatio q2 q1 y|)) =
      Finset.image₂ (· - ·) (Y.image (fun y => Real.log |projRatio q1 q2 y|))
      (Y.image (fun y => Real.log |projRatio q1 q2 y|)) := by
    ext w; simp only [Finset.mem_image₂, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨Real.log |projRatio q1 q2 v|, ⟨v, hv, rfl⟩,
              Real.log |projRatio q1 q2 u|, ⟨u, hu, rfl⟩, ?_⟩
      rw [hinv_ratio u hu, hinv_ratio v hv, abs_inv, abs_inv, Real.log_inv, Real.log_inv]; ring
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨Real.log |projRatio q2 q1 v|, ⟨v, hv, rfl⟩,
              Real.log |projRatio q2 q1 u|, ⟨u, hu, rfl⟩, ?_⟩
      rw [hinv_ratio u hu, hinv_ratio v hv, abs_inv, abs_inv, Real.log_inv, Real.log_inv]; ring
  rw [heq_diff]; exact hdiff

/-- Helper for peeling in Lemma 6.12: from a subset `Y ⊆ Xk_tilde` of size `>= η * ε'^2 * n`,
    extract a ratio grid `Y' ⊆ Y` of size `>= (1/64) * δY^2 * n`. -/
private lemma lemma_6_12_peel_step {P : Finset RP2} {li lj lk : RP2}
    {Xi Xj Y : Finset RP2} {Γk : Finset (RP2 × RP2)} {ε' : ℝ}
    (hε' : 0 < ε') (hij : li ≠ lj) (hkj : lk ≠ lj) (hki : lk ≠ li)
    (hnc_k : ¬ incident (meet li lj) lk)
    (hXi_le_n : Xi.card ≤ P.card) (hXj_le_n : Xj.card ≤ P.card)
    (hXi_mem : ∀ x ∈ Xi, x ∈ P ∧ incident x li ∧ x ≠ meet li lj)
    (hXj_mem : ∀ x ∈ Xj, x ∈ P ∧ incident x lj ∧ x ≠ meet li lj)
    (hΓk_sub : Γk ⊆ Xi ×ˢ Xj)
    (hY_sub : Y ⊆ ((linePoints P lk).erase (meet lj lk)).erase (meet lk li))
    (hY_deg : ∀ y ∈ Y, (ε' / 1000) * ε' ^ 2 * (P.card : ℝ) ≤
      ((Γk.filter (fun p => incident y (join p.1 p.2))).card : ℝ))
    (hY_card : (ε' / 1000) * ε' ^ 2 * (P.card : ℝ) ≤ Y.card)
    (hε'_n : ε'⁻¹ ^ 1000 ≤ (P.card : ℝ))
    (hn_big : (2 : ℝ) ^ 20000 ≤ (P.card : ℝ)) :
    ∃ Y' ⊆ Y, IsRatioGrid P.card lk (meet lj lk) (meet lk li) Y' ∧
      (1 / 64 : ℝ) * ((ε' / 1000) ^ 2 * ε' ^ 4 / 2) ^ 2 * (P.card : ℝ) ≤ Y'.card := by
  set n := P.card
  set η : ℝ := ε' / 1000
  set δY : ℝ := η ^ 2 * ε' ^ 4 / 2
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 20000).trans hn_big
  have hn_pos : 0 < n := by exact_mod_cast (by linarith only [hn1] : (0 : ℝ) < n)
  have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_big
  have hδY_pos : 0 < δY := by positivity
  let Xi0 := Xi.erase (meet lk li)
  let Xj0 := Xj.erase (meet lj lk)
  let ΓY := (Y ×ˢ Xi0).filter (fun p => ∃ xj ∈ Xj0, incident xj (join p.1 p.2))
  have hΓY_card : δY * (n : ℝ) ^ 2 ≤ ΓY.card := by
    have hper_y : ∀ y ∈ Y, η * ε' ^ 2 * (n : ℝ) - 2 ≤ ((ΓY.filter (fun q => q.1 = y)).card : ℝ) := by
      intro y hy
      have hy_all := hY_sub hy
      have hy_deg := hY_deg y hy
      have hy_lk : incident y lk := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_all))).2
      have hy_B : y ≠ meet lj lk := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy_all)
      have hy_C : y ≠ meet lk li := Finset.ne_of_mem_erase hy_all
      let Sy := Γk.filter (fun p => incident y (join p.1 p.2))
      let Sy0 := Sy.filter (fun p => p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)
      have hbad2 : (Sy.filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk))).card ≤ 2 := by
        have hsub1 : Sy.filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)) ⊆ {(meet lk li, meet lj lk)} := by
          intro p hp
          have hpSy := (Finset.mem_filter.mp hp).1
          have hnot := (Finset.mem_filter.mp hp).2
          have hpΓ := (Finset.mem_filter.mp hpSy).1
          have hy_j := (Finset.mem_filter.mp hpSy).2
          have hp_prod := Finset.mem_product.mp (hΓk_sub hpΓ)
          have hp1_ne_p2 : p.1 ≠ p.2 := fun h => (hXi_mem p.1 hp_prod.1).2.2
            (meet_unique hij (hXi_mem p.1 hp_prod.1).2.1 (h ▸ (hXj_mem p.2 hp_prod.2).2.1))
          simp only [Finset.mem_singleton]
          by_cases h1 : p.1 = meet lk li
          · have hjoin_lk : join p.1 p.2 = lk := by
              have hy1 : y ≠ p.1 := h1.symm ▸ hy_C
              have hj1 : join y p.1 = join p.1 p.2 := (join_unique hy1 hy_j (incident_join_left hp1_ne_p2)).symm
              have hj2 : join y p.1 = lk := by rw [h1]; exact (join_unique hy_C hy_lk (incident_meet_left hki)).symm
              exact hj1.symm.trans hj2
            exact Prod.ext h1 (meet_unique hkj.symm (hXj_mem p.2 hp_prod.2).2.1 (hjoin_lk ▸ incident_join_right hp1_ne_p2))
          · have h2 : p.2 = meet lj lk := by by_contra h2; exact hnot ⟨h1, h2⟩
            have hjoin_lk : join p.1 p.2 = lk := by
              have hy2 : y ≠ p.2 := h2.symm ▸ hy_B
              have hj1 : join y p.2 = join p.1 p.2 := (join_unique hy2 hy_j (incident_join_right hp1_ne_p2)).symm
              have hj2 : join y p.2 = lk := by rw [h2]; exact (join_unique hy_B hy_lk (incident_meet_right hkj.symm)).symm
              exact hj1.symm.trans hj2
            exact Prod.ext (meet_unique hki (hjoin_lk ▸ incident_join_left hp1_ne_p2) (hXi_mem p.1 hp_prod.1).2.1) h2
        exact (Finset.card_le_card hsub1).trans (by simp)
      have hsplit := Finset.card_filter_add_card_filter_not (s := Sy) (fun p => p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)
      have hSy0_le : Sy0.card ≤ (ΓY.filter (fun q => q.1 = y)).card := by
        refine Finset.card_le_card_of_injOn (fun p => (y, p.1)) ?_ ?_
        · intro p hp
          have hpSy := (Finset.mem_filter.mp hp).1
          have hpne := (Finset.mem_filter.mp hp).2
          have hpΓ := (Finset.mem_filter.mp hpSy).1
          have hy_j := (Finset.mem_filter.mp hpSy).2
          have hp_prod := Finset.mem_product.mp (hΓk_sub hpΓ)
          have hp1_ne_p2 : p.1 ≠ p.2 := fun h => (hXi_mem p.1 hp_prod.1).2.2
            (meet_unique hij (hXi_mem p.1 hp_prod.1).2.1 (h ▸ (hXj_mem p.2 hp_prod.2).2.1))
          have hy_ne_p1 : y ≠ p.1 := fun h => hy_C (meet_unique hki hy_lk (h ▸ (hXi_mem p.1 hp_prod.1).2.1))
          have hjeq : join y p.1 = join p.1 p.2 :=
            (join_unique hy_ne_p1 hy_j (incident_join_left hp1_ne_p2)).symm
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_erase.mpr ⟨hpne.1, hp_prod.1⟩⟩,
            ⟨p.2, Finset.mem_erase.mpr ⟨hpne.2, hp_prod.2⟩, hjeq ▸ incident_join_right hp1_ne_p2⟩⟩, rfl⟩
        · intro p1 hp1 p2 hp2 heq
          have hfst : p1.1 = p2.1 := congrArg Prod.snd heq
          have hp1_prod := Finset.mem_product.mp (hΓk_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1)
          have hp2_prod := Finset.mem_product.mp (hΓk_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1)
          have hy_j1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
          have hy_j2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
          have hp1_ne : p1.1 ≠ p1.2 := fun h => (hXi_mem p1.1 hp1_prod.1).2.2 (meet_unique hij (hXi_mem p1.1 hp1_prod.1).2.1 (h ▸ (hXj_mem p1.2 hp1_prod.2).2.1))
          have hp2_ne : p2.1 ≠ p2.2 := fun h => (hXi_mem p2.1 hp2_prod.1).2.2 (meet_unique hij (hXi_mem p2.1 hp2_prod.1).2.1 (h ▸ (hXj_mem p2.2 hp2_prod.2).2.1))
          have hy_ne1 : y ≠ p1.1 := fun h => hy_C (meet_unique hki hy_lk (h ▸ (hXi_mem p1.1 hp1_prod.1).2.1))
          have hjeq1 : join y p1.1 = join p1.1 p1.2 := (join_unique hy_ne1 hy_j1 (incident_join_left hp1_ne)).symm
          have hjeq2 : join y p1.1 = join p2.1 p2.2 := hfst ▸ (join_unique (hfst ▸ hy_ne1) hy_j2 (incident_join_left hp2_ne)).symm
          have hj_ne_lj : join y p1.1 ≠ lj := fun h => hy_B (meet_unique hkj.symm (h ▸ incident_join_left hy_ne1) hy_lk)
          have hsnd : p1.2 = p2.2 :=
            (meet_unique hj_ne_lj (hjeq1 ▸ incident_join_right hp1_ne) (hXj_mem p1.2 hp1_prod.2).2.1).trans
              (meet_unique hj_ne_lj (hjeq2 ▸ incident_join_right hp2_ne) (hXj_mem p2.2 hp2_prod.2).2.1).symm
          exact Prod.ext hfst hsnd
      have h1 : Sy.card ≤ (ΓY.filter (fun q => q.1 = y)).card + 2 := by
        change Sy0.card + _ = Sy.card at hsplit; omega
      have h1R : (Sy.card : ℝ) ≤ ((ΓY.filter (fun q => q.1 = y)).card : ℝ) + 2 := by exact_mod_cast h1
      linarith only [hy_deg, h1R]
    have hsum_ΓY : ΓY.card = ∑ y ∈ Y, (ΓY.filter (fun q => q.1 = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hq => ⟨q.1, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1, hq, rfl⟩,
               fun ⟨_, _, hq, _⟩ => hq⟩
      · intro y1 _ y2 _ hne; exact Finset.disjoint_left.mpr fun q h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have h4le : 4 ≤ η * ε' ^ 2 * (n : ℝ) := by
      have h1 : 4000 * ε'⁻¹ ^ 3 ≤ (n : ℝ) := by
        have h2_12 : ((2 : ℝ) ^ 12) ^ 1000 ≤ (n : ℝ) := by
          rw [← pow_mul]; exact (pow_le_pow_right₀ (by norm_num) (by omega : 12000 ≤ 20000)).trans hn_big
        have h3 := mul_pow_le_of_le_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 12) (by norm_num : (0 : ℝ) ≤ 1)
          (by positivity) hn1 (by omega : 0 < 1000) h2_12 (by rw [one_pow]; exact hn1) hε'_n (pa := 1) (pb := 0) (pc := 3) (by omega)
        have h4000 : (4000 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
        nlinarith only [h3, h4000, show (0 : ℝ) ≤ ε'⁻¹ ^ 3 by positivity]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ η * ε' ^ 2)
      have hc : η * ε' ^ 2 * (4000 * ε'⁻¹ ^ 3) = 4 := by dsimp only [η]; field_simp [ne_of_gt hε']; ring
      linarith only [h2, hc]
    have hsumR : (Y.card : ℝ) * (η * ε' ^ 2 * (n : ℝ) / 2) ≤ (ΓY.card : ℝ) := by
      rw [hsum_ΓY, Nat.cast_sum]
      calc (Y.card : ℝ) * (η * ε' ^ 2 * (n : ℝ) / 2)
          = ∑ _y ∈ Y, (η * ε' ^ 2 * (n : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Y, ((ΓY.filter (fun q => q.1 = y)).card : ℝ) :=
            Finset.sum_le_sum (fun y hy => by linarith only [hper_y y hy, h4le])
    have hmul := mul_le_mul_of_nonneg_right hY_card (by positivity : (0 : ℝ) ≤ η * ε' ^ 2 * (n : ℝ) / 2)
    have heq : η * ε' ^ 2 * (n : ℝ) * (η * ε' ^ 2 * (n : ℝ) / 2) = δY * (n : ℝ) ^ 2 := by dsimp only [δY]; ring
    linarith only [hsumR, hmul, heq]
  have hδY_n : (1024 * (δY / 4)⁻¹ ^ 11) ^ 10 ≤ (n : ℝ) := by
    have hinv : (δY / 4)⁻¹ = 8000000 * ε'⁻¹ ^ 6 := by
      dsimp only [δY, η]; field_simp [ne_of_gt hε']; norm_num
    rw [hinv]
    have h8m : (8000000 : ℝ) ≤ ((2 : ℝ) ^ 10) ^ 3 := by norm_num
    have hbase : 1024 * (8000000 * ε'⁻¹ ^ 6) ^ 11 ≤
        ((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ 3 * (1 : ℝ) ^ 0 * ε'⁻¹ ^ 6) ^ 11 := by
      rw [show (1024 : ℝ) = ((2 : ℝ) ^ 10) ^ 1 by norm_num, pow_zero, mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith only [h8m, show (0 : ℝ) ≤ ε'⁻¹ ^ 6 by positivity]) 11
    have hpow := pow_le_pow_left₀ (by positivity) hbase 10
    have hr : (((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ 3 * (1 : ℝ) ^ 0 * ε'⁻¹ ^ 6) ^ 11) ^ 10 =
        ((2 : ℝ) ^ 10) ^ 340 * (1 : ℝ) ^ 0 * ε'⁻¹ ^ 660 := by
      rw [pow_mul_pow_mul_pow]
      have h1 : ((2 : ℝ) ^ 10) ^ 1 * (((2 : ℝ) ^ 10) ^ (3 * 11) * (1 : ℝ) ^ (0 * 11) * ε'⁻¹ ^ (6 * 11)) =
          ((2 : ℝ) ^ 10) ^ 34 * (1 : ℝ) ^ 0 * ε'⁻¹ ^ 66 := by
        simp only [Nat.zero_mul, pow_zero, mul_one]; rw [← mul_assoc, ← pow_add]
      rw [h1, pow_mul_pow_mul_pow]
    rw [hr] at hpow
    have h2_10 : ((2 : ℝ) ^ 10) ^ 1000 ≤ (n : ℝ) := by rw [← pow_mul]; exact h2k
    exact hpow.trans (mul_pow_le_of_le_pow (by positivity) (by norm_num) (by positivity) hn1
      (by omega : 0 < 1000) h2_10 (by rw [one_pow]; exact hn1) hε'_n (pa := 340) (pb := 0) (pc := 660) (by omega))
  have hnc_kli : ¬ incident (meet lk li) lj := fun h => hnc_k ((meet_unique hij (incident_meet_right hki) h).symm ▸ incident_meet_left hki)
  obtain ⟨Y', hY'sub, _, _, hY'grid_CB, _, hY'card, _⟩ :=
    bsg_extract_ratio_grids hn_pos hki hij hkj.symm hnc_kli hδY_pos
      ((Finset.card_le_card hY_sub).trans ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _))))
      ((Finset.card_erase_le).trans hXi_le_n)
      ((Finset.card_erase_le).trans hXj_le_n)
      (fun y hy => by
        have hy_all := hY_sub hy
        exact ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_all))).2,
          Finset.ne_of_mem_erase hy_all, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy_all)⟩)
      (fun x hx => ⟨(hXi_mem x (Finset.mem_of_mem_erase hx)).2.1,
        Finset.ne_of_mem_erase hx, (hXi_mem x (Finset.mem_of_mem_erase hx)).2.2⟩)
      (fun x hx => ⟨(hXj_mem x (Finset.mem_of_mem_erase hx)).2.1,
        (hXj_mem x (Finset.mem_of_mem_erase hx)).2.2, Finset.ne_of_mem_erase hx⟩)
      (Finset.filter_subset _ _) hΓY_card
      (fun p hp => (Finset.mem_filter.mp hp).2) hδY_n
  exact ⟨Y', hY'sub, isRatioGrid_swap hY'grid_CB, hY'card⟩

/-- Generic iterative peeling helper: given a single-step extractor on subsets of `X0`,
    produce a list of disjoint ratio grids covering `X0` up to `< thresh` remaining points. -/
private lemma peel_ratio_grids {n : ℕ} {l q1 q2 : RP2} {X0 : Finset RP2} {thresh step : ℝ}
    (hstep_pos : 0 < step)
    (hstep : ∀ Y : Finset RP2, Y ⊆ X0 → thresh ≤ Y.card →
      ∃ Y' ⊆ Y, IsRatioGrid n l q1 q2 Y' ∧ step ≤ Y'.card) :
    ∃ parts : List (Finset RP2),
      (∀ S ∈ parts, S ⊆ X0 ∧ IsRatioGrid n l q1 q2 S) ∧
      (parts.length : ℝ) * step ≤ X0.card ∧
      ((X0.filter (fun y => ∀ S ∈ parts, y ∉ S)).card : ℝ) < thresh := by
  suffices h : ∀ (Y : Finset RP2), Y ⊆ X0 →
      ∃ parts : List (Finset RP2),
        (∀ S ∈ parts, S ⊆ Y ∧ IsRatioGrid n l q1 q2 S) ∧
        (parts.length : ℝ) * step ≤ Y.card ∧
        ((Y.filter (fun y => ∀ S ∈ parts, y ∉ S)).card : ℝ) < thresh from h X0 (Finset.Subset.refl X0)
  intro Y
  induction hcard : Y.card using Nat.strong_induction_on generalizing Y with
  | _ k ih =>
    intro hYsub
    by_cases hsmall : (Y.card : ℝ) < thresh
    · refine ⟨[], fun _ hS => absurd hS List.not_mem_nil, ?_, ?_⟩
      · simp only [List.length_nil, Nat.cast_zero, zero_mul, Nat.cast_nonneg]
      · have heq : Y.filter (fun y => ∀ S ∈ ([] : List (Finset RP2)), y ∉ S) = Y := by
          ext y; simp only [Finset.mem_filter, List.not_mem_nil, false_implies, implies_true, and_true]
        rwa [heq]
    push Not at hsmall
    obtain ⟨Y', hY'sub, hY'grid, hY'card⟩ := hstep Y hYsub hsmall
    have hY'_pos : 0 < Y'.card := by exact_mod_cast (lt_of_lt_of_le hstep_pos hY'card)
    have hY'_le : Y'.card ≤ Y.card := Finset.card_le_card hY'sub
    have hlt : (Y \ Y').card < k := by rw [Finset.card_sdiff_of_subset hY'sub, hcard]; omega
    obtain ⟨parts, hparts, hlen, hrem⟩ := ih (Y \ Y').card hlt (Y \ Y') rfl (Finset.sdiff_subset.trans hYsub)
    refine ⟨Y' :: parts, ?_, ?_, ?_⟩
    · intro S hS
      rcases List.mem_cons.mp hS with rfl | hS'
      · exact ⟨hY'sub, hY'grid⟩
      · exact ⟨(hparts S hS').1.trans Finset.sdiff_subset, (hparts S hS').2⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hsplit : (Y \ Y').card + Y'.card = Y.card := by
        rw [Finset.card_sdiff_of_subset hY'sub]; exact Nat.sub_add_cancel (Finset.card_le_card hY'sub)
      have hsplitR : ((Y \ Y').card : ℝ) + Y'.card = Y.card := by exact_mod_cast hsplit
      rw [← hcard]; linarith only [hlen, hY'card, hsplitR]
    · have heq : Y.filter (fun y => ∀ S ∈ Y' :: parts, y ∉ S) =
          (Y \ Y').filter (fun y => ∀ S ∈ parts, y ∉ S) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_cons, forall_eq_or_imp]; tauto
      rwa [heq]

set_option maxHeartbeats 1000000 in
/-- Green-Tao Lemma 6.12: Given two multi-grids `Xi ⊆ P ∩ li \ {A}` and `Xj ⊆ P ∩ lj \ {A}`
    of size `>= ε' * n`, either `P` spans `>= (ε')^3 * n^2 / 1000` ordinary lines,
    or there is a third line `lk ∈ L` not through `A = meet li lj` and a multi-grid `Xk` on `lk`
    covering all but `<= (ε' / 250) * |Xi| * |Xj|` pairs in `Xi × Xj`. -/
theorem lemma_6_12 {P L : Finset RP2} {li lj q1 q2 r1 r2 : RP2}
    {Xi Xj : Finset RP2} {ε' : ℝ}
    (hε' : 0 < ε') (hij : li ≠ lj) (hcov : ∀ p ∈ P, ∃ l ∈ L, incident p l)
    (hXi_sub : Xi ⊆ (linePoints P li).erase (meet li lj))
    (hXj_sub : Xj ⊆ (linePoints P lj).erase (meet li lj))
    (hXi_grid : IsMultiGrid P.card li q1 q2 Xi)
    (hXj_grid : IsMultiGrid P.card lj r1 r2 Xj)
    (hXi_card : ε' * (P.card : ℝ) ≤ Xi.card)
    (hXj_card : ε' * (P.card : ℝ) ≤ Xj.card)
    (hm_n : (L.card : ℝ) ^ 10000 ≤ (P.card : ℝ))
    (hε'_n : ε'⁻¹ ^ 1000 ≤ (P.card : ℝ))
    (hn_big : (2 : ℝ) ^ 20000 ≤ (P.card : ℝ)) :
    ε' ^ 3 * (P.card : ℝ) ^ 2 / 1000 ≤ (ordinaryLines P).card ∨
    ∃ lk ∈ L, lk ≠ li ∧ lk ≠ lj ∧ ¬ incident (meet li lj) lk ∧
      ∃ Xk : Finset RP2, Xk ⊆ ((linePoints P lk).erase (meet lj lk)).erase (meet lk li) ∧
        IsMultiGrid P.card lk (meet lj lk) (meet lk li) Xk ∧
        ((1 - ε' / 250) * (Xi.card : ℝ) * Xj.card ≤
          (((Xi ×ˢ Xj).filter (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ)) := by
  by_cases hord : ε' ^ 3 * (P.card : ℝ) ^ 2 / 1000 ≤ (ordinaryLines P).card
  · exact Or.inl hord
  right
  push Not at hord
  set n := P.card
  set m := L.card
  set A := meet li lj
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 20000).trans hn_big
  have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_big
  have hXi_le_n : Xi.card ≤ n := (Finset.card_le_card hXi_sub).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _))
  have hXj_le_n : Xj.card ≤ n := (Finset.card_le_card hXj_sub).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _))
  have hXi_mem : ∀ x ∈ Xi, x ∈ P ∧ incident x li ∧ x ≠ A := fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (hXi_sub hx))).1,
     (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hXi_sub hx))).2,
     Finset.ne_of_mem_erase (hXi_sub hx)⟩
  have hXj_mem : ∀ x ∈ Xj, x ∈ P ∧ incident x lj ∧ x ≠ A := fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (hXj_sub hx))).1,
     (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hXj_sub hx))).2,
     Finset.ne_of_mem_erase (hXj_sub hx)⟩
  set η : ℝ := ε' / 1000
  have hη_pos : 0 < η := by positivity
  let Γall := (Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∉ ordinaryLines P)
  have hΓall_card : (1 - η) * (Xi.card : ℝ) * Xj.card ≤ Γall.card := by
    have hord_le := card_ordinary_pairs_le hij hXi_mem hXj_mem
    have hsplit := Finset.card_filter_add_card_filter_not (s := Xi ×ˢ Xj) (fun p => join p.1 p.2 ∈ ordinaryLines P)
    rw [Finset.card_product] at hsplit
    have hsplitR : (((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).card : ℝ) + Γall.card =
        (Xi.card : ℝ) * Xj.card := by exact_mod_cast hsplit
    have hord_leR : (((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).card : ℝ) ≤ (ordinaryLines P).card := by
      exact_mod_cast hord_le
    have hprod_ge : ε' ^ 2 * (n : ℝ) ^ 2 ≤ (Xi.card : ℝ) * Xj.card := by
      have := mul_le_mul hXi_card hXj_card (by positivity) (by positivity)
      linarith only [this]
    have hη_prod : ε' ^ 3 * (n : ℝ) ^ 2 / 1000 ≤ η * (Xi.card : ℝ) * Xj.card := by
      have := mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hη_pos)
      have heq : η * (ε' ^ 2 * (n : ℝ) ^ 2) = ε' ^ 3 * (n : ℝ) ^ 2 / 1000 := by dsimp only [η]; ring
      linarith only [this, heq]
    linarith only [hord, hord_leR, hsplitR, hη_prod]
  let Lrest := (L.erase li).erase lj
  let Γk : RP2 → Finset (RP2 × RP2) := fun lk =>
    Γall.filter (fun p => ∃ xk ∈ P, incident xk lk ∧ incident xk (join p.1 p.2) ∧
      xk ≠ A ∧ xk ≠ meet lj lk ∧ xk ≠ meet lk li)
  have hcovΓ : Γall ⊆ Lrest.biUnion Γk := by
    intro p hp
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp_no := (Finset.mem_filter.mp hp).2
    obtain ⟨lk, hlkL, hki, hkj, xk, hxkP, hxk_lk, hxk_j, hxkA, hxkB, hxkC⟩ :=
      exists_third_line_of_nonordinary hcov hij
        (hXi_mem p.1 hp_prod.1).1 (hXi_mem p.1 hp_prod.1).2.1 (hXi_mem p.1 hp_prod.1).2.2
        (hXj_mem p.2 hp_prod.2).1 (hXj_mem p.2 hp_prod.2).2.1 (hXj_mem p.2 hp_prod.2).2.2 hp_no
    refine Finset.mem_biUnion.mpr ⟨lk, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hlkL⟩⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp, xk, hxkP, hxk_lk, hxk_j, hxkA, hxkB, hxkC⟩
  have hLrest_ne : Lrest.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : Γall.card = 0 := by
      have := Finset.card_le_card hcovΓ; rw [hemp, Finset.biUnion_empty, Finset.card_empty] at this; omega
    have hε'le1 : ε' ≤ 1 := by
      have : ε' * (n : ℝ) ≤ (n : ℝ) := hXi_card.trans (by exact_mod_cast hXi_le_n)
      nlinarith only [this, hn1]
    have hpos : 0 < (1 - η) * (Xi.card : ℝ) * Xj.card := by
      have h1 : 0 < 1 - η := by dsimp only [η]; linarith only [hε'le1]
      have h2 : 0 < (Xi.card : ℝ) := lt_of_lt_of_le (by positivity) hXi_card
      have h3 : 0 < (Xj.card : ℝ) := lt_of_lt_of_le (by positivity) hXj_card
      positivity
    rw [h0] at hΓall_card; simp at hΓall_card; linarith only [hΓall_card, hpos]
  have hm_posN : 0 < m := by
    obtain ⟨lk, hlk⟩ := hLrest_ne
    exact Finset.card_pos.mpr ⟨lk, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hlk)⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_posN
  set δ : ℝ := η * ε' ^ 2 / (m : ℝ)
  have hFact1 : ∀ lk ∈ Lrest, incident A lk → ((Γk lk).card : ℝ) < δ * (n : ℝ) ^ 2 := fun lk hlk hconc =>
    lemma_6_12_fact1 hε' hm_posN hij (Finset.ne_of_mem_erase hlk)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hlk)) hconc hXi_grid hXi_le_n hXj_le_n
      hXi_mem hXj_mem (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => by
        obtain ⟨xk, hxkP, hxk_lk, hxk_j, hxkA, _, _⟩ := (Finset.mem_filter.mp hp).2
        exact ⟨xk, hxkP, hxk_lk, hxk_j, hxkA⟩)
      hm_n hε'_n hn_big
  have hFact2 : ∀ lk ∈ Lrest, ¬ incident A lk → δ * (n : ℝ) ^ 2 ≤ (Γk lk).card →
      ((q1 = A ∧ q2 = meet lk li) ∨ (q1 = meet lk li ∧ q2 = A)) ∧
      ((r1 = A ∧ r2 = meet lj lk) ∨ (r1 = meet lj lk ∧ r2 = A)) := fun lk hlk hnc hge =>
    lemma_6_12_fact2 hε' hm_posN hij (Finset.ne_of_mem_erase hlk)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hlk)) hnc hXi_grid hXj_grid hXi_le_n hXj_le_n
      hXi_mem hXj_mem (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      (fun p hp => by
        obtain ⟨xk, hxkP, hxk_lk, hxk_j, _, hxkB, hxkC⟩ := (Finset.mem_filter.mp hp).2
        exact ⟨xk, hxkP, hxk_lk, hxk_j, hxkB, hxkC⟩)
      hge hm_n hε'_n hn_big
  have hheavy_uniq : ∀ l1 ∈ Lrest, ∀ l2 ∈ Lrest,
      η * (Xi.card : ℝ) * Xj.card / (m : ℝ) ≤ (Γk l1).card →
      η * (Xi.card : ℝ) * Xj.card / (m : ℝ) ≤ (Γk l2).card → l1 = l2 := by
    intro l1 hl1 l2 hl2 h1 h2
    have hδ_le : δ * (n : ℝ) ^ 2 ≤ η * (Xi.card : ℝ) * Xj.card / (m : ℝ) := by
      have hprod : ε' ^ 2 * (n : ℝ) ^ 2 ≤ (Xi.card : ℝ) * Xj.card := by
        have := mul_le_mul hXi_card hXj_card (by positivity) (by positivity); linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ η / (m : ℝ))
      linarith only [hmul, show η / (m : ℝ) * (ε' ^ 2 * (n : ℝ) ^ 2) = δ * (n : ℝ) ^ 2 by dsimp only [δ]; ring,
        show η / (m : ℝ) * ((Xi.card : ℝ) * Xj.card) = η * (Xi.card : ℝ) * Xj.card / (m : ℝ) by ring]
    have h1δ := hδ_le.trans h1
    have h2δ := hδ_le.trans h2
    have hnc1 : ¬ incident A l1 := fun hc => not_le.mpr (hFact1 l1 hl1 hc) h1δ
    have hnc2 : ¬ incident A l2 := fun hc => not_le.mpr (hFact1 l2 hl2 hc) h2δ
    obtain ⟨heq1i, heq1j⟩ := hFact2 l1 hl1 hnc1 h1δ
    obtain ⟨heq2i, heq2j⟩ := hFact2 l2 hl2 hnc2 h2δ
    have h1i : l1 ≠ li := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl1)
    have h1j : l1 ≠ lj := Finset.ne_of_mem_erase hl1
    have h2i : l2 ≠ li := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl2)
    have h2j : l2 ≠ lj := Finset.ne_of_mem_erase hl2
    have hCeq : meet l1 li = meet l2 li := by
      have hne1 : A ≠ meet l1 li := fun h => hnc1 (by rw [h]; exact incident_meet_left h1i)
      have hne2 : A ≠ meet l2 li := fun h => hnc2 (by rw [h]; exact incident_meet_left h2i)
      rcases heq1i with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases heq2i with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact hB
      · exact absurd hA hne2
      · exact absurd hA.symm hne1
      · exact hA
    have hBeq : meet lj l1 = meet lj l2 := by
      have hne1 : A ≠ meet lj l1 := fun h => hnc1 (by rw [h]; exact incident_meet_right h1j.symm)
      have hne2 : A ≠ meet lj l2 := fun h => hnc2 (by rw [h]; exact incident_meet_right h2j.symm)
      rcases heq1j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases heq2j with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact hB
      · exact absurd hA hne2
      · exact absurd hA.symm hne1
      · exact hA
    have hBC : meet lj l1 ≠ meet l1 li := by
      intro hEq
      have hBA : meet lj l1 = A := meet_unique hij (hEq ▸ incident_meet_right h1i) (incident_meet_left h1j.symm)
      exact hnc1 (hBA ▸ incident_meet_right h1j.symm)
    exact (join_unique hBC (incident_meet_right h1j.symm) (incident_meet_left h1i)).trans
      (join_unique hBC (hBeq ▸ incident_meet_right h2j.symm) (hCeq ▸ incident_meet_left h2i)).symm
  obtain ⟨lk, hlk_rest, hlk_max⟩ := Finset.exists_max_image Lrest (fun l => (Γk l).card) hLrest_ne
  have hsum_Γ : Γall.card ≤ ∑ l ∈ Lrest, (Γk l).card :=
    (Finset.card_le_card hcovΓ).trans Finset.card_biUnion_le
  have hlk_heavy : η * (Xi.card : ℝ) * Xj.card / (m : ℝ) ≤ (Γk lk).card := by
    have h1 : Γall.card ≤ m * (Γk lk).card := by
      calc Γall.card ≤ ∑ l ∈ Lrest, (Γk l).card := hsum_Γ
        _ ≤ ∑ _l ∈ Lrest, (Γk lk).card := Finset.sum_le_sum (fun l hl => hlk_max l hl)
        _ = Lrest.card * (Γk lk).card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * (Γk lk).card := Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans Finset.card_erase_le)
    have h1R : (Γall.card : ℝ) ≤ (m : ℝ) * (Γk lk).card := by exact_mod_cast h1
    have hε'le1 : ε' ≤ 1 := by
      have : ε' * (n : ℝ) ≤ n := hXi_card.trans (by exact_mod_cast hXi_le_n)
      nlinarith only [this, hn1]
    have hη_le : η ≤ 1 - η := by dsimp only [η]; linarith only [hε'le1]
    have hprod_nn : 0 ≤ (Xi.card : ℝ) * Xj.card := by positivity
    have h2 : η * (Xi.card : ℝ) * Xj.card ≤ (m : ℝ) * (Γk lk).card := by nlinarith only [hΓall_card, h1R, hη_le, hprod_nn]
    exact (div_le_iff₀ hm_pos).mpr (by linarith only [h2])
  have hlk_big : (1 - 2 * η) * (Xi.card : ℝ) * Xj.card ≤ (Γk lk).card := by
    have hsplit_sum : ∑ l ∈ Lrest, (Γk l).card = (Γk lk).card + ∑ l ∈ Lrest.erase lk, (Γk l).card :=
      (Finset.add_sum_erase Lrest (fun l => (Γk l).card) hlk_rest).symm
    have hother : ((∑ l ∈ Lrest.erase lk, (Γk l).card : ℕ) : ℝ) ≤ η * (Xi.card : ℝ) * Xj.card := by
      rw [Nat.cast_sum]
      have hterm : ∀ l ∈ Lrest.erase lk, ((Γk l).card : ℝ) ≤ η * (Xi.card : ℝ) * Xj.card / (m : ℝ) := by
        intro l hl
        by_contra hgt; push Not at hgt
        exact Finset.ne_of_mem_erase hl (hheavy_uniq l (Finset.mem_of_mem_erase hl) lk hlk_rest (le_of_lt hgt) hlk_heavy)
      calc ∑ l ∈ Lrest.erase lk, ((Γk l).card : ℝ)
          ≤ ∑ _l ∈ Lrest.erase lk, (η * (Xi.card : ℝ) * Xj.card / (m : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Lrest.erase lk).card : ℝ) * (η * (Xi.card : ℝ) * Xj.card / (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (η * (Xi.card : ℝ) * Xj.card / (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans Finset.card_erase_le))
        _ = η * (Xi.card : ℝ) * Xj.card := mul_div_cancel₀ _ (ne_of_gt hm_pos)
    have hsumR : (Γall.card : ℝ) ≤ (Γk lk).card + ((∑ l ∈ Lrest.erase lk, (Γk l).card : ℕ) : ℝ) := by
      rw [← Nat.cast_add, ← hsplit_sum]; exact_mod_cast hsum_Γ
    linarith only [hΓall_card, hsumR, hother]
  have hkj : lk ≠ lj := Finset.ne_of_mem_erase hlk_rest
  have hki : lk ≠ li := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hlk_rest)
  have hlkL : lk ∈ L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hlk_rest)
  have hnc_k : ¬ incident A lk := by
    intro hc
    have hδ_le : δ * (n : ℝ) ^ 2 ≤ η * (Xi.card : ℝ) * Xj.card / (m : ℝ) := by
      have hprod : ε' ^ 2 * (n : ℝ) ^ 2 ≤ (Xi.card : ℝ) * Xj.card := by
        have := mul_le_mul hXi_card hXj_card (by positivity) (by positivity); linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ η / (m : ℝ))
      linarith only [hmul, show η / (m : ℝ) * (ε' ^ 2 * (n : ℝ) ^ 2) = δ * (n : ℝ) ^ 2 by dsimp only [δ]; ring,
        show η / (m : ℝ) * ((Xi.card : ℝ) * Xj.card) = η * (Xi.card : ℝ) * Xj.card / (m : ℝ) by ring]
    exact not_le.mpr (hFact1 lk hlk_rest hc) (hδ_le.trans hlk_heavy)
  let Xk_all := ((linePoints P lk).erase (meet lj lk)).erase (meet lk li)
  let deg : RP2 → ℕ := fun xk => ((Γk lk).filter (fun p => incident xk (join p.1 p.2))).card
  let Xk_tilde := Xk_all.filter (fun xk => η * ε' ^ 2 * (n : ℝ) ≤ (deg xk : ℝ))
  set δY : ℝ := η ^ 2 * ε' ^ 4 / 2
  have hδY_pos : 0 < δY := by positivity
  obtain ⟨parts, hparts, hlen_real, hrem_card⟩ :=
    peel_ratio_grids (n := n) (l := lk) (q1 := meet lj lk) (q2 := meet lk li) (X0 := Xk_tilde)
      (thresh := η * ε' ^ 2 * (n : ℝ)) (step := (1 / 64 : ℝ) * δY ^ 2 * (n : ℝ))
      (by
        have hn0 : (0 : ℝ) < n := by linarith only [hn1]
        exact mul_pos (mul_pos (by norm_num) (pow_pos hδY_pos 2)) hn0)
      (fun Y hYsub hYcard =>
        lemma_6_12_peel_step hε' hij hkj hki hnc_k hXi_le_n hXj_le_n hXi_mem hXj_mem
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
          (hYsub.trans (Finset.filter_subset _ _))
          (fun y hy => (Finset.mem_filter.mp (hYsub hy)).2) hYcard hε'_n hn_big)
  have hparts_len : parts.length ^ 30 ≤ n := by
    have hXk_le_n : (Xk_tilde.card : ℝ) ≤ n := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _))))
    have h1 : (parts.length : ℝ) ≤ 64 * δY⁻¹ ^ 2 := by
      have h2 := hlen_real.trans hXk_le_n
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 64 * δY⁻¹ ^ 2 / (n : ℝ))
      have hL : (parts.length : ℝ) * ((1 / 64 : ℝ) * δY ^ 2 * (n : ℝ)) * (64 * δY⁻¹ ^ 2 / (n : ℝ)) = (parts.length : ℝ) := by
        field_simp [ne_of_gt hδY_pos, ne_of_gt (show (0 : ℝ) < n by linarith only [hn1])]
      have hR : (n : ℝ) * (64 * δY⁻¹ ^ 2 / (n : ℝ)) = 64 * δY⁻¹ ^ 2 := by
        field_simp [ne_of_gt (show (0 : ℝ) < n by linarith only [hn1])]
      linarith only [h3, hL, hR]
    have h30 : (parts.length : ℝ) ^ 30 ≤ (n : ℝ) := by
      have hinv : δY⁻¹ = 2000000 * ε'⁻¹ ^ 6 := by dsimp only [δY, η]; field_simp [ne_of_gt hε']; norm_num
      have hbase : 64 * δY⁻¹ ^ 2 ≤ ((2 : ℝ) ^ 10) ^ 5 * (1 : ℝ) ^ 0 * ε'⁻¹ ^ 12 := by
        rw [hinv, pow_zero, mul_one]
        have hc : (64 : ℝ) * 2000000 ^ 2 ≤ ((2 : ℝ) ^ 10) ^ 5 := by norm_num
        have heq : 64 * (2000000 * ε'⁻¹ ^ 6) ^ 2 = (64 * 2000000 ^ 2) * ε'⁻¹ ^ 12 := by ring
        rw [heq]; nlinarith only [hc, show (0 : ℝ) ≤ ε'⁻¹ ^ 12 by positivity]
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans hbase) 30
      rw [pow_mul_pow_mul_pow] at hpow
      have h2_10 : ((2 : ℝ) ^ 10) ^ 1000 ≤ (n : ℝ) := by rw [← pow_mul]; exact h2k
      exact hpow.trans (mul_pow_le_of_le_pow (by positivity) (by norm_num) (by positivity) hn1
        (by omega : 0 < 1000) h2_10 (by rw [one_pow]; exact hn1) hε'_n (pa := 150) (pb := 0) (pc := 360) (by omega))
    exact_mod_cast h30
  let Xk := Xk_tilde.filter (fun y => ∃ S ∈ parts, y ∈ S)
  refine ⟨lk, hlkL, hki, hkj, hnc_k, Xk,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    ⟨parts, hparts_len, fun S hS => (hparts S hS).2, fun x hx => (Finset.mem_filter.mp hx).2⟩, ?_⟩
  let Γ_good := (Γk lk).filter (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))
  have hsub_goal : Γ_good ⊆ (Xi ×ˢ Xj).filter (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2)) := fun p hp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
      (Finset.mem_filter.mp hp).2⟩
  have hbad_le : ((Γk lk).filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card ≤
      (∑ xk ∈ Xk_all \ Xk_tilde, deg xk) + (Xk_tilde \ Xk).card * n := by
    let Γ_bad := (Γk lk).filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))
    let B1 := (Xk_all \ Xk_tilde).biUnion (fun xk => (Γk lk).filter (fun p => incident xk (join p.1 p.2)))
    let B2 := (Xk_tilde \ Xk).biUnion (fun xk => (Γk lk).filter (fun p => incident xk (join p.1 p.2)))
    have hcov_bad : Γ_bad ⊆ B1 ∪ B2 := by
      intro p hp
      have hpΓ := (Finset.mem_filter.mp hp).1
      have hnot := (Finset.mem_filter.mp hp).2
      obtain ⟨xk, hxkP, hxk_lk, hxk_j, _, hxkB, hxkC⟩ := (Finset.mem_filter.mp hpΓ).2
      have hxk_all : xk ∈ Xk_all := Finset.mem_erase.mpr ⟨hxkC, Finset.mem_erase.mpr ⟨hxkB, Finset.mem_filter.mpr ⟨hxkP, hxk_lk⟩⟩⟩
      by_cases hxt : xk ∈ Xk_tilde
      · have hnotXk : xk ∉ Xk := fun h => hnot ⟨xk, h, hxk_j⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨xk, Finset.mem_sdiff.mpr ⟨hxt, hnotXk⟩, Finset.mem_filter.mpr ⟨hpΓ, hxk_j⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨xk, Finset.mem_sdiff.mpr ⟨hxk_all, hxt⟩, Finset.mem_filter.mpr ⟨hpΓ, hxk_j⟩⟩)
    have hB1 : B1.card ≤ ∑ xk ∈ Xk_all \ Xk_tilde, deg xk := Finset.card_biUnion_le
    have hB2 : B2.card ≤ (Xk_tilde \ Xk).card * n := by
      calc B2.card ≤ ∑ xk ∈ Xk_tilde \ Xk, deg xk := Finset.card_biUnion_le
        _ ≤ ∑ _xk ∈ Xk_tilde \ Xk, n := Finset.sum_le_sum (fun xk hxk => by
            have hxk_all : xk ∈ Xk_all := Finset.filter_subset _ _ (Finset.mem_sdiff.mp hxk).1
            have hxk_lk : incident xk lk := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxk_all))).2
            have hxk_B : xk ≠ meet lj lk := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxk_all)
            have hxk_C : xk ≠ meet lk li := Finset.ne_of_mem_erase hxk_all
            have hinj : Set.InjOn Prod.fst (((Γk lk).filter (fun p => incident xk (join p.1 p.2))) : Set (RP2 × RP2)) := by
              intro p1 hp1 p2 hp2 hfst
              have hp1_prod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1
              have hp2_prod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1
              have h1ne : p1.1 ≠ p1.2 := fun h => (hXi_mem p1.1 hp1_prod.1).2.2 (meet_unique hij (hXi_mem p1.1 hp1_prod.1).2.1 (h ▸ (hXj_mem p1.2 hp1_prod.2).2.1))
              have h2ne : p2.1 ≠ p2.2 := fun h => (hXi_mem p2.1 hp2_prod.1).2.2 (meet_unique hij (hXi_mem p2.1 hp2_prod.1).2.1 (h ▸ (hXj_mem p2.2 hp2_prod.2).2.1))
              have hxk_ne1 : xk ≠ p1.1 := fun h => hxk_C (meet_unique hki hxk_lk (h ▸ (hXi_mem p1.1 hp1_prod.1).2.1))
              have hjeq1 : join xk p1.1 = join p1.1 p1.2 := (join_unique hxk_ne1 (Finset.mem_filter.mp hp1).2 (incident_join_left h1ne)).symm
              have hjeq2 : join xk p1.1 = join p2.1 p2.2 := hfst ▸ (join_unique (hfst ▸ hxk_ne1) (Finset.mem_filter.mp hp2).2 (incident_join_left h2ne)).symm
              have hj_ne_lj : join xk p1.1 ≠ lj := fun h => hxk_B (meet_unique hkj.symm (h ▸ incident_join_left hxk_ne1) hxk_lk)
              have hsnd : p1.2 = p2.2 :=
                (meet_unique hj_ne_lj (hjeq1 ▸ incident_join_right h1ne) (hXj_mem p1.2 hp1_prod.2).2.1).trans
                  (meet_unique hj_ne_lj (hjeq2 ▸ incident_join_right h2ne) (hXj_mem p2.2 hp2_prod.2).2.1).symm
              exact Prod.ext hfst hsnd
            calc deg xk = (((Γk lk).filter (fun p => incident xk (join p.1 p.2))).image Prod.fst).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ Xi.card := Finset.card_le_card (fun x hx => by
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
                  exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1)
              _ ≤ n := hXi_le_n)
        _ = (Xk_tilde \ Xk).card * n := by rw [Finset.sum_const, smul_eq_mul]
    exact ((Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hB1 hB2)
  have hbadR : (((Γk lk).filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) ≤
      2 * η * (Xi.card : ℝ) * Xj.card := by
    have h1 : ((∑ xk ∈ Xk_all \ Xk_tilde, deg xk : ℕ) : ℝ) ≤ η * ε' ^ 2 * (n : ℝ) ^ 2 := by
      rw [Nat.cast_sum]
      calc ∑ xk ∈ Xk_all \ Xk_tilde, (deg xk : ℝ)
          ≤ ∑ _xk ∈ Xk_all \ Xk_tilde, (η * ε' ^ 2 * (n : ℝ)) := Finset.sum_le_sum (fun xk hxk => by
            have hnot : ¬ (η * ε' ^ 2 * (n : ℝ) ≤ (deg xk : ℝ)) := fun h =>
              (Finset.mem_sdiff.mp hxk).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxk).1, h⟩)
            linarith only [hnot])
        _ = ((Xk_all \ Xk_tilde).card : ℝ) * (η * ε' ^ 2 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (η * ε' ^ 2 * (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _))))
        _ = η * ε' ^ 2 * (n : ℝ) ^ 2 := by ring
    have h2 : (((Xk_tilde \ Xk).card * n : ℕ) : ℝ) ≤ η * ε' ^ 2 * (n : ℝ) ^ 2 := by
      have heq_rem : Xk_tilde \ Xk = Xk_tilde.filter (fun y => ∀ S ∈ parts, y ∉ S) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_filter, Xk, not_and, not_exists]; tauto
      rw [heq_rem, Nat.cast_mul]
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hrem_card) (Nat.cast_nonneg n)
      linarith only [hmul, show η * ε' ^ 2 * (n : ℝ) * (n : ℝ) = η * ε' ^ 2 * (n : ℝ) ^ 2 by ring]
    have hprod_ge : ε' ^ 2 * (n : ℝ) ^ 2 ≤ (Xi.card : ℝ) * Xj.card := by
      have := mul_le_mul hXi_card hXj_card (by positivity) (by positivity); linarith only [this]
    have h3 : η * ε' ^ 2 * (n : ℝ) ^ 2 ≤ η * (Xi.card : ℝ) * Xj.card := by
      have := mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hη_pos); linarith only [this]
    have hleR : (((Γk lk).filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) ≤
        ((∑ xk ∈ Xk_all \ Xk_tilde, deg xk : ℕ) : ℝ) + (((Xk_tilde \ Xk).card * n : ℕ) : ℝ) := by exact_mod_cast hbad_le
    linarith only [hleR, h1, h2, h3]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Γk lk) (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))
  have hsplitR : (Γ_good.card : ℝ) + (((Γk lk).filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) =
      (Γk lk).card := by exact_mod_cast hsplit
  have hgood_le : (Γ_good.card : ℝ) ≤ (((Xi ×ˢ Xj).filter (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_goal
  have h4η : (1 - ε' / 250) * (Xi.card : ℝ) * Xj.card = (1 - 4 * η) * (Xi.card : ℝ) * Xj.card := by
    dsimp only [η]; ring
  linarith only [hlk_big, hbadR, hsplitR, hgood_le, h4η]

end Conjectures.Goldbach.GreenTao2013

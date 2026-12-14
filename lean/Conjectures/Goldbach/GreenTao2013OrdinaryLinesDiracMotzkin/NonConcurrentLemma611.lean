import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.NonConcurrentHelpers

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-! ### Helpers and Green-Tao Lemma 6.11 -/

/-- Any subset of a multi-grid is also a multi-grid. -/
lemma isMultiGrid_subset {n : ℕ} {l q1 q2 : RP2} {X Y : Finset RP2}
    (hX : IsMultiGrid n l q1 q2 X) (hsub : Y ⊆ X) : IsMultiGrid n l q1 q2 Y := by
  obtain ⟨parts, hlen, hparts, hcov⟩ := hX
  exact ⟨parts, hlen, hparts, fun y hy => hcov y (hsub hy)⟩

/-- Algebraic helper avoiding large-exponent evaluation in `ring`. -/
lemma pow_mul_pow_mul_pow (a b c : ℝ) (pa pb pc k : ℕ) :
    (a ^ pa * b ^ pb * c ^ pc) ^ k = a ^ (pa * k) * b ^ (pb * k) * c ^ (pc * k) := by
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]

/-- Power bound comparison `a^pa * b^pb * c^pc ≤ n` from `a^k, b^k, c^k ≤ n` when `pa + pb + pc ≤ k`. -/
lemma mul_pow_le_of_le_pow {a b c n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : 1 ≤ n)
    {k : ℕ} (hk : 0 < k) (h1 : a ^ k ≤ n) (h2 : b ^ k ≤ n) (h3 : c ^ k ≤ n)
    {pa pb pc : ℕ} (hsum : pa + pb + pc ≤ k) :
    a ^ pa * b ^ pb * c ^ pc ≤ n := by
  have h1' : (a ^ pa) ^ k ≤ n ^ pa := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg ha _) h1 pa
  have h2' : (b ^ pb) ^ k ≤ n ^ pb := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hb _) h2 pb
  have h3' : (c ^ pc) ^ k ≤ n ^ pc := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hc _) h3 pc
  have hprod : (a ^ pa * b ^ pb * c ^ pc) ^ k ≤ n ^ (pa + pb + pc) := by
    rw [mul_pow, mul_pow, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul h1' h2' (by positivity) (by positivity)) h3' (by positivity) (by positivity)
  have hnk : n ^ (pa + pb + pc) ≤ n ^ k := pow_le_pow_right₀ hn hsum
  have htot : (a ^ pa * b ^ pb * c ^ pc) ^ k ≤ n ^ k := hprod.trans hnk
  exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk) (by linarith only [hn]) htot

/-- Count ordinary pairs in Xi × Xj (where Xi ⊆ li \ {A}, Xj ⊆ lj \ {A}, li ≠ lj):
    at most `(ordinaryLines P).card` pairs `(xi, xj) ∈ Xi × Xj` span an ordinary line of `P`. -/
lemma card_ordinary_pairs_le {P : Finset RP2} {li lj : RP2} (hij : li ≠ lj)
    {Xi Xj : Finset RP2}
    (hXi : ∀ x ∈ Xi, x ∈ P ∧ incident x li ∧ x ≠ meet li lj)
    (hXj : ∀ x ∈ Xj, x ∈ P ∧ incident x lj ∧ x ≠ meet li lj) :
    ((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).card ≤ (ordinaryLines P).card := by
  have hinj : Set.InjOn (fun p : RP2 × RP2 => join p.1 p.2)
      (((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)) : Set (RP2 × RP2)) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    have hp1' := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
    have hp2' := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
    have h1ne : p1.1 ≠ p1.2 := fun h => (hXi p1.1 hp1'.1).2.2 (meet_unique hij (hXi p1.1 hp1'.1).2.1 (h ▸ (hXj p1.2 hp1'.2).2.1))
    have h2ne : p2.1 ≠ p2.2 := fun h => (hXi p2.1 hp2'.1).2.2 (meet_unique hij (hXi p2.1 hp2'.1).2.1 (h ▸ (hXj p2.2 hp2'.2).2.1))
    have hjl1 : join p1.1 p1.2 ≠ li := fun h => (hXj p1.2 hp1'.2).2.2 (meet_unique hij (h ▸ incident_join_right h1ne) (hXj p1.2 hp1'.2).2.1)
    have hjl2 : join p1.1 p1.2 ≠ lj := fun h => (hXi p1.1 hp1'.1).2.2 (meet_unique hij (hXi p1.1 hp1'.1).2.1 (h ▸ incident_join_left h1ne))
    have hx1 : p1.1 = p2.1 :=
      (meet_unique hjl1 (incident_join_left h1ne) (hXi p1.1 hp1'.1).2.1).trans
        (meet_unique hjl1 (heq ▸ incident_join_left h2ne) (hXi p2.1 hp2'.1).2.1).symm
    have hx2 : p1.2 = p2.2 :=
      (meet_unique hjl2 (incident_join_right h1ne) (hXj p1.2 hp1'.2).2.1).trans
        (meet_unique hjl2 (heq ▸ incident_join_right h2ne) (hXj p2.2 hp2'.2).2.1).symm
    exact Prod.ext hx1 hx2
  calc ((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).card
      = (((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).image (fun p => join p.1 p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (ordinaryLines P).card := Finset.card_le_card (fun l hl => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
        exact (Finset.mem_filter.mp hp).2)

/-- Every non-ordinary pair `(xi, xj) ∈ Xi × Xj` has `join xi xj` meeting some `lk ∈ L \ {li, lj}`
    in a point of `P` away from the three triangle vertices. -/
lemma exists_third_line_of_nonordinary {P L : Finset RP2}
    (hcov : ∀ p ∈ P, ∃ l ∈ L, incident p l)
    {li lj : RP2} (hij : li ≠ lj) {xi xj : RP2}
    (hxiP : xi ∈ P) (hxi_l : incident xi li) (hxi_A : xi ≠ meet li lj)
    (hxjP : xj ∈ P) (hxj_l : incident xj lj) (hxj_A : xj ≠ meet li lj)
    (hno : join xi xj ∉ ordinaryLines P) :
    ∃ lk ∈ L, lk ≠ li ∧ lk ≠ lj ∧ ∃ xk ∈ P, incident xk lk ∧ incident xk (join xi xj) ∧
      xk ≠ meet li lj ∧ xk ≠ meet lj lk ∧ xk ≠ meet lk li := by
  have hxij : xi ≠ xj := fun h => hxi_A (meet_unique hij hxi_l (h ▸ hxj_l))
  have hj_mem : join xi xj ∈ linesOf P :=
    Finset.mem_image.mpr ⟨(xi, xj), Finset.mem_offDiag.mpr ⟨hxiP, hxjP, hxij⟩, rfl⟩
  have hj_ge2 : 2 ≤ (linePoints P (join xi xj)).card := two_le_card_linePoints hj_mem
  have hj_ne2 : (linePoints P (join xi xj)).card ≠ 2 := fun h =>
    hno (Finset.mem_filter.mpr ⟨hj_mem, h⟩)
  have hj_ge3 : 3 ≤ (linePoints P (join xi xj)).card := by omega
  have hsub : {xi, xj} ⊆ linePoints P (join xi xj) := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hxiP, incident_join_left hxij⟩
    · exact Finset.mem_filter.mpr ⟨hxjP, incident_join_right hxij⟩
  have hsdiff_pos : 0 < ((linePoints P (join xi xj)) \ {xi, xj}).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxij]; omega
  obtain ⟨xk, hxk⟩ := Finset.card_pos.mp hsdiff_pos
  have hxk_lp := (Finset.mem_sdiff.mp hxk).1
  have hxk_ne := (Finset.mem_sdiff.mp hxk).2
  have hxkP : xk ∈ P := (Finset.mem_filter.mp hxk_lp).1
  have hxk_j : incident xk (join xi xj) := (Finset.mem_filter.mp hxk_lp).2
  have hxk_xi : xk ≠ xi := fun h => hxk_ne (by simp [h])
  have hxk_xj : xk ≠ xj := fun h => hxk_ne (by simp [h])
  have hjl_li : join xi xj ≠ li := fun h => hxj_A (meet_unique hij (h ▸ incident_join_right hxij) hxj_l)
  have hjl_lj : join xi xj ≠ lj := fun h => hxi_A (meet_unique hij hxi_l (h ▸ incident_join_left hxij))
  have hxk_not_li : ¬ incident xk li := fun h =>
    hxk_xi ((meet_unique hjl_li hxk_j h).trans (meet_unique hjl_li (incident_join_left hxij) hxi_l).symm)
  have hxk_not_lj : ¬ incident xk lj := fun h =>
    hxk_xj ((meet_unique hjl_lj hxk_j h).trans (meet_unique hjl_lj (incident_join_right hxij) hxj_l).symm)
  obtain ⟨lk, hlkL, hxk_lk⟩ := hcov xk hxkP
  have hki : lk ≠ li := fun h => hxk_not_li (h ▸ hxk_lk)
  have hkj : lk ≠ lj := fun h => hxk_not_lj (h ▸ hxk_lk)
  refine ⟨lk, hlkL, hki, hkj, xk, hxkP, hxk_lk, hxk_j, ?_, ?_, ?_⟩
  · intro h; exact hxk_not_li (h ▸ incident_meet_left hij)
  · intro h; exact hxk_not_lj (h ▸ incident_meet_left hkj.symm)
  · intro h; exact hxk_not_li (h ▸ incident_meet_right hki)

/-- Green-Tao Lemma 6.11: If `P` lies on `L` (not all concurrent), each `l ∈ L` has `>= ε * n` points,
    and `m, ε⁻¹, 2^20000` are small compared to `n`, then either `P` spans `>= ε^2 * n^2 / 8` ordinary lines,
    or two distinct lines `li, lj ∈ L` each contain a ratio grid of size `>= ε^4 * n / (16384 * m^2)`. -/
theorem lemma_6_11 {P L : Finset RP2} {ε : ℝ}
    (hε : 0 < ε) (hcov : ∀ p ∈ P, ∃ l ∈ L, incident p l)
    (hnc : ∀ O : RP2, ¬ ∀ l ∈ L, incident O l)
    (hline : ∀ l ∈ L, ε * (P.card : ℝ) ≤ (linePoints P l).card)
    (hm_n : (L.card : ℝ) ^ 10000 ≤ (P.card : ℝ))
    (hε_n : ε⁻¹ ^ 10000 ≤ (P.card : ℝ))
    (hn_big : (2 : ℝ) ^ 20000 ≤ (P.card : ℝ)) :
    ε ^ 2 * (P.card : ℝ) ^ 2 / 8 ≤ (ordinaryLines P).card ∨
    ∃ li ∈ L, ∃ lj ∈ L, li ≠ lj ∧
      (∃ q1 q2 Xi, Xi ⊆ linePoints P li ∧ IsRatioGrid P.card li q1 q2 Xi ∧
        ε ^ 4 / (16384 * (L.card : ℝ) ^ 2) * (P.card : ℝ) ≤ Xi.card) ∧
      (∃ r1 r2 Xj, Xj ⊆ linePoints P lj ∧ IsRatioGrid P.card lj r1 r2 Xj ∧
        ε ^ 4 / (16384 * (L.card : ℝ) ^ 2) * (P.card : ℝ) ≤ Xj.card) := by
  by_cases hord : ε ^ 2 * (P.card : ℝ) ^ 2 / 8 ≤ (ordinaryLines P).card
  · exact Or.inl hord
  right
  push Not at hord
  set n := P.card
  set m := L.card
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 20000).trans hn_big
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < n := by linarith only [hn1]
    exact_mod_cast this
  obtain ⟨li, hliL, lj, hljL, hij, hord_meet⟩ := dual_sylvester_gallai L hnc
  have hm_ge2 : 2 ≤ m := by
    have hsub : ({li, lj} : Finset RP2) ⊆ L := by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rw [Finset.card_pair hij] at this; exact this
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set A := meet li lj
  let Xi := (linePoints P li).erase A
  let Xj := (linePoints P lj).erase A
  have hεn_ge2 : 2 ≤ ε * (n : ℝ) := by
    have h1 : (2 : ℝ) * ε⁻¹ ≤ (n : ℝ) := by
      have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
        (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_big
      have := mul_pow_le_of_le_pow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ ε⁻¹)
        (by norm_num : (0 : ℝ) ≤ 1) hn1 (by omega : 0 < 10000) h2k hε_n
        (by simpa using hn1) (pa := 1) (pb := 1) (pc := 0) (by omega)
      simpa using this
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
    rwa [← mul_assoc, mul_comm ε 2, mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), mul_one] at h2
  have hXi_card : (ε / 2) * (n : ℝ) ≤ Xi.card := by
    have h1 : ε * (n : ℝ) ≤ (linePoints P li).card := hline li hliL
    have h2 : (linePoints P li).card - 1 ≤ Xi.card := Finset.pred_card_le_card_erase
    have h3 : (linePoints P li).card ≤ Xi.card + 1 := by omega
    have h3R : ((linePoints P li).card : ℝ) ≤ Xi.card + 1 := by exact_mod_cast h3
    linarith only [h1, h3R, hεn_ge2]
  have hXj_card : (ε / 2) * (n : ℝ) ≤ Xj.card := by
    have h1 : ε * (n : ℝ) ≤ (linePoints P lj).card := hline lj hljL
    have h2 : (linePoints P lj).card - 1 ≤ Xj.card := Finset.pred_card_le_card_erase
    have h3 : (linePoints P lj).card ≤ Xj.card + 1 := by omega
    have h3R : ((linePoints P lj).card : ℝ) ≤ Xj.card + 1 := by exact_mod_cast h3
    linarith only [h1, h3R, hεn_ge2]
  let Γall := (Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∉ ordinaryLines P)
  have hΓall_card : ε ^ 2 * (n : ℝ) ^ 2 / 8 ≤ Γall.card := by
    have hord_le : ((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).card ≤ (ordinaryLines P).card :=
      card_ordinary_pairs_le hij
        (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1,
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2, Finset.ne_of_mem_erase hx⟩)
        (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1,
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2, Finset.ne_of_mem_erase hx⟩)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Xi ×ˢ Xj) (fun p => join p.1 p.2 ∈ ordinaryLines P)
    rw [Finset.card_product] at hsplit
    have hprod : ε ^ 2 * (n : ℝ) ^ 2 / 4 ≤ (Xi.card : ℝ) * Xj.card := by
      have := mul_le_mul hXi_card hXj_card (by positivity) (by positivity)
      linarith only [this]
    have hsplitR : (((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).card : ℝ) + Γall.card =
        (Xi.card : ℝ) * Xj.card := by exact_mod_cast hsplit
    have hord_leR : (((Xi ×ˢ Xj).filter (fun p => join p.1 p.2 ∈ ordinaryLines P)).card : ℝ) ≤ (ordinaryLines P).card := by
      exact_mod_cast hord_le
    linarith only [hord, hprod, hsplitR, hord_leR]
  let Lrest := (L.erase li).erase lj
  let Γk : RP2 → Finset (RP2 × RP2) := fun lk =>
    Γall.filter (fun p => ∃ xk ∈ P, incident xk lk ∧ incident xk (join p.1 p.2) ∧
      xk ≠ A ∧ xk ≠ meet lj lk ∧ xk ≠ meet lk li)
  have hcovΓ : Γall ⊆ Lrest.biUnion Γk := by
    intro p hp
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp_no := (Finset.mem_filter.mp hp).2
    have h1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp_prod.1)
    have h2 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp_prod.2)
    obtain ⟨lk, hlkL, hki, hkj, xk, hxkP, hxk_lk, hxk_j, hxkA, hxkB, hxkC⟩ :=
      exists_third_line_of_nonordinary hcov hij h1.1 h1.2 (Finset.ne_of_mem_erase hp_prod.1)
        h2.1 h2.2 (Finset.ne_of_mem_erase hp_prod.2) hp_no
    refine Finset.mem_biUnion.mpr ⟨lk, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hlkL⟩⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp, xk, hxkP, hxk_lk, hxk_j, hxkA, hxkB, hxkC⟩
  have hsum_le : Γall.card ≤ ∑ lk ∈ Lrest, (Γk lk).card :=
    (Finset.card_le_card hcovΓ).trans Finset.card_biUnion_le
  have hLrest_ne : Lrest.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_le
    have hpos : (0 : ℝ) < ε ^ 2 * (n : ℝ) ^ 2 / 8 := by positivity
    have h0 : (Γall.card : ℝ) ≤ 0 := by exact_mod_cast hsum_le
    linarith only [hΓall_card, hpos, h0]
  obtain ⟨lk, hlk_rest, hlk_max⟩ := Finset.exists_max_image Lrest (fun lk => (Γk lk).card) hLrest_ne
  have hlk_card : (ε ^ 2 / (8 * (m : ℝ))) * (n : ℝ) ^ 2 ≤ (Γk lk).card := by
    have h1 : Γall.card ≤ Lrest.card * (Γk lk).card := by
      calc Γall.card ≤ ∑ l ∈ Lrest, (Γk l).card := hsum_le
        _ ≤ ∑ _l ∈ Lrest, (Γk lk).card := Finset.sum_le_sum (fun l hl => hlk_max l hl)
        _ = Lrest.card * (Γk lk).card := by rw [Finset.sum_const, smul_eq_mul]
    have hLle : Lrest.card ≤ m :=
      (Finset.card_erase_le).trans Finset.card_erase_le
    have h2 : Γall.card ≤ m * (Γk lk).card := h1.trans (Nat.mul_le_mul_right _ hLle)
    have h2R : (Γall.card : ℝ) ≤ (m : ℝ) * (Γk lk).card := by exact_mod_cast h2
    have h3 : ε ^ 2 * (n : ℝ) ^ 2 / 8 ≤ (m : ℝ) * (Γk lk).card := hΓall_card.trans h2R
    have h4 := (div_le_iff₀ hm_pos).mpr (by linarith only [h3] : ε ^ 2 * (n : ℝ) ^ 2 / 8 ≤ (Γk lk).card * (m : ℝ))
    linarith only [h4, show ε ^ 2 * (n : ℝ) ^ 2 / 8 / (m : ℝ) = ε ^ 2 / (8 * (m : ℝ)) * (n : ℝ) ^ 2 by ring]
  have hkj : lk ≠ lj := Finset.ne_of_mem_erase hlk_rest
  have hki : lk ≠ li := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hlk_rest)
  have hlkL : lk ∈ L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hlk_rest)
  have hnc_k : ¬ incident A lk := fun h => by
    rcases hord_meet lk hlkL h with rfl | rfl
    · exact hki rfl
    · exact hkj rfl
  let Xi0 := Xi.erase (meet lk li)
  let Xj0 := Xj.erase (meet lj lk)
  let Xk0 := ((linePoints P lk).erase (meet lj lk)).erase (meet lk li)
  let Γ0 := (Γk lk).filter (fun p => p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)
  have hδ_pos : 0 < ε ^ 2 / (16 * (m : ℝ)) := by positivity
  have hΓ0_card : (ε ^ 2 / (16 * (m : ℝ))) * (n : ℝ) ^ 2 ≤ Γ0.card := by
    have hbad : ((Γk lk).filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk))).card ≤ 2 * n := by
      have hsub : (Γk lk).filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)) ⊆
          ({meet lk li} ×ˢ Xj) ∪ (Xi ×ˢ {meet lj lk}) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpΓ, hnot⟩
        have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpΓ).1).1
        by_cases h1 : p.1 = meet lk li
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨by simp [h1], hp_prod.2⟩)
        · have h2 : p.2 = meet lj lk := by by_contra h2; exact hnot ⟨h1, h2⟩
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hp_prod.1, by simp [h2]⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one] at hle
      have hXi_le : Xi.card ≤ n := (Finset.card_erase_le).trans (Finset.card_filter_le _ _)
      have hXj_le : Xj.card ≤ n := (Finset.card_erase_le).trans (Finset.card_filter_le _ _)
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := Γk lk) (fun p => p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk)
    have hsplitR : (Γ0.card : ℝ) + (((Γk lk).filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk))).card : ℝ) = (Γk lk).card := by
      exact_mod_cast hsplit
    have hbadR : (((Γk lk).filter (fun p => ¬ (p.1 ≠ meet lk li ∧ p.2 ≠ meet lj lk))).card : ℝ) ≤ 2 * n := by exact_mod_cast hbad
    have h32m : 32 * (m : ℝ) * ε⁻¹ ^ 2 ≤ (n : ℝ) := by
      have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
        (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_big
      have hmul := mul_pow_le_of_le_pow (by norm_num : (0 : ℝ) ≤ 2) (by positivity) (by positivity)
        hn1 (by omega : 0 < 10000) h2k hm_n hε_n (pa := 5) (pb := 1) (pc := 2) (by omega)
      linarith only [hmul, show (2 : ℝ) ^ 5 * (m : ℝ) ^ 1 * ε⁻¹ ^ 2 = 32 * (m : ℝ) * ε⁻¹ ^ 2 by ring]
    have h2n_le : 2 * (n : ℝ) ≤ (ε ^ 2 / (16 * (m : ℝ))) * (n : ℝ) ^ 2 := by
      have h1 : 32 * (m : ℝ) ≤ ε ^ 2 * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left h32m (by positivity : (0 : ℝ) ≤ ε ^ 2)
        have hc : ε ^ 2 * (32 * (m : ℝ) * ε⁻¹ ^ 2) = 32 * (m : ℝ) := by field_simp [ne_of_gt hε]
        linarith only [this, hc]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) / (16 * (m : ℝ)))
      have hc1 : 32 * (m : ℝ) * ((n : ℝ) / (16 * (m : ℝ))) = 2 * (n : ℝ) := by field_simp [ne_of_gt hm_pos]; ring
      have hc2 : ε ^ 2 * (n : ℝ) * ((n : ℝ) / (16 * (m : ℝ))) = ε ^ 2 / (16 * (m : ℝ)) * (n : ℝ) ^ 2 := by ring
      linarith only [h2, hc1, hc2]
    have hhalf : ε ^ 2 / (8 * (m : ℝ)) * (n : ℝ) ^ 2 = 2 * (ε ^ 2 / (16 * (m : ℝ)) * (n : ℝ) ^ 2) := by ring
    linarith only [hlk_card, hsplitR, hbadR, h2n_le, hhalf]
  have hδ_n : (1024 * ((ε ^ 2 / (16 * (m : ℝ))) / 4)⁻¹ ^ 11) ^ 10 ≤ (n : ℝ) := by
    have hinv : ((ε ^ 2 / (16 * (m : ℝ))) / 4)⁻¹ = (2 : ℝ) ^ 6 * (m : ℝ) ^ 1 * ε⁻¹ ^ 2 := by
      field_simp [ne_of_gt hε, ne_of_gt hm_pos]; norm_num
    have heq : (1024 * ((ε ^ 2 / (16 * (m : ℝ))) / 4)⁻¹ ^ 11) ^ 10 =
        (2 : ℝ) ^ 760 * (m : ℝ) ^ 110 * ε⁻¹ ^ 220 := by
      rw [hinv, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, pow_mul_pow_mul_pow]
      have h1 : (2 : ℝ) ^ 10 * ((2 : ℝ) ^ (6 * 11) * (m : ℝ) ^ (1 * 11) * ε⁻¹ ^ (2 * 11)) =
          (2 : ℝ) ^ 76 * (m : ℝ) ^ 11 * ε⁻¹ ^ 22 := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add]
      rw [h1, pow_mul_pow_mul_pow]
    rw [heq]
    have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_big
    exact mul_pow_le_of_le_pow (by norm_num) (by positivity) (by positivity) hn1 (by omega : 0 < 10000)
      h2k hm_n hε_n (pa := 760) (pb := 110) (pc := 220) (by omega)
  obtain ⟨Xi', hXi'sub, Xj', hXj'sub, hXi'grid, hXj'grid, hXi'card, hXj'card⟩ :=
    bsg_extract_ratio_grids hn_pos hij hkj.symm hki hnc_k hδ_pos
      ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _)))
      ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _)))
      ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans (Finset.card_filter_le _ _)))
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).2,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩)
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).2,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩)
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).2,
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpΓ, h1, h2⟩
        have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpΓ).1).1
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h1, hp_prod.1⟩, Finset.mem_erase.mpr ⟨h2, hp_prod.2⟩⟩)
      hΓ0_card
      (fun p hp => by
        obtain ⟨xk, hxkP, hxk_lk, hxk_j, _, hxkB, hxkC⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact ⟨xk, Finset.mem_erase.mpr ⟨hxkC, Finset.mem_erase.mpr ⟨hxkB, Finset.mem_filter.mpr ⟨hxkP, hxk_lk⟩⟩⟩, hxk_j⟩)
      hδ_n
  have hconst : (1 / 64 : ℝ) * (ε ^ 2 / (16 * (m : ℝ))) ^ 2 * (n : ℝ) =
      ε ^ 4 / (16384 * (m : ℝ) ^ 2) * (n : ℝ) := by ring
  rw [hconst] at hXi'card hXj'card
  refine ⟨li, hliL, lj, hljL, hij,
    ⟨A, meet lk li, Xi', hXi'sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), hXi'grid, hXi'card⟩,
    ⟨A, meet lj lk, Xj', hXj'sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), hXj'grid, hXj'card⟩⟩

end Conjectures.Goldbach.GreenTao2013

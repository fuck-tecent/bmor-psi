import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.NonConcurrentLemma612
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Additive.RobustSumset

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-! ### Green-Tao Proposition 6.6 -/

set_option maxRecDepth 2000 in
/-- Green-Tao Proposition 6.6: If `P` lies on `L` (not all concurrent), each `l ∈ L` has `>= ε * n` points,
    and `m^10000 ≤ n`, `ε⁻¹^10000 ≤ n`, `2^50000 ≤ n`, then `P` spans at least
    `ε^12 * n^2 / (2^56 * m^6)` ordinary lines. -/
theorem nonconcurrent_lines_prop_6_6 {P L : Finset RP2} {ε : ℝ}
    (hε : 0 < ε) (hcov : ∀ p ∈ P, ∃ l ∈ L, incident p l)
    (hnc : ∀ O : RP2, ¬ ∀ l ∈ L, incident O l)
    (hline : ∀ l ∈ L, ε * (P.card : ℝ) ≤ (linePoints P l).card)
    (hm_n : (L.card : ℝ) ^ 10000 ≤ (P.card : ℝ))
    (hε_n : ε⁻¹ ^ 10000 ≤ (P.card : ℝ))
    (hn_big : (2 : ℝ) ^ 50000 ≤ (P.card : ℝ)) :
    ε ^ 12 * (P.card : ℝ) ^ 2 / ((2 : ℝ) ^ 56 * (L.card : ℝ) ^ 6) ≤ (ordinaryLines P).card := by
  set n := P.card
  set m := L.card
  have hn_20k : (2 : ℝ) ^ 20000 ≤ (P.card : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 20000 ≤ 50000)).trans hn_big
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 20000).trans hn_20k
  have hm_ge2 : 2 ≤ m := by
    obtain ⟨l1, hl1, l2, hl2, h12, _⟩ := dual_sylvester_gallai L hnc
    have hsub : ({l1, l2} : Finset RP2) ⊆ L := by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub; rwa [Finset.card_pair h12] at this
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hε_le1 : ε ≤ 1 := by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < m)
    have h1 : ε * (n : ℝ) ≤ (linePoints P l).card := hline l hl
    have h2 : ((linePoints P l).card : ℝ) ≤ n := by exact_mod_cast Finset.card_filter_le _ _
    nlinarith only [h1, h2, hn1]
  rcases lemma_6_11 hε hcov hnc hline hm_n hε_n hn_20k with hord | ⟨li0, hli0L, lj0, hlj0L, hij0, hgrid_i0, hgrid_j0⟩
  · have h1 : ε ^ 12 ≤ ε ^ 2 := by
      have : ε ^ 10 ≤ 1 := pow_le_one₀ (le_of_lt hε) hε_le1
      nlinarith only [this, show (0 : ℝ) ≤ ε ^ 2 by positivity, show ε ^ 12 = ε ^ 2 * ε ^ 10 by ring]
    have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ 56 * (m : ℝ) ^ 6 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
      nlinarith only [hm6, show (8 : ℝ) ≤ (2 : ℝ) ^ 56 by norm_num]
    have h3 : ε ^ 12 / ((2 : ℝ) ^ 56 * (m : ℝ) ^ 6) ≤ ε ^ 2 / 8 :=
      div_le_div₀ (by positivity) h1 (by norm_num) h2
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    linarith only [hord, h4, show ε ^ 12 / ((2 : ℝ) ^ 56 * (m : ℝ) ^ 6) * (n : ℝ) ^ 2 =
      ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 56 * (m : ℝ) ^ 6) by ring]
  let isMG : RP2 × Finset RP2 → Prop := fun lX =>
    lX.1 ∈ L ∧ lX.2 ⊆ linePoints P lX.1 ∧ ∃ q1 q2, IsMultiGrid n lX.1 q1 q2 lX.2
  let MGs := (L ×ˢ P.powerset).filter isMG
  obtain ⟨q10, q20, Xi0, hXi0_sub, hXi0_grid, hXi0_card⟩ := hgrid_i0
  obtain ⟨r10, r20, Xj0, hXj0_sub, hXj0_grid, hXj0_card⟩ := hgrid_j0
  have hMGs_ne : MGs.Nonempty := ⟨(li0, Xi0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hli0L,
    Finset.mem_powerset.mpr (hXi0_sub.trans (Finset.filter_subset _ _))⟩,
    hli0L, hXi0_sub, q10, q20, isMultiGrid_of_isRatioGrid (by exact_mod_cast hn1) hXi0_grid⟩⟩
  obtain ⟨⟨li, Xi⟩, hliXi_mem, hliXi_max⟩ := Finset.exists_max_image MGs (fun lX => lX.2.card) hMGs_ne
  obtain ⟨hliL, hXi_lp, q1, q2, hXi_mg⟩ := (Finset.mem_filter.mp hliXi_mem).2
  have hXi_ge_Xi0 : Xi0.card ≤ Xi.card := hliXi_max (li0, Xi0) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hli0L,
    Finset.mem_powerset.mpr (hXi0_sub.trans (Finset.filter_subset _ _))⟩,
    hli0L, hXi0_sub, q10, q20, isMultiGrid_of_isRatioGrid (by exact_mod_cast hn1) hXi0_grid⟩)
  have hex_lj : ∃ lj ∈ L, li ≠ lj ∧ ∃ r1 r2 Xj, Xj ⊆ linePoints P lj ∧
      IsMultiGrid n lj r1 r2 Xj ∧ ε ^ 4 / (16384 * (m : ℝ) ^ 2) * (n : ℝ) ≤ Xj.card := by
    by_cases h : li = li0
    · exact ⟨lj0, hlj0L, h ▸ hij0, r10, r20, Xj0, hXj0_sub, isMultiGrid_of_isRatioGrid (by exact_mod_cast hn1) hXj0_grid, hXj0_card⟩
    · exact ⟨li0, hli0L, h, q10, q20, Xi0, hXi0_sub, isMultiGrid_of_isRatioGrid (by exact_mod_cast hn1) hXi0_grid, hXi0_card⟩
  obtain ⟨lj, hljL, hij, r1, r2, Xj, hXj_lp, hXj_mg, hXj_card⟩ := hex_lj
  set ε0 : ℝ := ε ^ 4 / (16384 * (m : ℝ) ^ 2)
  set ε' : ℝ := ε0 / 2
  have hε0_pos : 0 < ε0 := by positivity
  have hε'_pos : 0 < ε' := by positivity
  have hε'_n : ε'⁻¹ ^ 1000 ≤ (n : ℝ) := by
    have hinv : ε'⁻¹ = ((2 : ℝ) ^ 5) ^ 3 * (m : ℝ) ^ 2 * ε⁻¹ ^ 4 := by
      dsimp only [ε', ε0]; field_simp [ne_of_gt hε, ne_of_gt hm_pos]; norm_num
    rw [hinv, pow_mul_pow_mul_pow]
    have h2_5 : ((2 : ℝ) ^ 5) ^ 10000 ≤ (n : ℝ) := by rw [← pow_mul]; exact hn_big
    exact mul_pow_le_of_le_pow (by positivity) (by positivity) (by positivity) hn1
      (by omega : 0 < 10000) h2_5 hm_n hε_n (pa := 3000) (pb := 2000) (pc := 4000) (by omega)
  have hε0n_ge30 : 30 ≤ ε0 * (n : ℝ) := by
    have h1 : 30 * ε0⁻¹ ≤ (n : ℝ) := by
      have hinv : ε0⁻¹ = 16384 * (m : ℝ) ^ 2 * ε⁻¹ ^ 4 := by dsimp only [ε0]; field_simp [ne_of_gt hε, ne_of_gt hm_pos]
      rw [hinv]
      have h30c : (30 : ℝ) * 16384 ≤ (2 : ℝ) ^ 19 := by norm_num
      have h2k : (2 : ℝ) ^ 10000 ≤ (n : ℝ) := (pow_le_pow_right₀ (by norm_num) (by omega : 10000 ≤ 20000)).trans hn_20k
      have h3 := mul_pow_le_of_le_pow (by norm_num : (0 : ℝ) ≤ 2) (by positivity) (by positivity)
        hn1 (by omega : 0 < 10000) h2k hm_n hε_n (pa := 19) (pb := 2) (pc := 4) (by omega)
      nlinarith only [h30c, h3, show (0 : ℝ) ≤ (m : ℝ) ^ 2 * ε⁻¹ ^ 4 by positivity]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε0_pos)
    rwa [← mul_assoc, mul_comm ε0 30, mul_assoc, mul_inv_cancel₀ (ne_of_gt hε0_pos), mul_one] at h2
  set A := meet li lj
  let Xi' := Xi.erase A
  let Xj' := Xj.erase A
  have hXi'_card : ε' * (n : ℝ) ≤ Xi'.card := by
    have h1 : Xi.card - 1 ≤ Xi'.card := Finset.pred_card_le_card_erase
    have h2 : Xi.card ≤ Xi'.card + 1 := by omega
    have h2R : (Xi.card : ℝ) ≤ Xi'.card + 1 := by exact_mod_cast h2
    have h3 : ε0 * (n : ℝ) ≤ Xi.card := hXi0_card.trans (by exact_mod_cast hXi_ge_Xi0)
    dsimp only [ε']; linarith only [h2R, h3, hε0n_ge30]
  have hXj'_card : ε' * (n : ℝ) ≤ Xj'.card := by
    have h1 : Xj.card - 1 ≤ Xj'.card := Finset.pred_card_le_card_erase
    have h2 : Xj.card ≤ Xj'.card + 1 := by omega
    have h2R : (Xj.card : ℝ) ≤ Xj'.card + 1 := by exact_mod_cast h2
    dsimp only [ε']; linarith only [h2R, hXj_card, hε0n_ge30]
  rcases lemma_6_12 hε'_pos hij hcov (Finset.erase_subset_erase A hXi_lp) (Finset.erase_subset_erase A hXj_lp)
      (isMultiGrid_subset hXi_mg (Finset.erase_subset A Xi))
      (isMultiGrid_subset hXj_mg (Finset.erase_subset A Xj))
      hXi'_card hXj'_card hm_n hε'_n hn_20k with hord | ⟨lk, hlkL, hki, hkj, hnc_k, Xk, hXk_sub, hXk_mg, hcov_k⟩
  · have heq : ε' ^ 3 * (n : ℝ) ^ 2 / 1000 = ε ^ 12 * (n : ℝ) ^ 2 / (1000 * 32768 ^ 3 * (m : ℝ) ^ 6) := by
      dsimp only [ε', ε0]; ring
    rw [heq] at hord
    have hc : (1000 : ℝ) * 32768 ^ 3 ≤ (2 : ℝ) ^ 56 := by norm_num
    have hdiv : ε ^ 12 * (n : ℝ) ^ 2 / ((2 : ℝ) ^ 56 * (m : ℝ) ^ 6) ≤
        ε ^ 12 * (n : ℝ) ^ 2 / (1000 * 32768 ^ 3 * (m : ℝ) ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hc, show (0 : ℝ) ≤ (m : ℝ) ^ 6 by positivity])
    exact hdiv.trans hord
  exfalso
  rw [show meet li lj = A from rfl] at hnc_k
  set B := meet lj lk
  set C := meet lk li
  let Xi'' := Xi'.erase C
  let Xj'' := Xj'.erase B
  have hXi''_ge : (Xi.card : ℝ) - 2 ≤ Xi''.card := by
    have h1 : Xi.card - 1 ≤ Xi'.card := Finset.pred_card_le_card_erase
    have h2 : Xi'.card - 1 ≤ Xi''.card := Finset.pred_card_le_card_erase
    have h3 : Xi.card ≤ Xi''.card + 2 := by omega
    have h3R : (Xi.card : ℝ) ≤ Xi''.card + 2 := by exact_mod_cast h3
    linarith only [h3R]
  have hXj''_ge : (Xj.card : ℝ) - 2 ≤ Xj''.card := by
    have h1 : Xj.card - 1 ≤ Xj'.card := Finset.pred_card_le_card_erase
    have h2 : Xj'.card - 1 ≤ Xj''.card := Finset.pred_card_le_card_erase
    have h3 : Xj.card ≤ Xj''.card + 2 := by omega
    have h3R : (Xj.card : ℝ) ≤ Xj''.card + 2 := by exact_mod_cast h3
    linarith only [h3R]
  have hXi''_pos : 0 < Xi''.card := by
    have h3 : ε0 * (n : ℝ) ≤ Xi.card := hXi0_card.trans (by exact_mod_cast hXi_ge_Xi0)
    have : (0 : ℝ) < Xi''.card := by linarith only [hXi''_ge, h3, hε0n_ge30]
    exact_mod_cast this
  have hXj''_pos : 0 < Xj''.card := by
    have : (0 : ℝ) < Xj''.card := by linarith only [hXj''_ge, hXj_card, hε0n_ge30]
    exact_mod_cast this
  have hAC : A ≠ C := fun h => hnc_k (by rw [h]; exact incident_meet_left hki)
  have hAB : A ≠ B := fun h => hnc_k (by rw [h]; exact incident_meet_right hkj.symm)
  let fi : RP2 → ℝ := fun x => projRatio A C x
  let fj : RP2 → ℝ := fun x => -(projRatio A B x)⁻¹
  have hfi_inj : Set.InjOn fi (Xi'' : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    have h1 := Finset.mem_filter.mp (hXi_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx1)))
    have h2 := Finset.mem_filter.mp (hXi_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2)))
    exact projRatio_inj hAC (incident_meet_left hij) (incident_meet_right hki) h1.2 h2.2
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx1)) (Finset.ne_of_mem_erase hx1)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx2)) (Finset.ne_of_mem_erase hx2) heq
  have hfj_inj : Set.InjOn fj (Xj'' : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    have h1 := Finset.mem_filter.mp (hXj_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx1)))
    have h2 := Finset.mem_filter.mp (hXj_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2)))
    have hpr : projRatio A B x1 = projRatio A B x2 := by
      dsimp only [fj] at heq
      have hneg : (projRatio A B x1)⁻¹ = (projRatio A B x2)⁻¹ := by linarith only [heq]
      exact inv_injective hneg
    exact projRatio_inj hAB (incident_meet_right hij) (incident_meet_left hkj.symm) h1.2 h2.2
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx1)) (Finset.ne_of_mem_erase hx1)
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx2)) (Finset.ne_of_mem_erase hx2) hpr
  let U := Xi''.image fi
  let V := Xj''.image fj
  have hUc : U.card = Xi''.card := Finset.card_image_of_injOn hfi_inj
  have hVc : V.card = Xj''.card := Finset.card_image_of_injOn hfj_inj
  let Γ_raw := (Xi'' ×ˢ Xj'').filter (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))
  let Γ := Γ_raw.image (fun p => (fi p.1, fj p.2))
  have hΓc : Γ.card = Γ_raw.card := by
    refine Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq => ?_
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
    exact Prod.ext (hfi_inj h1.1 h2.1 (congrArg Prod.fst heq)) (hfj_inj h1.2 h2.2 (congrArg Prod.snd heq))
  have hΓ_sub : Γ ⊆ U ×ˢ V := by
    intro uv huv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem fi hp'.1, Finset.mem_image_of_mem fj hp'.2⟩
  have hprod_le_Xk : (Γ.image (fun uv => uv.1 * uv.2)).card ≤ Xk.card := by
    have hsub : Γ.image (fun uv => uv.1 * uv.2) ⊆ Xk.image (fun xk => projRatio B C xk) := by
      intro w hw
      obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨xk, hxk, hcoll⟩ := (Finset.mem_filter.mp hp).2
      have h1 := Finset.mem_filter.mp (hXi_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp'.1)))
      have h2 := Finset.mem_filter.mp (hXj_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp'.2)))
      have hxk_all := hXk_sub hxk
      have hmen := menelaus_projRatio hij hkj.symm hki hnc_k h1.2 h2.2
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxk_all))).2
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp'.1)) (Finset.ne_of_mem_erase hp'.1)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp'.2)) (Finset.ne_of_mem_erase hp'.2)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxk_all)) (Finset.ne_of_mem_erase hxk_all) hcoll
      refine Finset.mem_image.mpr ⟨xk, hxk, ?_⟩
      rw [hmen]; dsimp only [fi, fj]; ring
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hΓ_lb : (1 - ε' / 200) * (U.card : ℝ) * V.card ≤ Γ.card := by
    rw [hUc, hVc, hΓc]
    have huncov_sub : (Xi'' ×ˢ Xj'').filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2)) ⊆
        (Xi' ×ˢ Xj').filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2)) :=
      Finset.filter_subset_filter _ (Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    have hsplit1 := Finset.card_filter_add_card_filter_not (s := Xi' ×ˢ Xj') (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))
    have hsplit2 := Finset.card_filter_add_card_filter_not (s := Xi'' ×ˢ Xj'') (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))
    rw [Finset.card_product] at hsplit1 hsplit2
    have huncov_le : (((Xi'' ×ˢ Xj'').filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) ≤
        (ε' / 250) * (Xi'.card : ℝ) * Xj'.card := by
      have h1 : (((Xi'' ×ˢ Xj'').filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) ≤
          (((Xi' ×ˢ Xj').filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card huncov_sub
      have hsp1R : (((Xi' ×ˢ Xj').filter (fun p => ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) +
          (((Xi' ×ˢ Xj').filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) =
          (Xi'.card : ℝ) * Xj'.card := by exact_mod_cast hsplit1
      linarith only [h1, hsp1R, hcov_k]
    have hXi'_le : (Xi'.card : ℝ) ≤ (11 / 10 : ℝ) * Xi''.card := by
      have h1 : Xi'.card - 1 ≤ Xi''.card := Finset.pred_card_le_card_erase
      have h1' : Xi'.card ≤ Xi''.card + 1 := by omega
      have h1R : (Xi'.card : ℝ) ≤ Xi''.card + 1 := by exact_mod_cast h1'
      have h10 : (10 : ℝ) ≤ Xi''.card := by
        have h3 : ε0 * (n : ℝ) ≤ Xi.card := hXi0_card.trans (by exact_mod_cast hXi_ge_Xi0)
        linarith only [hXi''_ge, h3, hε0n_ge30]
      linarith only [h1R, h10]
    have hXj'_le : (Xj'.card : ℝ) ≤ (11 / 10 : ℝ) * Xj''.card := by
      have h1 : Xj'.card - 1 ≤ Xj''.card := Finset.pred_card_le_card_erase
      have h1' : Xj'.card ≤ Xj''.card + 1 := by omega
      have h1R : (Xj'.card : ℝ) ≤ Xj''.card + 1 := by exact_mod_cast h1'
      have h10 : (10 : ℝ) ≤ Xj''.card := by linarith only [hXj''_ge, hXj_card, hε0n_ge30]
      linarith only [h1R, h10]
    have hprod_le : (Xi'.card : ℝ) * Xj'.card ≤ (121 / 100 : ℝ) * (Xi''.card : ℝ) * Xj''.card := by
      have := mul_le_mul hXi'_le hXj'_le (by positivity) (by positivity); linarith only [this]
    have hsp2R : (Γ_raw.card : ℝ) + (((Xi'' ×ˢ Xj'').filter (fun p => ¬ ∃ xk ∈ Xk, incident xk (join p.1 p.2))).card : ℝ) =
        (Xi''.card : ℝ) * Xj''.card := by exact_mod_cast hsplit2
    have h121 : (ε' / 250) * ((121 / 100 : ℝ) * (Xi''.card : ℝ) * Xj''.card) ≤ (ε' / 200) * (Xi''.card : ℝ) * Xj''.card := by
      nlinarith only [hε'_pos, show (0 : ℝ) ≤ (Xi''.card : ℝ) * Xj''.card by positivity]
    nlinarith only [huncov_le, hprod_le, hsp2R, h121, hε'_pos]
  have hU0 : (0 : ℝ) ∉ U := by
    intro h0; obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h0
    have h1 := Finset.mem_filter.mp (hXi_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    exact (projRatio_spec hAC (incident_meet_left hij) (incident_meet_right hki) h1.2
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)).1 heq
  have hV0 : (0 : ℝ) ∉ V := by
    intro h0; obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h0
    have h1 := Finset.mem_filter.mp (hXj_lp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    have hne := (projRatio_spec hAB (incident_meet_right hij) (incident_meet_left hkj.symm) h1.2
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)).1
    exact neg_ne_zero.mpr (inv_ne_zero hne) heq
  have hUle_n : (U.card : ℝ) ≤ n := by
    rw [hUc]; exact_mod_cast ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans ((Finset.card_le_card hXi_lp).trans (Finset.card_filter_le _ _))))
  have hVle_n : (V.card : ℝ) ≤ n := by
    rw [hVc]; exact_mod_cast ((Finset.card_erase_le).trans ((Finset.card_erase_le).trans ((Finset.card_le_card hXj_lp).trans (Finset.card_filter_le _ _))))
  have hU_ge : (ε' / 2) * (n : ℝ) ≤ U.card := by
    rw [hUc]; have h3 : ε0 * (n : ℝ) ≤ Xi.card := hXi0_card.trans (by exact_mod_cast hXi_ge_Xi0)
    dsimp only [ε']; linarith only [hXi''_ge, h3, hε0n_ge30]
  have hV_ge : (ε' / 2) * (n : ℝ) ≤ V.card := by
    rw [hVc]; dsimp only [ε']; linarith only [hXj''_ge, hXj_card, hε0n_ge30]
  have hrob := Additive.robust_prodset_real (Finset.card_pos.mp (hUc ▸ hXi''_pos)) (Finset.card_pos.mp (hVc ▸ hXj''_pos))
    hU0 hV0 hΓ_sub (by positivity : (0 : ℝ) ≤ ε' / 200)
    (by
      have hmax : max (U.card : ℝ) (V.card : ℝ) ≤ n := max_le hUle_n hVle_n
      have hmin : (ε' / 2) * (n : ℝ) ≤ min (U.card : ℝ) (V.card : ℝ) := le_min hU_ge hV_ge
      nlinarith only [hmax, hmin, hε'_pos])
    hΓ_lb
  have hsqrt_le : 4 * Real.sqrt (2 * (ε' / 200) * (U.card : ℝ) * V.card) ≤ (3 / 4 : ℝ) * V.card := by
    have hinside : 2 * (ε' / 200) * (U.card : ℝ) * V.card ≤ ((3 / 16 : ℝ) * V.card) ^ 2 := by
      have h1 : (ε' / 100) * (U.card : ℝ) ≤ (1 / 50 : ℝ) * V.card := by
        have h2 : ε' * (U.card : ℝ) ≤ ε' * (n : ℝ) := mul_le_mul_of_nonneg_left hUle_n (le_of_lt hε'_pos)
        linarith only [h2, hV_ge]
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg V.card)
      nlinarith only [h2, show (0 : ℝ) ≤ (V.card : ℝ) ^ 2 by positivity]
    have hs := Real.sqrt_le_sqrt hinside
    rw [Real.sqrt_sq (by positivity)] at hs
    linarith only [hs]
  have hXk_gt_Xi : (Xi.card : ℝ) < Xk.card := by
    have hXk_ge : ((Γ.image (fun uv => uv.1 * uv.2)).card : ℝ) ≤ Xk.card := by exact_mod_cast hprod_le_Xk
    have hV25 : (25 : ℝ) ≤ V.card := by rw [hVc]; linarith only [hXj''_ge, hXj_card, hε0n_ge30]
    rw [hUc] at hrob hsqrt_le
    linarith only [hrob, hsqrt_le, hXk_ge, hXi''_ge, hV25]
  have hXk_mem : (lk, Xk) ∈ MGs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlkL,
    Finset.mem_powerset.mpr (hXk_sub.trans ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))))⟩,
    hlkL, hXk_sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), B, C, hXk_mg⟩
  have hle_max : (Xk.card : ℝ) ≤ Xi.card := by exact_mod_cast hliXi_max (lk, Xk) hXk_mem
  linarith only [hXk_gt_Xi, hle_max]

end Conjectures.Goldbach.GreenTao2013

import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordLowerPrep

namespace Conjectures.Goldbach.Ford

open Finset BigOperators

noncomputable section

private lemma orderedCloseSum_nonneg' (B : List (Finset ℕ × ℝ)) (a : ℕ) :
    0 ≤ orderedCloseSum B a := by
  induction B generalizing a with
  | nil => exact Nat.cast_nonneg _
  | cons v vs ih =>
    exact sum_nonneg fun p _ => mul_nonneg (ih (a * p)) (by positivity)

private lemma prod_sum_piFinset {k : ℕ} (t : Fin k → Finset (Finset ℕ))
    (f : Fin k → Finset ℕ → ℝ) :
    ∏ r : Fin k, ∑ T ∈ t r, f r T =
      ∑ S ∈ Fintype.piFinset t, ∏ r : Fin k, f r (S r) := by
  classical
  have h1 : ∏ r : Fin k, ∑ T ∈ t r, f r T =
      ∏ r : Fin k, ∑ T : {T // T ∈ t r}, f r T.1 := by
    refine prod_congr rfl fun r _ => ?_
    exact (Finset.sum_coe_sort (t r) (f r)).symm
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun (g : ∀ r : Fin k, {T // T ∈ t r}) _ => fun r => (g r).1) ?_ ?_ ?_ ?_
  · intro g _
    exact Fintype.mem_piFinset.mpr fun r => (g r).2
  · intro g1 _ g2 _ heq
    funext r
    exact Subtype.ext (congrFun heq r)
  · intro S hS
    have hS' := Fintype.mem_piFinset.mp hS
    exact ⟨fun r => ⟨S r, hS' r⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Per-profile lower bound on `(∑ τ(a)/a)^2 / (6 * ∑ closePairs(a)/a)` for good words. -/
private lemma profile_ratio_lower {k : ℕ} [NeZero k] (J0 : ℕ) (hJ0_ge4 : 4 ≤ J0)
    (D : ℕ → Finset ℕ)
    (hD_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hD_props : ∀ j, D j ⊆ primeBin j ∧ PrimeBlockBounds (D j) (Real.log 2) (8 / (2 : ℝ) ^ j))
    (hJ1 : ∀ (I : Finset ℕ) (b : ℕ → ℕ),
      (∀ j ∈ I, J0 ≤ j ∧ b j ≤ 4 * j) →
      (Real.log 2) ^ (∑ j ∈ I, b j) / 2 ≤
        ∏ j ∈ I, ((b j).factorial : ℝ) * ∑ T ∈ (D j).powersetCard (b j), ∏ p ∈ T, (p : ℝ)⁻¹)
    (w : Fin k → Fin k) (hw : w ∈ goodWords k) :
    let Dk : Fin k → Finset ℕ := fun r => D (J0 + r.val)
    let A : Finset ℕ :=
      (Fintype.piFinset (fun r : Fin k => (Dk r).powersetCard (blockCount w r))).image
        (fun S => ∏ r : Fin k, ∏ p ∈ S r, p)
    ((2 * Real.log 2) ^ k / (96 * ∏ r : Fin k, ((blockCount w r).factorial : ℝ))) *
      (1 / cyclicProductSum (blockFactor (blockCount w)) k 0) ≤
    (∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 /
      (6 * ∑ a ∈ A, (closePairs a : ℝ) / (a : ℝ)) := by
  classical
  dsimp only
  let Dk : Fin k → Finset ℕ := fun r => D (J0 + r.val)
  let PF := Fintype.piFinset (fun r : Fin k => (Dk r).powersetCard (blockCount w r))
  let A : Finset ℕ := PF.image (fun S => ∏ r : Fin k, ∏ p ∈ S r, p)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨hw_lin, _⟩ := (mem_filter.mp hw).2
  have hb_sum : ∑ r : Fin k, blockCount w r = k := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := univ)
      (f := w) (fun _ _ => mem_univ _)
    simpa only [blockCount, card_univ, Fintype.card_fin] using h.symm
  have hDk_disj : ∀ i j : Fin k, i ≠ j → Disjoint (Dk i) (Dk j) := fun i j hne =>
    hD_disj (J0 + i.val) (J0 + j.val) (fun h => hne (Fin.ext (by omega)))
  have hDk_prime : ∀ r : Fin k, ∀ p ∈ Dk r, p.Prime := fun r p hp =>
    (hD_props (J0 + r.val)).2.1 p hp
  have hinj_PF : Set.InjOn (fun S : Fin k → Finset ℕ => ∏ r : Fin k, ∏ p ∈ S r, p) (PF : Set _) := by
    intro S1 hS1 S2 hS2 heq
    have hS1' := Fintype.mem_piFinset.mp (mem_coe.mp hS1)
    have hS2' := Fintype.mem_piFinset.mp (mem_coe.mp hS2)
    have hp1 := squarefree_profile_props hDk_disj hDk_prime (fun r => (mem_powersetCard.mp (hS1' r)).1)
    have hp2 := squarefree_profile_props hDk_disj hDk_prime (fun r => (mem_powersetCard.mp (hS2' r)).1)
    have hU_eq : (univ : Finset (Fin k)).biUnion S1 = (univ : Finset (Fin k)).biUnion S2 := by
      dsimp only at heq
      rw [← hp1.2.1, ← hp2.2.1, heq]
    funext r; ext p
    constructor
    · intro hp
      have hmem : p ∈ (univ : Finset (Fin k)).biUnion S2 := by
        rw [← hU_eq]; exact mem_biUnion.mpr ⟨r, mem_univ r, hp⟩
      obtain ⟨r', _, hpr'⟩ := mem_biUnion.mp hmem
      by_cases hrr : r' = r
      · rwa [← hrr]
      · exfalso
        exact Finset.disjoint_left.mp (hDk_disj r r' (Ne.symm hrr))
          ((mem_powersetCard.mp (hS1' r)).1 hp) ((mem_powersetCard.mp (hS2' r')).1 hpr')
    · intro hp
      have hmem : p ∈ (univ : Finset (Fin k)).biUnion S1 := by
        rw [hU_eq]; exact mem_biUnion.mpr ⟨r, mem_univ r, hp⟩
      obtain ⟨r', _, hpr'⟩ := mem_biUnion.mp hmem
      by_cases hrr : r' = r
      · rwa [← hrr]
      · exfalso
        exact Finset.disjoint_left.mp (hDk_disj r r' (Ne.symm hrr))
          ((mem_powersetCard.mp (hS2' r)).1 hp) ((mem_powersetCard.mp (hS1' r')).1 hpr')
  let facProd : ℝ := ∏ r : Fin k, ((blockCount w r).factorial : ℝ)
  have hfac_pos : 0 < facProd := prod_pos fun r _ => by exact_mod_cast Nat.factorial_pos _
  -- 1. Numerator lower bound
  have hnum_eq : ∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ) =
      (2 : ℝ) ^ k * ∏ r : Fin k, ∑ T ∈ (Dk r).powersetCard (blockCount w r), ∏ p ∈ T, (p : ℝ)⁻¹ := by
    rw [Finset.sum_image (fun a ha b hb h => hinj_PF (mem_coe.mpr ha) (mem_coe.mpr hb) h)]
    have hterm : ∀ S ∈ PF,
        (((∏ r : Fin k, ∏ p ∈ S r, p).divisors.card : ℝ) / ((∏ r : Fin k, ∏ p ∈ S r, p : ℕ) : ℝ)) =
        (2 : ℝ) ^ k * ∏ r : Fin k, ∏ p ∈ S r, (p : ℝ)⁻¹ := by
      intro S hS
      have hS' := Fintype.mem_piFinset.mp hS
      have hp := squarefree_profile_props hDk_disj hDk_prime (fun r => (mem_powersetCard.mp (hS' r)).1)
      have hcard_sum : ∑ r : Fin k, (S r).card = k := by
        calc ∑ r : Fin k, (S r).card = ∑ r : Fin k, blockCount w r :=
              sum_congr rfl fun r _ => (mem_powersetCard.mp (hS' r)).2
          _ = k := hb_sum
      rw [hp.2.2, hcard_sum, div_eq_mul_inv]
      push_cast
      simp only [prod_inv_distrib]
    rw [sum_congr rfl hterm, ← mul_sum]
    congr 1
    exact (prod_sum_piFinset (fun r => (Dk r).powersetCard (blockCount w r))
      (fun _ T => ∏ p ∈ T, (p : ℝ)⁻¹)).symm
  have hnum_low : (2 * Real.log 2) ^ k / (2 * facProd) ≤
      ∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ) := by
    rw [hnum_eq]
    have hJ1_app := hJ1 ((univ : Finset (Fin k)).image (fun r => J0 + r.val))
      (fun j => if h : j - J0 < k then blockCount w ⟨j - J0, h⟩ else 0)
      (by
        intro j hj
        obtain ⟨r, _, rfl⟩ := mem_image.mp hj
        have hsub : J0 + r.val - J0 = r.val := Nat.add_sub_cancel_left J0 r.val
        rw [dif_pos (by omega)]
        refine ⟨by omega, ?_⟩
        have hr_eq : (⟨J0 + r.val - J0, by omega⟩ : Fin k) = r := Fin.ext hsub
        rw [hr_eq]
        have := hw_lin r
        omega)
    have hinj_idx : ∀ a ∈ (univ : Finset (Fin k)), ∀ b ∈ (univ : Finset (Fin k)),
        J0 + a.val = J0 + b.val → a = b := fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel h)
    rw [Finset.sum_image hinj_idx, Finset.prod_image hinj_idx] at hJ1_app
    have hsum_b : ∑ r : Fin k, (if h : J0 + r.val - J0 < k then blockCount w ⟨J0 + r.val - J0, h⟩ else 0) = k := by
      calc ∑ r : Fin k, (if h : J0 + r.val - J0 < k then blockCount w ⟨J0 + r.val - J0, h⟩ else 0)
          = ∑ r : Fin k, blockCount w r := by
            refine sum_congr rfl fun r _ => ?_
            have hlt : J0 + r.val - J0 < k := by rw [Nat.add_sub_cancel_left]; exact r.isLt
            rw [dif_pos hlt]
            congr 1; exact Fin.ext (Nat.add_sub_cancel_left J0 r.val)
        _ = k := hb_sum
    have hprod_b : ∏ r : Fin k, (((if h : J0 + r.val - J0 < k then blockCount w ⟨J0 + r.val - J0, h⟩ else 0).factorial : ℝ) *
          ∑ T ∈ (D (J0 + r.val)).powersetCard (if h : J0 + r.val - J0 < k then blockCount w ⟨J0 + r.val - J0, h⟩ else 0),
            ∏ p ∈ T, (p : ℝ)⁻¹) =
        facProd * ∏ r : Fin k, ∑ T ∈ (Dk r).powersetCard (blockCount w r), ∏ p ∈ T, (p : ℝ)⁻¹ := by
      rw [prod_mul_distrib]
      congr 1 <;> refine prod_congr rfl fun r _ => ?_
      · have hlt : J0 + r.val - J0 < k := by rw [Nat.add_sub_cancel_left]; exact r.isLt
        rw [dif_pos hlt]
        have hr_eq : (⟨J0 + r.val - J0, hlt⟩ : Fin k) = r := Fin.ext (Nat.add_sub_cancel_left J0 r.val)
        rw [hr_eq]
      · have hlt : J0 + r.val - J0 < k := by rw [Nat.add_sub_cancel_left]; exact r.isLt
        rw [dif_pos hlt]
        have hr_eq : (⟨J0 + r.val - J0, hlt⟩ : Fin k) = r := Fin.ext (Nat.add_sub_cancel_left J0 r.val)
        rw [hr_eq]
    rw [hsum_b, hprod_b] at hJ1_app
    rw [div_le_iff₀ (by positivity), mul_pow]
    have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ1_app h2k_nn]
  -- 2. Denominator upper bound
  have hden_eq : ∑ a ∈ A, (closePairs a : ℝ) / (a : ℝ) =
      ∑ S ∈ PF, (closePairs (∏ r : Fin k, ∏ p ∈ S r, p) : ℝ) * ∏ r : Fin k, ∏ p ∈ S r, (p : ℝ)⁻¹ := by
    rw [Finset.sum_image (fun a ha b hb h => hinj_PF (mem_coe.mpr ha) (mem_coe.mpr hb) h)]
    refine sum_congr rfl fun S _ => ?_
    rw [div_eq_mul_inv]; push_cast; simp only [prod_inv_distrib]
  let u_vec (r : Fin k) : ℝ := 8 / (2 : ℝ) ^ (J0 + r.val)
  let Blist : List (Finset ℕ × ℝ) :=
    (List.finRange k).flatMap (fun r => List.replicate (blockCount w r) (Dk r, u_vec r))
  have hB_bounds : ∀ v ∈ Blist, PrimeBlockBounds v.1 (Real.log 2) v.2 := by
    intro v hv
    rw [List.mem_flatMap] at hv
    obtain ⟨r, _, hvr⟩ := hv
    rw [List.mem_replicate] at hvr
    rw [hvr.2]
    exact (hD_props (J0 + r.val)).2
  have hB_len : Blist.length = k := by
    rw [List.length_flatMap]
    have h1 : (List.finRange k).map (fun r => (List.replicate (blockCount w r) (Dk r, u_vec r)).length) =
        (List.finRange k).map (blockCount w) := by simp
    rw [h1, ← Fin.sum_univ_def, hb_sum]
  have hord_ge := orderedCloseSum_profile_ge Dk u_vec (blockCount w)
  have hord_le := ordered_prime_block_bound hlog2_pos Blist hB_bounds 1 (by decide)
  rw [hB_len] at hord_le
  have hpen_le := blockPenalty_profile_le J0 Dk (blockCount w)
  have hJ0_16 : (16 : ℝ) / (2 : ℝ) ^ J0 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 2 ^ 4 ≤ 2 ^ J0 := Nat.pow_le_pow_right (by decide) hJ0_ge4
    exact_mod_cast this
  have hk_pos : 0 < k := NeZero.pos k
  have hf0_ge1 : (1 : ℝ) ≤ cyclicProductSum (blockFactor (blockCount w)) k 0 := by
    unfold cyclicProductSum
    have hmem : k - 1 ∈ range k := mem_range.mpr (by omega)
    have hterm : ∏ i ∈ range ((k - 1) + 1), blockFactor (blockCount w) (0 + i) = 1 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      simp only [zero_add]
      rw [← Fin.prod_univ_eq_prod_range]
      simp [blockFactor, prod_div_distrib, prod_pow_eq_pow_sum, hb_sum]
    calc (1 : ℝ) = ∏ i ∈ range ((k - 1) + 1), blockFactor (blockCount w) (0 + i) := hterm.symm
      _ ≤ ∑ h ∈ range k, ∏ i ∈ range (h + 1), blockFactor (blockCount w) (0 + i) :=
          Finset.single_le_sum (f := fun h => ∏ i ∈ range (h + 1), blockFactor (blockCount w) (0 + i))
            (fun _ _ => prod_nonneg fun _ _ => by unfold blockFactor; positivity) hmem
  have hclose1 : closePairs 1 = 1 := by
    unfold closePairs
    have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    simp only [Nat.divisors_one, sum_singleton, Nat.cast_one, Real.log_one, zero_sub, abs_neg]
    rw [Finset.filter_singleton, if_pos (by simp [hlog2_nn]), Finset.card_singleton]
  have hdiv1 : (1 : ℕ).divisors.card = 1 := by simp
  rw [hclose1, hdiv1] at hord_le
  simp only [Nat.cast_one, mul_one, one_pow, one_mul] at hord_le
  have hpen_le_f0 : blockPenalty Blist ≤ cyclicProductSum (blockFactor (blockCount w)) k 0 := by
    calc blockPenalty Blist ≤ (16 / (2 : ℝ) ^ J0) * cyclicProductSum (blockFactor (blockCount w)) k 0 := hpen_le
      _ ≤ 1 * cyclicProductSum (blockFactor (blockCount w)) k 0 :=
          mul_le_mul_of_nonneg_right hJ0_16 (by linarith)
      _ = cyclicProductSum (blockFactor (blockCount w)) k 0 := one_mul _
  have hord_bound : orderedCloseSum Blist 1 ≤
      4 * (2 * Real.log 2) ^ k * cyclicProductSum (blockFactor (blockCount w)) k 0 := by
    have h1 : Real.log 2 * orderedCloseSum Blist 1 ≤
        (2 * Real.log 2) ^ k * (2 * cyclicProductSum (blockFactor (blockCount w)) k 0) := by
      have : Real.log 2 + blockPenalty Blist ≤ 2 * cyclicProductSum (blockFactor (blockCount w)) k 0 := by
        linarith
      exact hord_le.trans (mul_le_mul_of_nonneg_left this (by positivity))
    have h2 : (1 : ℝ) / 2 * orderedCloseSum Blist 1 ≤ Real.log 2 * orderedCloseSum Blist 1 :=
      mul_le_mul_of_nonneg_right hlog2_ge (orderedCloseSum_nonneg' Blist 1)
    linarith
  have hden_up : ∑ a ∈ A, (closePairs a : ℝ) / (a : ℝ) ≤
      (4 * (2 * Real.log 2) ^ k / facProd) * cyclicProductSum (blockFactor (blockCount w)) k 0 := by
    rw [hden_eq, div_mul_eq_mul_div, le_div_iff₀ hfac_pos, mul_comm _ facProd]
    exact hord_ge.trans hord_bound
  have hden_pos : 0 < ∑ a ∈ A, (closePairs a : ℝ) / (a : ℝ) := by
    have hnum_pos : 0 < ∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ) :=
      lt_of_lt_of_le (by positivity) hnum_low
    have hA_ne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at hnum_pos
      exact lt_irrefl 0 hnum_pos
    refine sum_pos (fun a ha => ?_) hA_ne
    obtain ⟨S, hS, rfl⟩ := mem_image.mp ha
    have hS' := Fintype.mem_piFinset.mp hS
    have ha_pos := (squarefree_profile_props hDk_disj hDk_prime
      (fun r => (mem_powersetCard.mp (hS' r)).1)).1
    have hcp_pos : 0 < closePairs (∏ r : Fin k, ∏ p ∈ S r, p) := by
      unfold closePairs
      have h1mem : 1 ∈ (∏ r : Fin k, ∏ p ∈ S r, p).divisors := Nat.one_mem_divisors.mpr ha_pos.ne'
      have hself : 1 ∈ (∏ r : Fin k, ∏ p ∈ S r, p).divisors.filter
          (fun e => |Real.log (1 : ℕ) - Real.log (e : ℕ)| ≤ Real.log 2) := by
        simp [h1mem, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have hrow : 0 < ((∏ r : Fin k, ∏ p ∈ S r, p).divisors.filter
          (fun e => |Real.log (1 : ℕ) - Real.log (e : ℕ)| ≤ Real.log 2)).card :=
        card_pos.mpr ⟨1, hself⟩
      exact lt_of_lt_of_le hrow
        (Finset.single_le_sum (f := fun d => ((∏ r : Fin k, ∏ p ∈ S r, p).divisors.filter
          (fun e => |Real.log (d : ℕ) - Real.log (e : ℕ)| ≤ Real.log 2)).card)
          (fun _ _ => Nat.zero_le _) h1mem)
    exact div_pos (Nat.cast_pos.mpr hcp_pos) (Nat.cast_pos.mpr ha_pos)
  have hnum_sq : ((2 * Real.log 2) ^ k / (2 * facProd)) ^ 2 ≤
      (∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnum_low 2
  calc ((2 * Real.log 2) ^ k / (96 * facProd)) * (1 / cyclicProductSum (blockFactor (blockCount w)) k 0)
      = ((2 * Real.log 2) ^ k / (2 * facProd)) ^ 2 /
          (6 * ((4 * (2 * Real.log 2) ^ k / facProd) * cyclicProductSum (blockFactor (blockCount w)) k 0)) := by
          have h2l_ne : (2 * Real.log 2) ^ k ≠ 0 := by positivity
          have hf0_ne : cyclicProductSum (blockFactor (blockCount w)) k 0 ≠ 0 := by linarith
          field_simp [hfac_pos.ne', h2l_ne, hf0_ne]; ring
    _ ≤ (∑ a ∈ A, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 /
          (6 * ∑ a ∈ A, (closePairs a : ℝ) / (a : ℝ)) := by
          apply div_le_div₀ (sq_nonneg _) hnum_sq (mul_pos (by norm_num) hden_pos)
          exact mul_le_mul_of_nonneg_left hden_up (by norm_num)

/-- Convert the Stirling-scale lower bound into the final `y^2 / logWeight y` bound. -/
private lemma stirling_to_logWeight_lower (J0 y T k : ℕ) (hy_ge : 65536 ≤ y)
    (hTy : T * T ≤ y) (hT_sqrt : y < (T + 1) ^ 2) (hT_big : 2 ^ (2 ^ (J0 + 12)) ≤ T)
    (hk_def : k = Nat.log 2 (Nat.log 2 T) - (J0 + 8)) (hk_ge2 : 2 ≤ k)
    (hmain : (y : ℝ) ^ 2 * (((2 * Real.log 2) ^ k / (192 * (k.factorial : ℝ))) * (k : ℝ) ^ (k - 1)) ≤
      24 * Real.log 2 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) * (Real.log (2 * y)) ^ 2) :
    ((1 : ℝ) / (300000 * (2 * Real.exp 1 * Real.log 2) ^ (J0 + 10))) * (y : ℝ) ^ 2 / logWeight y ≤
      ((divisorInterval (4 * y ^ 2) y).card : ℝ) := by
  let E_const : ℝ := 2 * Real.exp 1 * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hE_gt1 : 1 < E_const := by
    dsimp only [E_const]
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hE_pos : 0 < E_const := by linarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  let L2T : ℕ := Nat.log 2 T
  have hL2T_ge : 2 ^ (J0 + 12) ≤ L2T := by
    have := Nat.log_mono_right (b := 2) hT_big
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  let L2L2T : ℕ := Nat.log 2 L2T
  have hL2L2T_ge : J0 + 12 ≤ L2L2T := by
    have := Nat.log_mono_right (b := 2) hL2T_ge
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  have hL2T_pos : 0 < L2T := lt_of_lt_of_le (Nat.two_pow_pos _) hL2T_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.two_pow_pos _) hT_big
  have hk_L2 : k = L2L2T - (J0 + 8) := hk_def
  have hstirl := factorial_le_stirling k (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hEk_bound : E_const ^ k / (768 * (k : ℝ) ^ ((3 : ℝ) / 2)) ≤
      ((2 * Real.log 2) ^ k / (192 * (k.factorial : ℝ))) * (k : ℝ) ^ (k - 1) := by
    have hk32 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]
      norm_num
    have hkk : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hE_eq : E_const ^ k = (2 * Real.log 2) ^ k * (Real.exp 1) ^ k := by
      dsimp only [E_const]; rw [← mul_pow]; congr 1; ring
    rw [hk32, hE_eq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hstirl' : (k.factorial : ℝ) * (Real.exp 1) ^ k ≤ 4 * Real.sqrt (k : ℝ) * (k : ℝ) ^ k := by
      rw [div_pow] at hstirl
      have h1 := mul_le_mul_of_nonneg_right hstirl (pow_nonneg he_pos.le k)
      have h2 : (4 * Real.sqrt (k : ℝ) * ((k : ℝ) ^ k / (Real.exp 1) ^ k)) * (Real.exp 1) ^ k =
          4 * Real.sqrt (k : ℝ) * (k : ℝ) ^ k := by field_simp [he_pos.ne']
      linarith
    rw [hkk] at hstirl'
    have hnn : 0 ≤ (2 * Real.log 2) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hstirl' hnn]
  have hlog_y_ge8 : (8 : ℝ) ≤ Real.log (y : ℝ) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 16)
      (show (2 : ℝ) ^ 16 ≤ (y : ℝ) by norm_num; exact_mod_cast hy_ge)
    rw [Real.log_pow] at h1; norm_num at h1; linarith [Real.log_two_gt_d9]
  have hlog2y : Real.log (2 * (y : ℝ)) ≤ 2 * Real.log (y : ℝ) := by
    rw [Real.log_mul (by norm_num) hy_pos.ne']; linarith
  have hlog_y_le_2k : Real.log (y : ℝ) ≤ (2 : ℝ) ^ (J0 + 10) * (2 : ℝ) ^ k * Real.log 2 := by
    have hT_le_2 : T < 2 ^ (L2T + 1) := Nat.lt_pow_succ_log_self (by decide) T
    have hL2T_lt : L2T < 2 ^ (L2L2T + 1) := Nat.lt_pow_succ_log_self (by decide) L2T
    have hy_pow : y ≤ 2 ^ (2 * (L2T + 1)) := by
      have h1 : y ≤ (T + 1) ^ 2 := le_of_lt hT_sqrt
      have h2 : (T + 1) ^ 2 ≤ (2 ^ (L2T + 1)) ^ 2 := Nat.pow_le_pow_left hT_le_2 2
      rw [← pow_mul, mul_comm] at h2
      exact h1.trans h2
    have hly : Real.log (y : ℝ) ≤ (2 * (L2T + 1) : ℕ) * Real.log 2 := by
      have h1 := Real.log_le_log hy_pos (by exact_mod_cast hy_pow : (y : ℝ) ≤ ((2 : ℝ) ^ (2 * (L2T + 1))))
      rwa [Real.log_pow] at h1
    have hnat_bound : 2 * (L2T + 1) ≤ 2 ^ (J0 + 10) * 2 ^ k := by
      have h2 : 2 * (L2T + 1) ≤ 2 ^ (L2L2T + 2) := by
        calc 2 * (L2T + 1) ≤ 2 * 2 ^ (L2L2T + 1) := Nat.mul_le_mul_left 2 hL2T_lt
          _ = 2 ^ (L2L2T + 2) := by rw [show L2L2T + 2 = (L2L2T + 1) + 1 by omega, ← pow_succ']
      have h3 : L2L2T + 2 = (J0 + 10) + k := by omega
      rwa [h3, pow_add] at h2
    have hreal_bound : ((2 * (L2T + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (J0 + 10) * (2 : ℝ) ^ k := by
      exact_mod_cast hnat_bound
    exact hly.trans (mul_le_mul_of_nonneg_right hreal_bound hlog2_pos.le)
  have hk_le_loglog : (k : ℝ) ≤ Real.log (Real.log (y : ℝ)) / Real.log 2 := by
    have h2k_le : 2 ^ k ≤ L2T := by
      have h1 : k ≤ L2L2T := by omega
      exact (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 hL2T_pos.ne')
    have hL2T_log : (L2T : ℝ) * Real.log 2 ≤ Real.log (T : ℝ) := by
      have h1 : (2 : ℝ) ^ L2T ≤ (T : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hT_pos.ne'
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L2T) h1
      rwa [Real.log_pow] at h2
    have h2k_le_logy : (2 : ℝ) ^ k ≤ Real.log (y : ℝ) := by
      have h2k_R : (2 : ℝ) ^ k ≤ (L2T : ℝ) := by exact_mod_cast h2k_le
      have hTyR : (T : ℝ) ^ 2 ≤ (y : ℝ) := by exact_mod_cast (by simpa [sq] using hTy : T ^ 2 ≤ y)
      have hlogTy : 2 * Real.log (T : ℝ) ≤ Real.log (y : ℝ) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (T : ℝ) ^ 2) hTyR
        rwa [Real.log_pow] at h
      have h2k_log2 : (2 : ℝ) ^ k * Real.log 2 ≤ Real.log (T : ℝ) :=
        (mul_le_mul_of_nonneg_right h2k_R hlog2_pos.le).trans hL2T_log
      nlinarith
    have hlog2k := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_le_logy
    rw [Real.log_pow] at hlog2k
    exact (le_div_iff₀ hlog2_pos).mpr hlog2k
  have hEk_low : (Real.log (y : ℝ)) ^ (2 - fordExponent) / E_const ^ (J0 + 10) ≤ E_const ^ k := by
    have hE_log : Real.log E_const = (2 - fordExponent) * Real.log 2 := by
      dsimp only [E_const, fordExponent]
      rw [Real.log_mul (by positivity) hlog2_pos.ne', Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
        Real.log_exp]
      field_simp [hlog2_pos.ne']; ring
    have h2_sub_pos : 0 < 2 - fordExponent := by
      have := Real.log_pos hE_gt1
      rw [hE_log] at this
      nlinarith
    have hlog_ly : Real.log (Real.log (y : ℝ)) ≤ (k + (J0 + 10) : ℝ) * Real.log 2 := by
      have h1 : Real.log (y : ℝ) ≤ (2 : ℝ) ^ (k + (J0 + 10)) := by
        calc Real.log (y : ℝ) ≤ (2 : ℝ) ^ (J0 + 10) * (2 : ℝ) ^ k * Real.log 2 := hlog_y_le_2k
          _ ≤ (2 : ℝ) ^ (J0 + 10) * (2 : ℝ) ^ k * 1 :=
              mul_le_mul_of_nonneg_left hlog2_le1 (by positivity)
          _ = (2 : ℝ) ^ (k + (J0 + 10)) := by rw [mul_one, ← pow_add, add_comm]
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      exact_mod_cast h2
    have hlog_ineq : (2 - fordExponent) * Real.log (Real.log (y : ℝ)) ≤
        ((k : ℝ) + ((J0 + 10 : ℕ) : ℝ)) * Real.log E_const := by
      rw [hE_log]
      have h3 := mul_le_mul_of_nonneg_left hlog_ly h2_sub_pos.le
      push_cast at hlog_ly ⊢
      linarith
    have hexp_ineq := Real.exp_le_exp.mpr hlog_ineq
    rw [mul_comm (2 - fordExponent), ← Real.rpow_def_of_pos (by linarith : 0 < Real.log (y : ℝ)), add_mul,
      Real.exp_add, mul_comm (k : ℝ), ← Real.rpow_def_of_pos hE_pos, Real.rpow_natCast,
      mul_comm ((J0 + 10 : ℕ) : ℝ), ← Real.rpow_def_of_pos hE_pos, Real.rpow_natCast] at hexp_ineq
    exact (div_le_iff₀ (by positivity)).mpr hexp_ineq
  have hk32_up : (k : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 * (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2) := by
    have hll_pos : 0 < Real.log (Real.log (y : ℝ)) := Real.log_pos (by linarith)
    have h1 : (k : ℝ) ≤ 2 * Real.log (Real.log (y : ℝ)) := by
      have h2 : Real.log (Real.log (y : ℝ)) / Real.log 2 ≤ 2 * Real.log (Real.log (y : ℝ)) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      exact hk_le_loglog.trans h2
    calc (k : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (2 * Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hk_pos.le h1 (by norm_num)
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hll_pos.le
      _ ≤ 4 * (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hll_pos.le _)
          have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at h23; exact h23
  have hchain : (y : ℝ) ^ 2 * (E_const ^ k / (768 * (k : ℝ) ^ ((3 : ℝ) / 2))) ≤
      24 * Real.log 2 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) * (Real.log (2 * y)) ^ 2 :=
    (mul_le_mul_of_nonneg_left hEk_bound (sq_nonneg _)).trans hmain
  have hlog2y_sq : (Real.log (2 * (y : ℝ))) ^ 2 ≤ 4 * (Real.log (y : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by
      have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      linarith)) hlog2y 2
    linarith
  have hrhs_le : 24 * Real.log 2 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) * (Real.log (2 * y)) ^ 2 ≤
      96 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) * (Real.log (y : ℝ)) ^ 2 := by
    have hnn1 : 0 ≤ ((divisorInterval (4 * y ^ 2) y).card : ℝ) := Nat.cast_nonneg _
    have h1 : 24 * Real.log 2 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) ≤
        24 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) := by nlinarith
    have h2 : 0 ≤ (Real.log (2 * (y : ℝ))) ^ 2 := sq_nonneg _
    nlinarith
  have hly_pos : 0 < Real.log (y : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (y : ℝ)) := Real.log_pos (by linarith)
  have hlw_pos : 0 < logWeight (y : ℝ) := logWeight_pos (by exact_mod_cast (by omega : 16 ≤ y))
  have hlhs_ge : (y : ℝ) ^ 2 * ((Real.log (y : ℝ)) ^ (2 - fordExponent) /
      (3072 * E_const ^ (J0 + 10) * (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2))) ≤
      (y : ℝ) ^ 2 * (E_const ^ k / (768 * (k : ℝ) ^ ((3 : ℝ) / 2))) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h1 : (Real.log (y : ℝ)) ^ (2 - fordExponent) / E_const ^ (J0 + 10) /
        (768 * (4 * (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2))) ≤
        E_const ^ k / (768 * (k : ℝ) ^ ((3 : ℝ) / 2)) :=
      div_le_div₀ (by positivity) hEk_low (by positivity)
        (mul_le_mul_of_nonneg_left hk32_up (by norm_num))
    convert h1 using 1
    ring
  have hcomb : (y : ℝ) ^ 2 * ((Real.log (y : ℝ)) ^ (2 - fordExponent) /
      (3072 * E_const ^ (J0 + 10) * (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2))) ≤
      96 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) * (Real.log (y : ℝ)) ^ 2 :=
    hlhs_ge.trans (hchain.trans hrhs_le)
  have hpow_sub : (Real.log (y : ℝ)) ^ (2 - fordExponent) =
      (Real.log (y : ℝ)) ^ 2 / (Real.log (y : ℝ)) ^ fordExponent := by
    rw [Real.rpow_sub hly_pos, Real.rpow_two]
  rw [hpow_sub] at hcomb
  have hly2_pos : 0 < (Real.log (y : ℝ)) ^ 2 := sq_pos_of_pos hly_pos
  have hcancel : (y : ℝ) ^ 2 / (3072 * E_const ^ (J0 + 10) * logWeight (y : ℝ)) ≤
      96 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) := by
    apply le_of_mul_le_mul_right _ hly2_pos
    have heq : (y : ℝ) ^ 2 / (3072 * E_const ^ (J0 + 10) * logWeight (y : ℝ)) * (Real.log (y : ℝ)) ^ 2 =
        (y : ℝ) ^ 2 * ((Real.log (y : ℝ)) ^ 2 / (Real.log (y : ℝ)) ^ fordExponent /
          (3072 * E_const ^ (J0 + 10) * (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2))) := by
      unfold logWeight
      have h1 : (Real.log (y : ℝ)) ^ fordExponent ≠ 0 := (Real.rpow_pos_of_pos hly_pos _).ne'
      have h2 : (Real.log (Real.log (y : ℝ))) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hll_pos _).ne'
      have h3 : E_const ^ (J0 + 10) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    rw [heq]; exact hcomb
  change (1 / (300000 * E_const ^ (J0 + 10))) * (y : ℝ) ^ 2 / logWeight (y : ℝ) ≤ _
  rw [div_mul_eq_mul_div, one_mul, div_div]
  have hpos_den : 0 < E_const ^ (J0 + 10) * logWeight (y : ℝ) := mul_pos (pow_pos hE_pos _) hlw_pos
  have h1 : (y : ℝ) ^ 2 / (300000 * E_const ^ (J0 + 10) * logWeight (y : ℝ)) ≤
      (y : ℝ) ^ 2 / (96 * (3072 * E_const ^ (J0 + 10) * logWeight (y : ℝ))) := by
    have hden1 : 0 < 96 * (3072 * E_const ^ (J0 + 10) * logWeight (y : ℝ)) := by
      have hmul : 96 * (3072 * E_const ^ (J0 + 10) * logWeight (y : ℝ)) =
          294912 * (E_const ^ (J0 + 10) * logWeight (y : ℝ)) := by ring
      rw [hmul]; exact mul_pos (by norm_num) hpos_den
    apply div_le_div_of_nonneg_left (sq_nonneg _) hden1
    have hdiff : 300000 * E_const ^ (J0 + 10) * logWeight (y : ℝ) -
        96 * (3072 * E_const ^ (J0 + 10) * logWeight (y : ℝ)) =
        5088 * (E_const ^ (J0 + 10) * logWeight (y : ℝ)) := by ring
    linarith [mul_pos (by norm_num : (0 : ℝ) < 5088) hpos_den]
  have h2 : (y : ℝ) ^ 2 / (96 * (3072 * E_const ^ (J0 + 10) * logWeight (y : ℝ))) ≤
      ((divisorInterval (4 * y ^ 2) y).card : ℝ) := by
    rw [mul_comm (96 : ℝ), div_mul_eq_div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 96)]
    linarith [hcancel]
  exact h1.trans h2

/-- Unconditional Ford lower bound for the diagonal slice `H(4y^2, y, 2y)`. -/
theorem divisorDiagonal_lower :
    ∃ a : ℝ, 0 < a ∧ ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      a * (y : ℝ) ^ 2 / logWeight y ≤ ((divisorInterval (4 * y ^ 2) y).card : ℝ) := by
  classical
  obtain ⟨D, hD_disj, hD_props, hD_prof⟩ := exists_profile_prime_blocks
  obtain ⟨J1, hJ1⟩ := hD_prof 4
  obtain ⟨R_low, _, hdiag_base⟩ := diagonal_window_mass_lower
  let J0 : ℕ := max J1 4
  have hJ0_ge4 : 4 ≤ J0 := le_max_right _ _
  have hJ0_geJ1 : J1 ≤ J0 := le_max_left _ _
  have hJ1' : ∀ (I : Finset ℕ) (b : ℕ → ℕ),
      (∀ j ∈ I, J0 ≤ j ∧ b j ≤ 4 * j) →
      (Real.log 2) ^ (∑ j ∈ I, b j) / 2 ≤
        ∏ j ∈ I, ((b j).factorial : ℝ) * ∑ T ∈ (D j).powersetCard (b j), ∏ p ∈ T, (p : ℝ)⁻¹ :=
    fun I b hb => hJ1 I b (fun j hj => ⟨le_trans hJ0_geJ1 (hb j hj).1, (hb j hj).2⟩)
  let E_const : ℝ := 2 * Real.exp 1 * Real.log 2
  have hE_pos : 0 < E_const := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Y0 : ℕ := max (Nat.ceil R_low + 2) (max 65536 (2 ^ (2 ^ (J0 + 12))))
  let a_low : ℝ := (1 : ℝ) / (300000 * E_const ^ (J0 + 10))
  refine ⟨a_low, by positivity, Y0 ^ 2, ?_⟩
  intro y hy
  let T : ℕ := Nat.sqrt y
  have hTy : T * T ≤ y := Nat.sqrt_le y
  have hT_sqrt : y < (T + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt y
  have hT_ge_Y0 : Y0 ≤ T := Nat.le_sqrt.mpr (by simpa [sq] using hy)
  have hT_ge_R : R_low ≤ (T : ℝ) := by
    have h1 : Nat.ceil R_low ≤ T := (le_trans (by omega : Nat.ceil R_low ≤ Nat.ceil R_low + 2)
      ((le_max_left _ _).trans hT_ge_Y0))
    exact (Nat.le_ceil R_low).trans (by exact_mod_cast h1)
  have hy_ge_65536 : 65536 ≤ y := by
    have h1 : 65536 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT_ge_Y0)
    have h2 : T ≤ T * T := Nat.le_mul_self T
    omega
  have hT_big : 2 ^ (2 ^ (J0 + 12)) ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hT_ge_Y0)
  let L2T : ℕ := Nat.log 2 T
  have hL2T_ge : 2 ^ (J0 + 12) ≤ L2T := by
    have := Nat.log_mono_right (b := 2) hT_big
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  let L2L2T : ℕ := Nat.log 2 L2T
  have hL2L2T_ge : J0 + 12 ≤ L2L2T := by
    have := Nat.log_mono_right (b := 2) hL2T_ge
    rwa [Nat.log_pow (by decide : 1 < 2)] at this
  let k : ℕ := L2L2T - (J0 + 8)
  have hk_ge2 : 2 ≤ k := by omega
  haveI : NeZero k := ⟨by omega⟩
  have hL2T_pos : 0 < L2T := lt_of_lt_of_le (Nat.two_pow_pos _) hL2T_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.two_pow_pos _) hT_big
  have hpow_T : 2 ^ (2 ^ (J0 + 7 + k)) ≤ T := by
    have h1 : J0 + 7 + k ≤ L2L2T := by omega
    have h2 : 2 ^ (J0 + 7 + k) ≤ L2T :=
      (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 hL2T_pos.ne')
    exact (Nat.pow_le_pow_right (by decide) h2).trans (Nat.pow_log_le_self 2 hT_pos.ne')
  let GProf : Finset (Fin k → ℕ) := (goodWords k).image blockCount
  let Dk : Fin k → Finset ℕ := fun r => D (J0 + r.val)
  let A (b : Fin k → ℕ) : Finset ℕ :=
    (Fintype.piFinset (fun r : Fin k => (Dk r).powersetCard (b r))).image
      (fun S => ∏ r : Fin k, ∏ p ∈ S r, p)
  have hDk_disj : ∀ i j : Fin k, i ≠ j → Disjoint (Dk i) (Dk j) := fun i j hne =>
    hD_disj (J0 + i.val) (J0 + j.val) (fun h => hne (Fin.ext (by omega)))
  have hDk_prime : ∀ r : Fin k, ∀ p ∈ Dk r, p.Prime := fun r p hp =>
    (hD_props (J0 + r.val)).2.1 p hp
  have hprod_inj_all : ∀ (b1 b2 : Fin k → ℕ) (S1 S2 : Fin k → Finset ℕ),
      (∀ r, S1 r ∈ (Dk r).powersetCard (b1 r)) →
      (∀ r, S2 r ∈ (Dk r).powersetCard (b2 r)) →
      (∏ r : Fin k, ∏ p ∈ S1 r, p) = (∏ r : Fin k, ∏ p ∈ S2 r, p) →
      S1 = S2 ∧ b1 = b2 := by
    intro b1 b2 S1 S2 hS1 hS2 heq
    have hp1 := squarefree_profile_props hDk_disj hDk_prime (fun r => (mem_powersetCard.mp (hS1 r)).1)
    have hp2 := squarefree_profile_props hDk_disj hDk_prime (fun r => (mem_powersetCard.mp (hS2 r)).1)
    have hU_eq : (univ : Finset (Fin k)).biUnion S1 = (univ : Finset (Fin k)).biUnion S2 := by
      rw [← hp1.2.1, ← hp2.2.1, heq]
    have hS_eq : S1 = S2 := by
      funext r; ext p
      constructor
      · intro hp
        have hmem : p ∈ (univ : Finset (Fin k)).biUnion S2 := by
          rw [← hU_eq]; exact mem_biUnion.mpr ⟨r, mem_univ r, hp⟩
        obtain ⟨r', _, hpr'⟩ := mem_biUnion.mp hmem
        by_cases hrr : r' = r
        · rwa [← hrr]
        · exfalso
          exact Finset.disjoint_left.mp (hDk_disj r r' (Ne.symm hrr))
            ((mem_powersetCard.mp (hS1 r)).1 hp) ((mem_powersetCard.mp (hS2 r')).1 hpr')
      · intro hp
        have hmem : p ∈ (univ : Finset (Fin k)).biUnion S1 := by
          rw [hU_eq]; exact mem_biUnion.mpr ⟨r, mem_univ r, hp⟩
        obtain ⟨r', _, hpr'⟩ := mem_biUnion.mp hmem
        by_cases hrr : r' = r
        · rwa [← hrr]
        · exfalso
          exact Finset.disjoint_left.mp (hDk_disj r r' (Ne.symm hrr))
            ((mem_powersetCard.mp (hS2 r)).1 hp) ((mem_powersetCard.mp (hS1 r')).1 hpr')
    refine ⟨hS_eq, funext fun r => ?_⟩
    rw [← (mem_powersetCard.mp (hS1 r)).2, ← (mem_powersetCard.mp (hS2 r)).2, hS_eq]
  have hA_disj : (GProf : Set (Fin k → ℕ)).PairwiseDisjoint A := by
    intro b1 _ b2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨S1, hS1, rfl⟩ := mem_image.mp ha1
    obtain ⟨S2, hS2, heq⟩ := mem_image.mp ha2
    exact hne (hprod_inj_all b1 b2 S1 S2 (Fintype.mem_piFinset.mp hS1)
      (Fintype.mem_piFinset.mp hS2) heq.symm).2
  have hA_sub : ∀ b ∈ GProf, A b ⊆ Icc 1 T := by
    intro b hb a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
    obtain ⟨_, hw_exp⟩ := (mem_filter.mp hw).2
    obtain ⟨S, hS, rfl⟩ := mem_image.mp ha
    have hS' := Fintype.mem_piFinset.mp hS
    have hprops := squarefree_profile_props hDk_disj hDk_prime (fun r => (mem_powersetCard.mp (hS' r)).1)
    refine mem_Icc.mpr ⟨hprops.1, ?_⟩
    have hle_pow : ∏ r : Fin k, ∏ p ∈ S r, p ≤ 2 ^ (2 ^ (J0 + 7 + k)) := by
      have hblock : ∀ r : Fin k, ∏ p ∈ S r, p ≤ 2 ^ (blockCount w r * 2 ^ (J0 + r.val + 1)) := by
        intro r
        calc ∏ p ∈ S r, p ≤ ∏ _p ∈ S r, 2 ^ (2 ^ (J0 + r.val + 1)) := by
              refine prod_le_prod' fun p hp => ?_
              have hpBin : p ∈ primeBin (J0 + r.val) :=
                (hD_props (J0 + r.val)).1 ((mem_powersetCard.mp (hS' r)).1 hp)
              exact (mem_Ioc.mp (mem_filter.mp hpBin).1).2
          _ = (2 ^ (2 ^ (J0 + r.val + 1))) ^ (S r).card := by simp
          _ = 2 ^ (blockCount w r * 2 ^ (J0 + r.val + 1)) := by
              rw [← pow_mul, (mem_powersetCard.mp (hS' r)).2, mul_comm]
      calc ∏ r : Fin k, ∏ p ∈ S r, p
          ≤ ∏ r : Fin k, 2 ^ (blockCount w r * 2 ^ (J0 + r.val + 1)) := prod_le_prod' fun r _ => hblock r
        _ = 2 ^ (∑ r : Fin k, blockCount w r * 2 ^ (J0 + r.val + 1)) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ (2 ^ (J0 + 7 + k)) := by
            apply Nat.pow_le_pow_right (by decide)
            have hexp_eq : ∑ r : Fin k, blockCount w r * 2 ^ (J0 + r.val + 1) =
                2 ^ (J0 + 1) * ∑ r : Fin k, blockCount w r * 2 ^ r.val := by
              rw [mul_sum]
              refine sum_congr rfl fun r _ => ?_
              rw [show J0 + r.val + 1 = (J0 + 1) + r.val by omega, pow_add]; ring
            rw [hexp_eq]
            calc 2 ^ (J0 + 1) * ∑ r : Fin k, blockCount w r * 2 ^ r.val
                ≤ 2 ^ (J0 + 1) * (64 * 2 ^ k) := Nat.mul_le_mul_left _ hw_exp
              _ = 2 ^ (J0 + 7 + k) := by
                  rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add, ← pow_add]; congr 1; omega
    exact hle_pow.trans hpow_T
  have hsum_GProf :
      ((2 * Real.log 2) ^ k / (192 * (k.factorial : ℝ))) * (k : ℝ) ^ (k - 1) ≤
      ∑ b ∈ GProf, (∑ a ∈ A b, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 /
        (6 * ∑ a ∈ A b, (closePairs a : ℝ) / (a : ℝ)) := by
    have hgood_split : ∑ w ∈ goodWords k, 1 / cyclicProductSum (blockFactor (blockCount w)) k 0 =
        ∑ b ∈ GProf, ((k.factorial : ℝ) / ∏ r : Fin k, ((b r).factorial : ℝ)) *
          (1 / cyclicProductSum (blockFactor b) k 0) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := goodWords k) (t := GProf)
        (g := blockCount) (fun w hw => mem_image_of_mem _ hw)
        (fun w => 1 / cyclicProductSum (blockFactor (blockCount w)) k 0)
      rw [← hfib]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨w0, hw0, rfl⟩ := mem_image.mp hb
      have hfilt_eq : (goodWords k).filter (fun w => blockCount w = blockCount w0) =
          (univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w = blockCount w0) := by
        ext w
        simp only [mem_filter, mem_univ, true_and, goodWords]
        constructor
        · exact fun h => h.2
        · intro heq; refine ⟨?_, heq⟩
          have h0 := (mem_filter.mp hw0).2
          rwa [heq]
      rw [hfilt_eq]
      have hconst : ∑ w ∈ (univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w = blockCount w0),
          1 / cyclicProductSum (blockFactor (blockCount w)) k 0 =
          (((univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w = blockCount w0)).card : ℝ) *
            (1 / cyclicProductSum (blockFactor (blockCount w0)) k 0) := by
        rw [sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2]), sum_const, nsmul_eq_mul]
      rw [hconst]
      congr 1
      have htot_w0 : ∑ r : Fin k, blockCount w0 r = k := by
        have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := univ)
          (f := w0) (fun _ _ => mem_univ _)
        simpa only [blockCount, card_univ, Fintype.card_fin] using h.symm
      have hmult := card_words_with_blockCount k (blockCount w0) htot_w0
      have hmultR : (((univ : Finset (Fin k → Fin k)).filter (fun w => blockCount w = blockCount w0)).card : ℝ) *
          (∏ r : Fin k, ((blockCount w0 r).factorial : ℝ)) = (k.factorial : ℝ) := by
        exact_mod_cast hmult
      have hp_pos : (0 : ℝ) < ∏ r : Fin k, ((blockCount w0 r).factorial : ℝ) :=
        prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
      exact (eq_div_iff hp_pos.ne').mpr hmultR
    have hmass := goodWords_mass_lower k hk_ge2
    rw [hgood_split] at hmass
    calc ((2 * Real.log 2) ^ k / (192 * (k.factorial : ℝ))) * (k : ℝ) ^ (k - 1)
        = ((2 * Real.log 2) ^ k / (96 * (k.factorial : ℝ))) * ((1 : ℝ) / 2 * (k : ℝ) ^ (k - 1)) := by ring
      _ ≤ ((2 * Real.log 2) ^ k / (96 * (k.factorial : ℝ))) *
          ∑ b ∈ GProf, ((k.factorial : ℝ) / ∏ r : Fin k, ((b r).factorial : ℝ)) *
            (1 / cyclicProductSum (blockFactor b) k 0) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = ∑ b ∈ GProf, ((2 * Real.log 2) ^ k / (96 * ∏ r : Fin k, ((b r).factorial : ℝ))) *
            (1 / cyclicProductSum (blockFactor b) k 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
          have hpf : (∏ r : Fin k, ((b r).factorial : ℝ)) ≠ 0 :=
            (prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _).ne'
          field_simp [hkf, hpf]
      _ ≤ ∑ b ∈ GProf, (∑ a ∈ A b, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 /
            (6 * ∑ a ∈ A b, (closePairs a : ℝ) / (a : ℝ)) := by
          refine sum_le_sum fun b hb => ?_
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
          exact profile_ratio_lower J0 hJ0_ge4 D hD_disj hD_props hJ1' w hw
  have hdiag_y : (y : ℝ) ^ 2 *
      (∑ b ∈ GProf, (∑ a ∈ A b, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 /
        (6 * ∑ a ∈ A b, (closePairs a : ℝ) / (a : ℝ))) ≤
      24 * Real.log 2 * ((divisorInterval (4 * y ^ 2) y).card : ℝ) * (Real.log (2 * y)) ^ 2 := by
    apply le_trans _ (hdiag_base y T hT_ge_R hTy)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc ∑ b ∈ GProf, (∑ a ∈ A b, (a.divisors.card : ℝ) / (a : ℝ)) ^ 2 /
            (6 * ∑ a ∈ A b, (closePairs a : ℝ) / (a : ℝ))
        ≤ ∑ b ∈ GProf, ∑ a ∈ A b, windowLength a / (a : ℝ) :=
          sum_le_sum fun b hb => weighted_close_divisor_bound _ (fun a ha => (mem_Icc.mp (hA_sub b hb ha)).1)
      _ = ∑ a ∈ GProf.biUnion A, windowLength a / (a : ℝ) := (sum_biUnion hA_disj).symm
      _ ≤ ∑ a ∈ Icc 1 T, windowLength a / (a : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hA_sub)
            (fun _ _ _ => div_nonneg MeasureTheory.measureReal_nonneg (Nat.cast_nonneg _))
  exact stirling_to_logWeight_lower J0 y T k hy_ge_65536 hTy hT_sqrt hT_big rfl hk_ge2
    ((mul_le_mul_of_nonneg_left hsum_GProf (sq_nonneg _)).trans hdiag_y)

end

end Conjectures.Goldbach.Ford

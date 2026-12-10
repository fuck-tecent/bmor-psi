import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs
import Conjectures.Goldbach.KcShiftCor112LargeShiftV2.Defs

/-!
Counting facts for Corollary 1.12: the small primes of one multiplier, the comparison of the
weighted count `Rw` with the unweighted count above `x / (log x) ^ 3`, the size of a multiplier.
The two first proofs are adapted from the verified module `KcShiftAlmostEveryMultiplier`.
-/

namespace KcC112

open Finset

private lemma cnt_lo_card_le_aux {x u₀ : ℝ} {N : ℤ} {a : ℕ} (ha : 1 ≤ a) (hu₀ : 0 ≤ u₀) :
    (((@Finset.filter ℕ
      (fun p : ℕ => (p : ℝ) < u₀) (Classical.decPred _)
      (@Finset.filter ℕ
        (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))).card) : ℝ) ≤
      (u₀ + (N.natAbs : ℝ)) / (a : ℝ) + 1 := by
  classical
  let S := @Finset.filter ℕ
    (fun p : ℕ => (p : ℝ) < u₀) (Classical.decPred _)
    (@Finset.filter ℕ
      (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
      (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
  let Q := Finset.range (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) + 1)
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hsub : S ⊆ Q.image (fun q : ℕ => ((a : ℤ) * (q : ℤ) + N).toNat) := by
    intro p hp
    simp only [S, mem_filter] at hp
    obtain ⟨⟨_, _, q, _, hEq⟩, hplt⟩ := hp
    rw [mem_image]
    refine ⟨q, ?_, ?_⟩
    · rw [mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ ha0]
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q : ℝ) := by exact_mod_cast hEq
      have hNle : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact neg_le_abs _
      linarith [hplt]
    · have hpZ : (a : ℤ) * (q : ℤ) + N = (p : ℤ) := by omega
      rw [hpZ]; exact Int.toNat_natCast p
  have hcard : S.card ≤ Q.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  have hcardR : (S.card : ℝ) ≤ (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfl : (Nat.floor ((u₀ + (N.natAbs : ℝ)) / (a : ℝ)) : ℝ) ≤ (u₀ + (N.natAbs : ℝ)) / (a : ℝ) :=
    Nat.floor_le (by positivity)
  linarith

private lemma Rw_between_cnt_hi_aux {x u₀ M δ_log : ℝ} {N : ℤ} {a : ℕ}
    (hx : Real.exp 4 ≤ x) (ha1 : 1 ≤ a) (haM : (a : ℝ) ≤ (Real.log x) ^ M)
    (hM0 : 0 ≤ M) (hu₀_eq : u₀ = x / (Real.log x) ^ 3)
    (hN_small : (N.natAbs : ℝ) ≤ u₀ / 2)
    (hL_large : 2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ Real.log 2 ≤ Real.log (Real.log x))
    (hδ_eq : δ_log = (M + 8) * Real.log (Real.log x) / Real.log x)
    (hδ_half : δ_log ≤ 1 / 2) :
    let L := Real.log x
    let cnt_hi := @Finset.filter ℕ
      (fun p : ℕ => u₀ ≤ (p : ℝ)) (Classical.decPred _)
      (@Finset.filter ℕ
        (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        (Classical.decPred _) (Finset.range (Nat.floor x + 1)))
    let Rw_hi := ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
    (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ) ≤ Rw_hi ∧
      Rw_hi ≤ (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) := by
  classical
  intro L cnt_hi Rw_hi
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  have hL4 : 4 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 < L := by linarith
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hu₀_pos : 0 < u₀ := by rw [hu₀_eq]; positivity
  -- Show Rw_hi = ∑ p ∈ cnt_hi, (inner sum over q)
  have hsub_rng : cnt_hi ⊆ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) := by
    intro p hp
    simp only [cnt_hi, mem_filter] at hp
    have h1 := hp.1.1
    rw [mem_range] at h1 ⊢
    have hfl : Nat.floor x ≤ Nat.floor (x + (N.natAbs : ℝ)) :=
      Nat.floor_mono (by linarith [Nat.cast_nonneg (α := ℝ) N.natAbs])
    omega
  have hRw_eq : Rw_hi = ∑ p ∈ cnt_hi,
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0 := by
    dsimp only [Rw_hi]
    symm
    refine Finset.sum_subset hsub_rng ?_
    intro p _ hp_not
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro hcond
    apply hp_not
    simp only [cnt_hi, mem_filter, mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hcond.2.2.2.1), hcond.1, ⟨q, hcond.2.1, hcond.2.2.2.2⟩⟩,
      hcond.2.2.1⟩
  have hterm_bounds : ∀ p ∈ cnt_hi,
      (1 - δ_log) * L ^ 2 ≤
        (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ∧
      (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        (1 + δ_log) * L ^ 2 := by
    intro p hp
    simp only [cnt_hi, mem_filter] at hp
    obtain ⟨⟨hp_rng, hpP, q₀, hq₀P, hEq⟩, hp_lo⟩ := hp
    have hp_hi : (p : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Nat.lt_succ_iff.mp (mem_range.mp hp_rng))
    have hq₀_mem : q₀ ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1) := by
      rw [mem_range]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q₀ : ℝ) := by exact_mod_cast hEq
      have hNle : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
        have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← habs]; exact neg_le_abs _
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hq0nn : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg _
      nlinarith only [hEqR, hNle, hp_hi, ha1R, hq0nn]
    have hsum_single : (∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u₀ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) = Real.log (p : ℝ) * Real.log (q₀ : ℝ) := by
      rw [Finset.sum_eq_single q₀]
      · rw [ite_eq_left ⟨hpP, hq₀P, hp_lo, hp_hi, hEq⟩]
      · intro q _ hqne
        rw [ite_eq_right]
        intro hc
        have heq_a : (a : ℤ) * (q : ℤ) = (a : ℤ) * (q₀ : ℤ) := hc.2.2.2.2.symm.trans hEq
        have hqq : q = q₀ := by
          have := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast (by omega : a ≠ 0)) heq_a
          exact_mod_cast this
        exact hqne hqq
      · intro hnot; exact absurd hq₀_mem hnot
    rw [hsum_single]
    -- Bound log p
    have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hu₀_pos hp_lo
    have hlogp_hi : Real.log (p : ℝ) ≤ L := Real.log_le_log hp_pos hp_hi
    have hlogp_lo : L - 3 * Real.log L ≤ Real.log (p : ℝ) := by
      have h1 : Real.log u₀ ≤ Real.log (p : ℝ) := Real.log_le_log hu₀_pos hp_lo
      have h2 : Real.log u₀ = L - 3 * Real.log L := by
        rw [hu₀_eq, Real.log_div hx0.ne' (by positivity), Real.log_pow]
        push_cast; rfl
      linarith
    -- Bound log q₀
    have hq₀_pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀P.pos
    have hEqR : (p : ℝ) - (N : ℝ) = (a : ℝ) * (q₀ : ℝ) := by exact_mod_cast hEq
    have hN_hi : (N : ℝ) ≤ (N.natAbs : ℝ) := by
      have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]; exact le_abs_self _
    have hN_lo : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
      have habs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]; exact neg_le_abs _
    have hq₀_hi : (q₀ : ℝ) ≤ 2 * x := by
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hq0nn : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg _
      have hu₀_le_x : u₀ ≤ x := by
        rw [hu₀_eq]
        have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL4])
        exact div_le_self hx0.le hL3
      nlinarith only [hEqR, hN_lo, hp_hi, ha1R, hq0nn, hN_small, hu₀_le_x]
    have hq₀_lo : x / (2 * L ^ (M + 3)) ≤ (q₀ : ℝ) := by
      have hpN : u₀ / 2 ≤ (a : ℝ) * (q₀ : ℝ) := by linarith only [hEqR, hN_hi, hN_small, hp_lo]
      have hLM3 : L ^ (M + 3) = L ^ M * L ^ (3 : ℕ) := by
        rw [Real.rpow_add hL0, Real.rpow_ofNat]
      have hdiv : u₀ / (2 * (a : ℝ)) ≤ (q₀ : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hpN]
      have hcmp : x / (2 * L ^ (M + 3)) ≤ u₀ / (2 * (a : ℝ)) := by
        rw [hu₀_eq, div_div, hLM3]
        have hEq1 : 2 * (L ^ M * L ^ (3 : ℕ)) = L ^ (3 : ℕ) * (2 * L ^ M) := by ring
        rw [hEq1]
        exact div_le_div_of_nonneg_left hx0.le (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haM (by norm_num)) (by positivity))
      linarith only [hdiv, hcmp]
    have hlogq_hi : Real.log (q₀ : ℝ) ≤ L + Real.log 2 := by
      have h1 : Real.log (q₀ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hq₀_pos hq₀_hi
      rw [Real.log_mul (by norm_num) hx0.ne'] at h1
      linarith
    have hlogq_lo : L - (M + 4) * Real.log L ≤ Real.log (q₀ : ℝ) := by
      have h1 : Real.log (x / (2 * L ^ (M + 3))) ≤ Real.log (q₀ : ℝ) :=
        Real.log_le_log (by positivity) hq₀_lo
      rw [Real.log_div hx0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hL0] at h1
      linarith [hL_large.2.2]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hlogq_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀P.one_le)
    have hδL : δ_log * L = (M + 8) * Real.log L := by
      rw [hδ_eq, div_mul_cancel₀ _ hL0.ne']
    have hL_ge_log : 0 ≤ L - 3 * Real.log L := by
      have : (M + 8) * Real.log L ≤ L / 2 := by nlinarith only [hδL, hδ_half, hL0]
      nlinarith only [this, hM0, hL_large.2.1, hL0]
    have hL_ge_logq : 0 ≤ L - (M + 4) * Real.log L := by
      have : (M + 8) * Real.log L ≤ L / 2 := by nlinarith only [hδL, hδ_half, hL0]
      nlinarith only [this, hM0, hL_large.2.1, hL0]
    constructor
    · have hmul := mul_le_mul hlogp_lo hlogq_lo hL_ge_logq hlogp_nn
      have hpos_prod : 0 ≤ 3 * (M + 4) * (Real.log L) ^ 2 := by positivity
      have hdiff : (L - 3 * Real.log L) * (L - (M + 4) * Real.log L) =
          L ^ 2 - (M + 7) * L * Real.log L + 3 * (M + 4) * (Real.log L) ^ 2 := by ring
      have htarget : (1 - δ_log) * L ^ 2 = L ^ 2 - (M + 8) * L * Real.log L := by
        have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
        rw [sub_mul, one_mul, this, hδL]; ring
      nlinarith only [hmul, hpos_prod, hdiff, htarget, hL0, hL_large.2.1]
    · have hmul := mul_le_mul hlogp_hi hlogq_hi hlogq_nn hL0.le
      have htarget : (1 + δ_log) * L ^ 2 = L ^ 2 + (M + 8) * L * Real.log L := by
        have : δ_log * L ^ 2 = (δ_log * L) * L := by ring
        rw [add_mul, one_mul, this, hδL]; ring
      have hlogL1' : 1 ≤ Real.log L := hL_large.2.1
      have hlog2L' : Real.log 2 ≤ Real.log L := hL_large.2.2
      have hM_mul : 0 ≤ M * (L * Real.log L) := by positivity
      have hLlogL : L * Real.log 2 ≤ L * Real.log L := mul_le_mul_of_nonneg_left hlog2L' hL0.le
      have hLlogL_nn : 0 ≤ L * Real.log L := by positivity
      linarith only [hmul, htarget, hM_mul, hLlogL, hLlogL_nn,
        show L * (L + Real.log 2) = L ^ 2 + L * Real.log 2 by ring,
        show (M + 8) * L * Real.log L = M * (L * Real.log L) + 8 * (L * Real.log L) by ring]
  rw [hRw_eq]
  constructor
  · calc (1 - δ_log) * L ^ 2 * (cnt_hi.card : ℝ)
        = ∑ _p ∈ cnt_hi, (1 - δ_log) * L ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => (hterm_bounds p hp).1
  · calc _ ≤ ∑ _p ∈ cnt_hi, (1 + δ_log) * L ^ 2 := Finset.sum_le_sum fun p hp => (hterm_bounds p hp).2
      _ = (1 + δ_log) * L ^ 2 * (cnt_hi.card : ℝ) := by simp [mul_comm]


theorem cnt_lo_card_le {x y : ℝ} {N : ℤ} {a : ℕ} (ha : 1 ≤ a) (hy : 0 ≤ y) :
    ((cntLo x N a y).card : ℝ) ≤ (y + (N.natAbs : ℝ)) / (a : ℝ) + 1 :=
  cnt_lo_card_le_aux ha hy

theorem Rw_between_cnt_hi {x y M δ : ℝ} {N : ℤ} {a : ℕ}
    (hx : Real.exp 4 ≤ x) (ha1 : 1 ≤ a) (haM : (a : ℝ) ≤ (Real.log x) ^ M)
    (hM0 : 0 ≤ M) (hy : y = x / (Real.log x) ^ 3)
    (hN_small : (N.natAbs : ℝ) ≤ y / 2)
    (hL_large : 2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ Real.log 2 ≤ Real.log (Real.log x))
    (hδ_eq : δ = (M + 8) * Real.log (Real.log x) / Real.log x)
    (hδ_half : δ ≤ 1 / 2) :
    (1 - δ) * (Real.log x) ^ 2 * ((cntHi x N a y).card : ℝ) ≤ KcT111.Rw x N a y x ∧
      KcT111.Rw x N a y x ≤ (1 + δ) * (Real.log x) ^ 2 * ((cntHi x N a y).card : ℝ) :=
  Rw_between_cnt_hi_aux hx ha1 haM hM0 hy hN_small hL_large hδ_eq hδ_half

theorem card_split (x : ℝ) (N : ℤ) (a : ℕ) (y : ℝ) :
    ((cntd x N a).card : ℝ) = ((cntLo x N a y).card : ℝ) + ((cntHi x N a y).card : ℝ) := by
  classical
  have hunion : cntLo x N a y ∪ cntHi x N a y = cntd x N a := by
    ext p
    simp only [cntLo, cntHi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge (p : ℝ) y with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
  have hdisj : Disjoint (cntLo x N a y) (cntHi x N a y) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [cntLo, cntHi, Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2]
  have hnat : (cntd x N a).card = (cntLo x N a y).card + (cntHi x N a y).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  exact_mod_cast hnat

theorem mult_bounds {k : ℕ} {B x M : ℝ} {a : ℕ} (hL0 : 0 < Real.log x)
    (hM : M = ((7 : ℝ) ^ k - 1) * B / 3) (h : KcT111.mult k B x a) :
    1 ≤ a ∧ (a : ℝ) ≤ (Real.log x) ^ M := by
  obtain ⟨f, hfp, hfI, rfl⟩ := h
  refine ⟨Finset.one_le_prod fun i _ => (hfp i).one_le, ?_⟩
  rw [Nat.cast_prod]
  calc ∏ i : Fin k, ((f i : ℕ) : ℝ)
      ≤ ∏ i : Fin k, (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfI i).2)
    _ = (Real.log x) ^ (∑ i : Fin k, 2 * (7 : ℝ) ^ (i : ℕ) * B) :=
        (Real.rpow_sum_of_pos hL0 _ _).symm
    _ = (Real.log x) ^ M := by
        congr 1
        rw [hM, Fin.sum_univ_eq_sum_range (fun i => 2 * (7 : ℝ) ^ i * B) k,
          ← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
        ring

theorem Tset_bounds {k : ℕ} {B x M : ℝ} {N : ℤ} (hL0 : 0 < Real.log x)
    (hM : M = ((7 : ℝ) ^ k - 1) * B / 3) :
    ∀ a ∈ Tset k B x N, 1 ≤ a ∧ (a : ℝ) ≤ (Real.log x) ^ M := by
  classical
  intro a ha
  unfold Tset at ha
  exact mult_bounds hL0 hM (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2

end KcC112

import Mathlib

open Filter Finset
open scoped Topology Classical

private noncomputable def smPrefix (M : ℕ) (u : ℝ) : Finset ℕ :=
  (Icc 1 M).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ u

private lemma sm_change (M : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((smPrefix M u).card : ℝ) ≤ (smPrefix M v).card +
      (Nat.primeCounting ⌊u⌋₊ : ℝ) * (M / v) := by
  let P := (Nat.primesLE ⌊u⌋₊).filter (fun p : ℕ => v < (p : ℝ))
  let Q := fun p : ℕ => (Ioc 0 M).filter (fun n => p ∣ n)
  have hs : smPrefix M u ⊆ smPrefix M v ∪ P.biUnion Q := by
    intro n hn
    obtain ⟨hn, hu'⟩ := mem_filter.mp hn
    by_cases h : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ v
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    push Not at h
    obtain ⟨p,hp,hd,hv'⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hu.le).mpr (hu' p hp hd),hp⟩,hv'⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp hn), hd⟩⟩)
  have h := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s := P) (t := Q)) _))
  calc
    _ ≤ ((smPrefix M v).card : ℝ) + ∑ p ∈ P, ((Q p).card : ℝ) := by exact_mod_cast h
    _ ≤ ((smPrefix M v).card : ℝ) + ∑ _p ∈ P, (M : ℝ) / v := by
      refine add_le_add_right (sum_le_sum fun p hp => ?_) _
      unfold Q
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg M) hv
        (mem_filter.mp hp).2.le)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hp : P.card ≤ Nat.primeCounting ⌊u⌋₊ := by
        rw [← Nat.primesLE_card_eq_primeCounting]; exact card_filter_le _ _
      gcongr

private lemma sm_sparse : Tendsto (fun u : ℝ => (Nat.primeCounting ⌊u⌋₊ : ℝ) / u)
    atTop (𝓝 0) := by
  have hn : ∀ᶠ u : ℝ in atTop, u / Real.log u ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    exact (div_pos (by linarith) (Real.log_pos hu)).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp Nat.isEquivalent_primeCounting
  have ht := h.mul Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  simp only [Pi.div_apply, Pi.inv_apply]
  have hl := Real.log_pos hu
  field_simp

private lemma sm_transfer {r d t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hd : Tendsto (fun m : ℕ => ((smPrefix m ((m : ℝ) ^ r)).card : ℝ) / m) atTop (𝓝 d))
    (M : ℝ → ℕ) (hm : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 t)) :
    Tendsto (fun N => ((smPrefix (M N) (N ^ r)).card : ℝ) / N) atTop (𝓝 (t * d)) := by
  have hmt : Tendsto (fun N => (M N : ℝ)) atTop atTop := by
    refine (hm.pos_mul_atTop ht tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact div_mul_cancel₀ _ hN.ne'
  have hmp := hmt.eventually (eventually_gt_atTop 0)
  have hc := hm.mul (hd.comp (tendsto_natCast_atTop_iff.mp hmt))
  have he := hm.rpow_const (p := r) (.inl ht.ne')
  have hu := (sm_sparse.comp (tendsto_rpow_atTop hr)).mul (hm.div he (by positivity))
  have hl := (sm_sparse.comp ((tendsto_rpow_atTop hr).comp hmt)).mul (hm.mul he)
  rw [zero_mul] at hu hl
  have hhi := hc.add hu
  have hlo := hc.sub hl
  rw [add_zero] at hhi
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hmp] with N hN hp
    change 0 < (M N : ℝ) at hp
    simp only [Function.comp_apply, Real.div_rpow hp.le hN.le]
    have h := div_le_div_of_nonneg_right (sm_change (M N) (Real.rpow_pos_of_pos hp r)
      (Real.rpow_pos_of_pos hN r)) hN.le
    field_simp at h ⊢
    linarith only [h]
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hmp] with N hN hp
    change 0 < (M N : ℝ) at hp
    simp only [Function.comp_apply, Pi.div_apply, Real.div_rpow hp.le hN.le]
    have h := div_le_div_of_nonneg_right (sm_change (M N) (Real.rpow_pos_of_pos hN r)
      (Real.rpow_pos_of_pos hp r)) hN.le
    field_simp at h ⊢
    linarith only [h]

theorem Conjectures.Goldbach.GranvilleMovingSmoothDensity : (by
  classical
  exact ∀ (α d : ℝ), 0 < α → 0 < d →
    (∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ, M₀ ≥ 2 ∧ ∀ M : ℕ, M ≥ M₀ →
      |((((Finset.Icc 1 M).filter (fun n : ℕ =>
        ∀ p : ℕ, Nat.Prime p → p ∣ n → (p : ℝ) ≤ (M : ℝ) ^ (2 * α))).card : ℝ) / (M : ℝ))
        - d| ≤ ε) →
    d ≤ 1 ∧ ∀ (a b : ℝ), 0 < a → a < b →
      Filter.Tendsto (fun N : ℝ =>
        ((((Finset.Icc ⌈a * N⌉₊ ⌊b * N⌋₊).filter (fun n : ℕ =>
          n ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1))).card : ℝ) / N))
        Filter.atTop (nhds ((b - a) * d))) := by
  classical
  intro α d hα _hd h
  have ht : Tendsto (fun m : ℕ => ((smPrefix m ((m : ℝ) ^ (2*α))).card : ℝ) / m)
      atTop (𝓝 d) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨m, _, hm⟩ := h (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop m] with M hM
    rw [Real.dist_eq]
    exact (hm M hM).trans_lt (by linarith)
  constructor
  · refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (show (smPrefix m ((m : ℝ) ^ (2*α))).card ≤ m from
      (card_filter_le _ _).trans (by simp))
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  have hA : Tendsto (fun N : ℝ => ((⌈a*N⌉₊ - 1 : ℕ) : ℝ) / N) atTop (𝓝 a) := by
    have hl := (tendsto_nat_ceil_mul_div_atTop ha.le).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [Nat.cast_sub (Nat.ceil_pos.mpr (mul_pos ha hN)), Nat.cast_one, sub_div, one_div]
  have hr : 0 < 2 * α := by positivity
  have hlim := (sm_transfer hr hb ht _ (tendsto_nat_floor_mul_div_atTop hb.le)).sub
    (sm_transfer hr ha ht _ hA)
  rw [← sub_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  let A := ⌈a*N⌉₊
  let B := ⌊b*N⌋₊
  let u := N ^ (2*α)
  have hu : 0 ≤ u := by unfold u; positivity
  have h1 : 0 < A := Nat.ceil_pos.mpr (mul_pos ha hN)
  have h2 : A - 1 ≤ B := by
    apply (Nat.le_floor_iff (mul_pos hb hN).le).mpr
    rw [Nat.cast_sub h1, Nat.cast_one]
    have hx : (A : ℝ) < a*N + 1 := Nat.ceil_lt_add_one (mul_pos ha hN).le
    linarith [mul_lt_mul_of_pos_right hab hN]
  let T := (Icc A B).filter fun n => n ∈ Nat.smoothNumbers (⌊u⌋₊ + 1)
  have hsub : smPrefix (A-1) u ⊆ smPrefix B u := by
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h2⟩,hp⟩
  have heq : T = smPrefix B u \ smPrefix (A-1) u := by
    ext n
    simp only [T, smPrefix, mem_filter, mem_Icc, Nat.mem_smoothNumbers',
      Nat.lt_succ_iff, Nat.le_floor_iff hu]
    grind
  change ((smPrefix B u).card : ℝ) / N - ((smPrefix (A-1) u).card : ℝ) / N = (T.card : ℝ) / N
  rw [heq, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), sub_div]

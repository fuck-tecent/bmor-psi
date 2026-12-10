import Conjectures.Goldbach.KcDeviationPrescribedWindowPrimeSize.Basics

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcPWPS

-- =========================================================================
-- Section 2: Fejer and de la Vallee Poussin kernels and quadratic bound
-- =========================================================================

def fejerK (N : ℕ) (η : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ ^ 2

def vpK (H : ℕ) (η : ℝ) : ℝ :=
  2 * fejerK (2 * H) η - fejerK H η

lemma fejerK_nonneg (N : ℕ) (η : ℝ) : 0 ≤ fejerK N η := by
  unfold fejerK; positivity

lemma fejerK_continuous (N : ℕ) : Continuous (fejerK N) := by
  unfold fejerK
  exact continuous_const.mul ((continuous_sum_finset _ _ fun k _ =>
    continuous_e.comp (continuous_const.mul continuous_id)).norm.pow 2)

lemma vpK_continuous (H : ℕ) : Continuous (vpK H) := by
  unfold vpK
  exact (continuous_const.mul (fejerK_continuous (2 * H))).sub (fejerK_continuous H)

lemma fejerK_periodic (N : ℕ) : Function.Periodic (fejerK N) 1 := by
  intro η; unfold fejerK
  have hsum : ∑ k ∈ Finset.range N, e ((k : ℝ) * (η + 1)) = ∑ k ∈ Finset.range N, e ((k : ℝ) * η) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_one, ← Int.cast_natCast k, e_periodic]
  rw [hsum]

lemma vpK_periodic (H : ℕ) : Function.Periodic (vpK H) 1 := by
  intro η; unfold vpK; rw [fejerK_periodic, fejerK_periodic]

lemma fejerK_even (N : ℕ) (η : ℝ) : fejerK N (-η) = fejerK N η := by
  unfold fejerK
  have hconj : ∑ k ∈ Finset.range N, e ((k : ℝ) * -η) =
      starRingEnd ℂ (∑ k ∈ Finset.range N, e ((k : ℝ) * η)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_neg, e_neg]
  rw [hconj, Complex.norm_conj]

lemma vpK_even (H : ℕ) (η : ℝ) : vpK H (-η) = vpK H η := by
  unfold vpK; rw [fejerK_even, fejerK_even]

lemma fejerK_le_N {N : ℕ} (hN : 1 ≤ N) (η : ℝ) : fejerK N η ≤ (N : ℝ) := by
  unfold fejerK
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htri : ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ ≤ (N : ℝ) := by
    calc ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖
        ≤ ∑ k ∈ Finset.range N, ‖e ((k : ℝ) * η)‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [norm_e]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc (1 / (N : ℝ)) * ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ ^ 2
      ≤ (1 / (N : ℝ)) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (N : ℝ) := by field_simp [hNpos.ne']

lemma fejerK_le_inv_sq {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    fejerK N η ≤ 1 / (4 * (N : ℝ) * η ^ 2) := by
  unfold fejerK
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hgeom : (1 - e η) * ∑ k ∈ Finset.range N, e ((k : ℝ) * η) = 1 - e ((N : ℝ) * η) := by
    have hpow : ∀ k : ℕ, e ((k : ℝ) * η) = (e η) ^ k := by
      intro k
      induction k with
      | zero => simp [e_zero]
      | succ m ih =>
        rw [pow_succ, ← ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, e_add]
    simp_rw [hpow]
    have hsh : e η * ∑ k ∈ Finset.range N, (e η) ^ k = ∑ k ∈ Finset.range N, (e η) ^ (k + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_comm]
    rw [sub_mul, one_mul, hsh]
    clear hN hNpos hsh hpow
    induction N with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination ihm
  have hnorm_geom := congrArg norm hgeom
  rw [norm_mul, norm_one_sub_e] at hnorm_geom
  have h1e : ‖1 - e ((N : ℝ) * η)‖ ≤ 2 := by
    calc ‖1 - e ((N : ℝ) * η)‖ ≤ ‖(1 : ℂ)‖ + ‖e ((N : ℝ) * η)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_e]; norm_num
  have hsin := sin_pi_ge_two_mul hη
  have hηpos : 0 < |η| := abs_pos.mpr hη0
  have h4 : 4 * |η| * ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ ≤ 2 := by
    calc 4 * |η| * ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖
        = 2 * (2 * |η|) * ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ := by ring
      _ ≤ 2 * |Real.sin (Real.pi * η)| * ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (by norm_num)) (norm_nonneg _)
      _ = ‖1 - e ((N : ℝ) * η)‖ := hnorm_geom
      _ ≤ 2 := h1e
  have hsum_le : ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ ≤ 1 / (2 * |η|) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  rw [div_pow, mul_pow, sq_abs] at hsq
  calc (1 / (N : ℝ)) * ‖∑ k ∈ Finset.range N, e ((k : ℝ) * η)‖ ^ 2
      ≤ (1 / (N : ℝ)) * (1 ^ 2 / (2 ^ 2 * η ^ 2)) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (N : ℝ) * η ^ 2) := by ring

lemma integral_fejerK_e_int {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ∫ u in (0 : ℝ)..1, (fejerK N u : ℂ) * e ((m : ℝ) * u) =
      if m.natAbs < N then ((1 - (m.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpt : ∀ u : ℝ, (fejerK N u : ℂ) * e ((m : ℝ) * u) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
          e ((((k₁ : ℤ) - (k₂ : ℤ) + m : ℤ) : ℝ) * u) := by
    intro u
    unfold fejerK
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← e_neg, ← e_add, ← e_add]; congr 1; push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hint2 : ∀ k₁ k₂ : ℕ, IntervalIntegrable
      (fun u : ℝ => e ((((k₁ : ℤ) - (k₂ : ℤ) + m : ℤ) : ℝ) * u)) volume 0 1 := fun _ _ =>
    (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral_sum_finset _ _ 0 1 fun k₁ _ =>
    intervalIntegrable_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
  have hinner : ∀ k₁ ∈ Finset.range N,
      (∫ u in (0 : ℝ)..1, ∑ k₂ ∈ Finset.range N, e ((((k₁ : ℤ) - (k₂ : ℤ) + m : ℤ) : ℝ) * u)) =
      ∑ k₂ ∈ Finset.range N, (if (k₁ : ℤ) - (k₂ : ℤ) + m = 0 then (1 : ℂ) else 0) := by
    intro k₁ _
    rw [intervalIntegral_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
    exact Finset.sum_congr rfl fun k₂ _ => integral_e_int _
  rw [Finset.sum_congr rfl hinner]
  -- Count pairs (k₁, k₂) ∈ range N × range N with k₁ - k₂ + m = 0: equals max(0, N - |m|)
  have hcnt : (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N,
      (if (k₁ : ℤ) - (k₂ : ℤ) + m = 0 then (1 : ℂ) else 0)) =
      if m.natAbs < N then ((N - m.natAbs : ℕ) : ℂ) else 0 := by
    by_cases hlt : m.natAbs < N
    · rw [if_pos hlt]
      have hcard : ∀ k₁ ∈ Finset.range N,
          (∑ k₂ ∈ Finset.range N, (if (k₁ : ℤ) - (k₂ : ℤ) + m = 0 then (1 : ℂ) else 0)) =
          if 0 ≤ (k₁ : ℤ) + m ∧ (k₁ : ℤ) + m < (N : ℤ) then 1 else 0 := by
        intro k₁ _
        by_cases hc : 0 ≤ (k₁ : ℤ) + m ∧ (k₁ : ℤ) + m < (N : ℤ)
        · rw [if_pos hc]
          have hmem : ((k₁ : ℤ) + m).toNat ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single ((k₁ : ℤ) + m).toNat]
          · rw [if_pos (by omega)]
          · intro k₂ _ hne; rw [if_neg (by omega)]
          · intro hnot; exact absurd hmem hnot
        · rw [if_neg hc]
          refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
          have := Finset.mem_range.mp hk₂
          rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hcard, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hflt_card : ((Finset.range N).filter fun k₁ : ℕ => 0 ≤ (k₁ : ℤ) + m ∧ (k₁ : ℤ) + m < (N : ℤ)).card =
          N - m.natAbs := by
        rcases le_or_gt 0 m with hm0 | hm0
        · have hset : (Finset.range N).filter (fun k₁ : ℕ => 0 ≤ (k₁ : ℤ) + m ∧ (k₁ : ℤ) + m < (N : ℤ)) =
              Finset.range (N - m.natAbs) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hset, Finset.card_range]
        · have hset : (Finset.range N).filter (fun k₁ : ℕ => 0 ≤ (k₁ : ℤ) + m ∧ (k₁ : ℤ) + m < (N : ℤ)) =
              Finset.Ico m.natAbs N := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hset, Nat.card_Ico]
      exact hflt_card
    · rw [if_neg hlt]
      refine Finset.sum_eq_zero fun k₁ hk₁ => Finset.sum_eq_zero fun k₂ hk₂ => ?_
      have h1 := Finset.mem_range.mp hk₁
      have h2 := Finset.mem_range.mp hk₂
      rw [if_neg (by omega)]
  rw [hcnt]
  split_ifs with hlt
  · rw [Nat.cast_sub hlt.le, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1; field_simp [hNpos.ne']
  · simp

lemma integral_fejerK_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in (0 : ℝ)..1, fejerK N u = 1 := by
  have h := integral_fejerK_e_int hN 0
  simp only [Int.cast_zero, zero_mul, e_zero, mul_one, Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero] at h
  rw [if_pos (by omega : 0 < N), intervalIntegral.integral_ofReal] at h
  exact Complex.ofReal_injective h

lemma integral_vpK_e_int {H : ℕ} (hH : 1 ≤ H) {m : ℤ} (hm : m.natAbs ≤ H) :
    ∫ u in (0 : ℝ)..1, (vpK H u : ℂ) * e ((m : ℝ) * u) = 1 := by
  have h1 : (fun u : ℝ => (vpK H u : ℂ) * e ((m : ℝ) * u)) =
      fun u : ℝ => (2 : ℂ) * ((fejerK (2 * H) u : ℂ) * e ((m : ℝ) * u)) -
        (fejerK H u : ℂ) * e ((m : ℝ) * u) := by
    ext u; unfold vpK; push_cast; ring
  rw [h1]
  have hi1 : IntervalIntegrable (fun u : ℝ => (fejerK (2 * H) u : ℂ) * e ((m : ℝ) * u)) volume 0 1 :=
    ((Complex.continuous_ofReal.comp (fejerK_continuous (2 * H))).mul
      (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ => (fejerK H u : ℂ) * e ((m : ℝ) * u)) volume 0 1 :=
    ((Complex.continuous_ofReal.comp (fejerK_continuous H)).mul
      (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hi1.const_mul 2) hi2, intervalIntegral.integral_const_mul,
    integral_fejerK_e_int (by omega : 1 ≤ 2 * H) m, integral_fejerK_e_int hH m,
    if_pos (by omega : m.natAbs < 2 * H)]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  by_cases hlt : m.natAbs < H
  · rw [if_pos hlt]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; push_cast; field_simp [hHpos.ne']; ring
  · have heq : m.natAbs = H := by omega
    rw [if_neg hlt, sub_zero, heq]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    congr 1; push_cast; field_simp [hHpos.ne']; ring

set_option maxHeartbeats 600000 in
lemma fejerK_conv_le {H N : ℕ} (hH : 2 ≤ H) (hNH : H ≤ N) (hN2H : N ≤ 2 * H)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_per : Function.Periodic f 1)
    (hf_nn : ∀ x, 0 ≤ f x) {Bf : ℝ} (hf_bd : ∀ x, f x ≤ Bf)
    {M_loc : ℝ} (hM_loc : ∀ a b : ℝ, 0 ≤ b - a → b - a ≤ 1 / (H : ℝ) → ∫ θ in a..b, f θ ≤ M_loc)
    (α : ℝ) :
    ∫ θ in (0 : ℝ)..1, f θ * fejerK N (α - θ) ≤ 6 * (H : ℝ) * M_loc := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hMnn : 0 ≤ M_loc := by
    have := hM_loc 0 0 (by norm_num) (by rw [sub_self]; positivity)
    simp at this; exact this
  have hfi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    (intervalIntegrable_const (c := Bf)).mono_fun' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by dsimp only; rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_bd x)
  have hfi_sub : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ => f (α - η)) volume a b := fun a b =>
    (intervalIntegrable_const (c := Bf)).mono_fun'
      (hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by dsimp only; rw [Real.norm_of_nonneg (hf_nn _)]; exact hf_bd _)
  have hfi_add : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ => f (α + η)) volume a b := fun a b =>
    (intervalIntegrable_const (c := Bf)).mono_fun'
      (hf_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by dsimp only; rw [Real.norm_of_nonneg (hf_nn _)]; exact hf_bd _)
  have hprod_i : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ => f (α - η) * fejerK N η) volume a b := fun a b =>
    (intervalIntegrable_const (c := Bf * (N : ℝ))).mono_fun'
      ((hf_meas.comp (measurable_const.sub measurable_id)).mul (fejerK_continuous N).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => by
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (fejerK_nonneg N η))]
        exact mul_le_mul (hf_bd _) (fejerK_le_N hN1 η) (fejerK_nonneg N η) ((hf_nn 0).trans (hf_bd 0)))
  -- Change variables η = α - θ and shift to [-1/2, 1/2] by 1-periodicity
  have hchg : ∫ θ in (0 : ℝ)..1, f θ * fejerK N (α - θ) =
      ∫ η in (-(1 / 2 : ℝ))..(1 / 2), f (α - η) * fejerK N η := by
    have h1 := intervalIntegral.integral_comp_sub_left (f := fun η => f (α - η) * fejerK N η) (d := α) (a := 0) (b := 1)
    simp only [sub_sub_cancel, sub_zero] at h1
    rw [h1]
    have hper : Function.Periodic (fun η => f (α - η) * fejerK N η) 1 := fun η => by
      dsimp only
      have hsub : α - (η + 1) = (α - η) + ((-1 : ℤ) : ℝ) * 1 := by push_cast; ring
      rw [hsub, (hf_per.int_mul (-1)) (α - η), fejerK_periodic N η]
    have hsh := hper.intervalIntegral_add_eq (α - 1) (-(1 / 2))
    have htop1 : (α - 1) + 1 = α := by ring
    have htop2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [htop1, htop2] at hsh
    exact hsh
  rw [hchg]
  -- Helper: ∫_a^b f(α - η) dη ≤ M_loc whenever 0 ≤ b - a ≤ 1/H
  have hloc_rev : ∀ a b : ℝ, 0 ≤ b - a → b - a ≤ 1 / (H : ℝ) → ∫ η in a..b, f (α - η) ≤ M_loc := by
    intro a b hab hlen
    rw [intervalIntegral.integral_comp_sub_left (f := f) (d := α) (a := a) (b := b)]
    exact hM_loc (α - b) (α - a) (by linarith) (by linarith)
  -- Split [-1/2, 1/2] into [-1/2, -1/(2H)], [-1/(2H), 1/(2H)], [1/(2H), 1/2]
  have h12H_le : 1 / (2 * (H : ℝ)) ≤ 1 / 2 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hprod_i (-(1 / 2)) (-(1 / (2 * (H : ℝ))))) (hprod_i (-(1 / (2 * (H : ℝ)))) (1 / (2 * (H : ℝ))))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hprod_i (-(1 / 2)) (1 / (2 * (H : ℝ)))) (hprod_i (1 / (2 * (H : ℝ))) (1 / 2))
  rw [← hsp2, ← hsp1]
  -- Center piece: [-1/(2H), 1/(2H)] of length 1/H, where fejerK N ≤ 2 H
  have hmid : ∫ η in (-(1 / (2 * (H : ℝ))))..(1 / (2 * (H : ℝ))), f (α - η) * fejerK N η ≤
      2 * (H : ℝ) * M_loc := by
    have h2H : (N : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hN2H
    have hlo_hi : -(1 / (2 * (H : ℝ))) ≤ 1 / (2 * (H : ℝ)) := by
      have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
      linarith
    have hm := intervalIntegral.integral_mono_on hlo_hi
      (hprod_i _ _) ((hfi_sub _ _).const_mul (2 * (H : ℝ))) fun η _ => by
        rw [mul_comm (2 * (H : ℝ))]
        exact mul_le_mul_of_nonneg_left ((fejerK_le_N hN1 η).trans h2H) (hf_nn _)
    rw [intervalIntegral.integral_const_mul] at hm
    have hlen_mid : 1 / (2 * (H : ℝ)) - -(1 / (2 * (H : ℝ))) = 1 / (H : ℝ) := by field_simp [hHpos.ne']; ring
    exact hm.trans (mul_le_mul_of_nonneg_left (hloc_rev _ _ (by linarith) hlen_mid.le) (by positivity))
  -- Right tail: [1/(2H), 1/2] = union of [k/(2H), (k+1)/(2H)] for k = 1..H-1
  have hright_step : ∀ m : ℕ, 1 ≤ m → m ≤ H →
      ∫ η in (1 / (2 * (H : ℝ)))..((m : ℝ) / (2 * (H : ℝ))), f (α - η) * fejerK N η ≤
        (H : ℝ) * M_loc * ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
    intro m hm1 hmH
    induction m, hm1 using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hjH : j ≤ H := by omega
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hprod_i (1 / (2 * (H : ℝ))) ((j : ℝ) / (2 * (H : ℝ))))
        (hprod_i ((j : ℝ) / (2 * (H : ℝ))) (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))))
      rw [← hsp]
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      have hj1_le : ((j : ℝ) / (2 * (H : ℝ))) ≤ (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))) := by
        apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
      have hcell : ∫ η in ((j : ℝ) / (2 * (H : ℝ)))..(((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))),
          f (α - η) * fejerK N η ≤ (H : ℝ) * M_loc * ((1 : ℝ) / ((j : ℝ) ^ 2)) := by
        have hpt : ∀ η ∈ Set.Icc ((j : ℝ) / (2 * (H : ℝ))) (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))),
            f (α - η) * fejerK N η ≤ ((H : ℝ) / ((j : ℝ) ^ 2)) * f (α - η) := by
          intro η hη
          have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη.1
          have hη_hi : η ≤ 1 / 2 := by
            have hj1H : ((j + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmH
            calc η ≤ ((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ)) := hη.2
              _ ≤ (H : ℝ) / (2 * (H : ℝ)) := div_le_div_of_nonneg_right hj1H (by positivity)
              _ = 1 / 2 := by field_simp [hHpos.ne']
          have hfe := fejerK_le_inv_sq hN1 hηpos.ne' (abs_le.mpr ⟨by linarith, hη_hi⟩)
          have hsq_ge : ((j : ℝ) / (2 * (H : ℝ))) ^ 2 ≤ η ^ 2 :=
            pow_le_pow_left₀ (by positivity) hη.1 2
          have hHN : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNH
          have hfe2 : fejerK N η ≤ (H : ℝ) / ((j : ℝ) ^ 2) := by
            refine hfe.trans ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            calc (j : ℝ) ^ 2
                = 4 * (H : ℝ) * ((H : ℝ) * ((j : ℝ) / (2 * (H : ℝ))) ^ 2) := by field_simp [hHpos.ne']; ring
              _ ≤ 4 * (H : ℝ) * ((N : ℝ) * η ^ 2) := by gcongr
              _ = (H : ℝ) * (4 * (N : ℝ) * η ^ 2) := by ring
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hfe2 (hf_nn _)
        have hm := intervalIntegral.integral_mono_on hj1_le (hprod_i _ _)
          ((hfi_sub _ _).const_mul ((H : ℝ) / ((j : ℝ) ^ 2))) hpt
        rw [intervalIntegral.integral_const_mul] at hm
        have hlen : (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))) - ((j : ℝ) / (2 * (H : ℝ))) ≤ 1 / (H : ℝ) := by
          push_cast; rw [← sub_div, show (j : ℝ) + 1 - (j : ℝ) = 1 by ring]
          rw [div_le_div_iff₀ (by positivity) hHpos]; linarith
        have hloc := hloc_rev _ _ (by linarith) hlen
        calc _ ≤ ((H : ℝ) / ((j : ℝ) ^ 2)) * M_loc := hm.trans (mul_le_mul_of_nonneg_left hloc (by positivity))
          _ = (H : ℝ) * M_loc * (1 / ((j : ℝ) ^ 2)) := by ring
      have hsum_step : ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / ((k : ℝ) ^ 2) =
          (∑ k ∈ Finset.Icc 1 (j - 1), (1 : ℝ) / ((k : ℝ) ^ 2)) + 1 / ((j : ℝ) ^ 2) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, Finset.sum_Icc_succ_top (by omega)]
        rw [← this]
      have hsub1 : j + 1 - 1 = j := by omega
      rw [hsub1, hsum_step, mul_add]
      linarith [ih hjH]
  have hright : ∫ η in (1 / (2 * (H : ℝ)))..(1 / 2), f (α - η) * fejerK N η ≤ 2 * (H : ℝ) * M_loc := by
    have h12 : ((H : ℝ) / (2 * (H : ℝ))) = 1 / 2 := by field_simp [hHpos.ne']
    have h := hright_step H (by omega) le_rfl
    rw [h12] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (sum_inv_sq_le_two (H - 1)) (by positivity)).trans_eq (by ring))
  -- Left tail: by η ↦ -η, equals right tail for g(θ) = f(-θ) at -α
  have hleft : ∫ η in (-(1 / 2 : ℝ))..(-(1 / (2 * (H : ℝ)))), f (α - η) * fejerK N η ≤ 2 * (H : ℝ) * M_loc := by
    have hcomp := intervalIntegral.integral_comp_neg (a := 1 / (2 * (H : ℝ))) (b := 1 / 2)
      (fun η => f (α - η) * fejerK N η)
    rw [← hcomp]
    have heq : ∀ η : ℝ, f (α - -η) * fejerK N (-η) = f (α + η) * fejerK N η := fun η => by
      rw [sub_neg_eq_add, fejerK_even]
    simp_rw [heq]
    -- Apply same induction to f(α + η)
    have hprod_i' : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ => f (α + η) * fejerK N η) volume a b := fun a b =>
      (intervalIntegrable_const (c := Bf * (N : ℝ))).mono_fun'
        ((hf_meas.comp (measurable_const.add measurable_id)).mul (fejerK_continuous N).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η => by
          dsimp only
          rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (fejerK_nonneg N η))]
          exact mul_le_mul (hf_bd _) (fejerK_le_N hN1 η) (fejerK_nonneg N η) ((hf_nn 0).trans (hf_bd 0)))
    have hloc_fwd : ∀ a b : ℝ, 0 ≤ b - a → b - a ≤ 1 / (H : ℝ) → ∫ η in a..b, f (α + η) ≤ M_loc := by
      intro a b hab hlen
      rw [intervalIntegral.integral_comp_add_left (f := f) (d := α) (a := a) (b := b)]
      exact hM_loc (α + a) (α + b) (by linarith) (by linarith)
    have hstep' : ∀ m : ℕ, 1 ≤ m → m ≤ H →
        ∫ η in (1 / (2 * (H : ℝ)))..((m : ℝ) / (2 * (H : ℝ))), f (α + η) * fejerK N η ≤
          (H : ℝ) * M_loc * ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
      intro m hm1 hmH
      induction m, hm1 using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hjH : j ≤ H := by omega
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hprod_i' (1 / (2 * (H : ℝ))) ((j : ℝ) / (2 * (H : ℝ))))
          (hprod_i' ((j : ℝ) / (2 * (H : ℝ))) (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))))
        rw [← hsp]
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
        have hj1_le : ((j : ℝ) / (2 * (H : ℝ))) ≤ (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))) := by
          apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
        have hcell : ∫ η in ((j : ℝ) / (2 * (H : ℝ)))..(((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))),
            f (α + η) * fejerK N η ≤ (H : ℝ) * M_loc * ((1 : ℝ) / ((j : ℝ) ^ 2)) := by
          have hpt : ∀ η ∈ Set.Icc ((j : ℝ) / (2 * (H : ℝ))) (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))),
              f (α + η) * fejerK N η ≤ ((H : ℝ) / ((j : ℝ) ^ 2)) * f (α + η) := by
            intro η hη
            have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη.1
            have hη_hi : η ≤ 1 / 2 := by
              have hj1H : ((j + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hmH
              calc η ≤ ((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ)) := hη.2
                _ ≤ (H : ℝ) / (2 * (H : ℝ)) := div_le_div_of_nonneg_right hj1H (by positivity)
                _ = 1 / 2 := by field_simp [hHpos.ne']
            have hfe := fejerK_le_inv_sq hN1 hηpos.ne' (abs_le.mpr ⟨by linarith, hη_hi⟩)
            have hsq_ge : ((j : ℝ) / (2 * (H : ℝ))) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (by positivity) hη.1 2
            have hHN : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNH
            have hfe2 : fejerK N η ≤ (H : ℝ) / ((j : ℝ) ^ 2) := by
              refine hfe.trans ?_
              rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              calc (j : ℝ) ^ 2
                  = 4 * (H : ℝ) * ((H : ℝ) * ((j : ℝ) / (2 * (H : ℝ))) ^ 2) := by field_simp [hHpos.ne']; ring
                _ ≤ 4 * (H : ℝ) * ((N : ℝ) * η ^ 2) := by gcongr
                _ = (H : ℝ) * (4 * (N : ℝ) * η ^ 2) := by ring
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hfe2 (hf_nn _)
          have hm := intervalIntegral.integral_mono_on hj1_le (hprod_i' _ _)
            ((hfi_add _ _).const_mul ((H : ℝ) / ((j : ℝ) ^ 2))) hpt
          rw [intervalIntegral.integral_const_mul] at hm
          have hlen : (((j + 1 : ℕ) : ℝ) / (2 * (H : ℝ))) - ((j : ℝ) / (2 * (H : ℝ))) ≤ 1 / (H : ℝ) := by
            push_cast; rw [← sub_div, show (j : ℝ) + 1 - (j : ℝ) = 1 by ring]
            rw [div_le_div_iff₀ (by positivity) hHpos]; linarith
          calc _ ≤ ((H : ℝ) / ((j : ℝ) ^ 2)) * M_loc :=
                hm.trans (mul_le_mul_of_nonneg_left (hloc_fwd _ _ (by linarith) hlen) (by positivity))
            _ = (H : ℝ) * M_loc * (1 / ((j : ℝ) ^ 2)) := by ring
        have hsum_step : ∑ k ∈ Finset.Icc 1 j, (1 : ℝ) / ((k : ℝ) ^ 2) =
            (∑ k ∈ Finset.Icc 1 (j - 1), (1 : ℝ) / ((k : ℝ) ^ 2)) + 1 / ((j : ℝ) ^ 2) := by
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, Finset.sum_Icc_succ_top (by omega)]
          rw [← this]
        have hsub1 : j + 1 - 1 = j := by omega
        rw [hsub1, hsum_step, mul_add]
        linarith [ih hjH]
    have h12 : ((H : ℝ) / (2 * (H : ℝ))) = 1 / 2 := by field_simp [hHpos.ne']
    have h := hstep' H (by omega) le_rfl
    rw [h12] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (sum_inv_sq_le_two (H - 1)) (by positivity)).trans_eq (by ring))
  linarith

set_option maxHeartbeats 600000 in
/-- Generic de la Vallee Poussin quadratic bound for ANY 1-periodic nonnegative bounded measurable `f`
against `‖K‖^2`, where `K(α) = ∑_{r ∈ B} e(sgn * 2 r^2 α)` with `2 r^2 ≤ H / 2`. -/
lemma dlp_quad_bound {H : ℕ} (hH : 2 ≤ H)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_per : Function.Periodic f 1)
    (hf_nn : ∀ x, 0 ≤ f x) {Bf : ℝ} (hf_bd : ∀ x, f x ≤ Bf)
    {L1 M_loc : ℝ} (hL1 : ∫ θ in (0 : ℝ)..1, f θ ≤ L1)
    (hM_loc : ∀ a b : ℝ, 0 ≤ b - a → b - a ≤ 1 / (H : ℝ) → ∫ θ in a..b, f θ ≤ M_loc)
    (B : Finset ℕ) (hB_H : ∀ r ∈ B, 2 * r ^ 2 ≤ H / 2)
    (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let K : ℝ → ℂ := fun α => ∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)
    ∫ θ in (0 : ℝ)..1, f θ * ‖K θ‖ ^ 2 ≤
      Real.sqrt (54 * (H : ℝ) * M_loc * L1) * Real.sqrt (∫ α in (0 : ℝ)..1, ‖K α‖ ^ 4) := by
  intro K
  have hH1 : 1 ≤ H := by omega
  have h2H1 : 1 ≤ 2 * H := by omega
  have hBf_nn : 0 ≤ Bf := (hf_nn 0).trans (hf_bd 0)
  have hL1_nn : 0 ≤ L1 := (intervalIntegral.integral_nonneg zero_le_one fun _ _ => hf_nn _).trans hL1
  have hM_nn : 0 ≤ M_loc := by
    have := hM_loc 0 0 (by norm_num) (by rw [sub_self]; positivity); simp at this; exact this
  have hK_cont : Continuous K := continuous_sum_finset _ _ fun r _ =>
    continuous_e.comp (continuous_const.mul continuous_id)
  have hK_bd : ∀ α : ℝ, ‖K α‖ ≤ (B.card : ℝ) := fun α => by
    calc ‖K α‖ ≤ ∑ r ∈ B, ‖e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ := norm_sum_le _ _
      _ = (B.card : ℝ) := by simp [norm_e]
  -- Define g(α) = ∫_0^1 f(θ) * vpK H (α - θ) dθ
  let g : ℝ → ℝ := fun α => ∫ θ in (0 : ℝ)..1, f θ * vpK H (α - θ)
  have hvp_bd : ∀ u : ℝ, |vpK H u| ≤ 5 * (H : ℝ) := fun u => by
    unfold vpK
    have h1 := fejerK_nonneg (2 * H) u
    have h2 := fejerK_le_N h2H1 u
    have h3 := fejerK_nonneg H u
    have h4 := fejerK_le_N hH1 u
    have h2Hcast : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
    rw [h2Hcast] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 1: Exact Fubini identity ∫_0^1 f(θ) ‖K(θ)‖^2 dθ = ∫_0^1 g(α) ‖K(α)‖^2 dα
  have hconv_eq : ∫ θ in (0 : ℝ)..1, f θ * ‖K θ‖ ^ 2 = ∫ α in (0 : ℝ)..1, g α * ‖K α‖ ^ 2 := by
    have hjoint : Integrable (Function.uncurry fun α θ : ℝ => f θ * vpK H (α - θ) * ‖K α‖ ^ 2)
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hm : Measurable (Function.uncurry fun α θ : ℝ => f θ * vpK H (α - θ) * ‖K α‖ ^ 2) :=
        ((hf_meas.comp measurable_snd).mul ((vpK_continuous H).measurable.comp (measurable_fst.sub measurable_snd))).mul
          ((hK_cont.norm.pow 2).measurable.comp measurable_fst)
      refine (integrable_const (Bf * (5 * (H : ℝ)) * (B.card : ℝ) ^ 2)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nn p.2), abs_of_nonneg (sq_nonneg ‖K p.1‖)]
      have h1 : f p.2 * |vpK H (p.1 - p.2)| ≤ Bf * (5 * (H : ℝ)) :=
        mul_le_mul (hf_bd _) (hvp_bd _) (abs_nonneg _) hBf_nn
      exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (hK_bd _) 2) (sq_nonneg _) (by positivity)
    have hswap := MeasureTheory.integral_integral_swap hjoint
    have hinner_K : ∀ θ : ℝ, ∫ α in (0 : ℝ)..1, vpK H (α - θ) * ‖K α‖ ^ 2 = ‖K θ‖ ^ 2 := by
      intro θ
      have hC : (((∫ α in (0 : ℝ)..1, vpK H (α - θ) * ‖K α‖ ^ 2 : ℝ) : ℂ)) = ((‖K θ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        have hKsq : ∀ x : ℝ, ((‖K x‖ ^ 2 : ℝ) : ℂ) =
            ∑ r₁ ∈ B, ∑ r₂ ∈ B, e (((sgn * (2 * ((r₁ ^ 2 : ℕ) : ℤ) - 2 * ((r₂ ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) * x) := by
          intro x
          rw [Complex.ofReal_pow, ← Complex.mul_conj']
          dsimp only [K]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [← e_neg, ← e_add]; congr 1; push_cast; ring
        have hpt : ∀ α : ℝ, ((vpK H (α - θ) * ‖K α‖ ^ 2 : ℝ) : ℂ) =
            ∑ r₁ ∈ B, ∑ r₂ ∈ B,
              (vpK H (α - θ) : ℂ) * e (((sgn * (2 * ((r₁ ^ 2 : ℕ) : ℤ) - 2 * ((r₂ ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) * α) := by
          intro α
          rw [Complex.ofReal_mul, hKsq α, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
        simp_rw [hpt]
        have hint : ∀ r₁ r₂ : ℕ, IntervalIntegrable
            (fun α : ℝ => (vpK H (α - θ) : ℂ) *
              e (((sgn * (2 * ((r₁ ^ 2 : ℕ) : ℤ) - 2 * ((r₂ ^ 2 : ℕ) : ℤ)) : ℤ) : ℝ) * α)) volume 0 1 := fun _ _ =>
          (((Complex.continuous_ofReal.comp (vpK_continuous H)).comp (continuous_id.sub continuous_const)).mul
            (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        rw [intervalIntegral_sum_finset _ _ 0 1 fun r₁ _ =>
          intervalIntegrable_sum_finset _ _ 0 1 fun r₂ _ => hint r₁ r₂, hKsq θ]
        refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        rw [intervalIntegral_sum_finset _ _ 0 1 fun r₂ _ => hint r₁ r₂]
        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
        set m : ℤ := sgn * (2 * ((r₁ ^ 2 : ℕ) : ℤ) - 2 * ((r₂ ^ 2 : ℕ) : ℤ))
        have hm_le : m.natAbs ≤ H := by
          have h1 := hB_H r₁ hr₁
          have h2 := hB_H r₂ hr₂
          dsimp only [m]; rcases hsgn with rfl | rfl <;> omega
        have hsh : ∫ α in (0 : ℝ)..1, (vpK H (α - θ) : ℂ) * e ((m : ℝ) * α) =
            e ((m : ℝ) * θ) * ∫ u in (0 : ℝ)..1, (vpK H u : ℂ) * e ((m : ℝ) * u) := by
          rw [← intervalIntegral.integral_const_mul]
          have hsub : ∫ α in (0 : ℝ)..1, (vpK H (α - θ) : ℂ) * e ((m : ℝ) * α) =
              ∫ u in (0 - θ)..(1 - θ), e ((m : ℝ) * θ) * ((vpK H u : ℂ) * e ((m : ℝ) * u)) := by
            rw [← intervalIntegral.integral_comp_sub_right
              (f := fun u => e ((m : ℝ) * θ) * ((vpK H u : ℂ) * e ((m : ℝ) * u))) (d := θ)]
            refine intervalIntegral.integral_congr fun α _ => ?_
            have : e ((m : ℝ) * θ) * e ((m : ℝ) * (α - θ)) = e ((m : ℝ) * α) := by
              rw [← e_add]; congr 1; ring
            calc (vpK H (α - θ) : ℂ) * e ((m : ℝ) * α)
                = (vpK H (α - θ) : ℂ) * (e ((m : ℝ) * θ) * e ((m : ℝ) * (α - θ))) := by rw [this]
              _ = _ := by ring
          rw [hsub]
          have hper : Function.Periodic (fun u => e ((m : ℝ) * θ) * ((vpK H u : ℂ) * e ((m : ℝ) * u))) 1 := fun u => by
            dsimp only; rw [vpK_periodic H u, mul_add, mul_one, e_periodic]
          have hsh' := hper.intervalIntegral_add_eq (0 - θ) 0
          have htop : (0 - θ) + 1 = 1 - θ := by ring
          rw [htop, zero_add] at hsh'
          exact hsh'
        rw [hsh, integral_vpK_e_int hH1 hm_le, mul_one]
      exact Complex.ofReal_injective hC
    calc ∫ θ in (0 : ℝ)..1, f θ * ‖K θ‖ ^ 2
        = ∫ θ in (0 : ℝ)..1, f θ * (∫ α in (0 : ℝ)..1, vpK H (α - θ) * ‖K α‖ ^ 2) := by
            refine intervalIntegral.integral_congr fun θ _ => by rw [hinner_K θ]
      _ = ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ α in Set.Ioc (0 : ℝ) 1, f θ * vpK H (α - θ) * ‖K α‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le zero_le_one]
            refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
            rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun α _ => by ring
      _ = ∫ α in Set.Ioc (0 : ℝ) 1, ∫ θ in Set.Ioc (0 : ℝ) 1, f θ * vpK H (α - θ) * ‖K α‖ ^ 2 := hswap.symm
      _ = ∫ α in (0 : ℝ)..1, g α * ‖K α‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le zero_le_one]
            refine setIntegral_congr_fun measurableSet_Ioc fun α _ => ?_
            dsimp only [g]
            rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_mul_const]
  -- Step 2: Pointwise L^∞ bound |g(α)| ≤ 18 * H * M_loc and L^1 bound ∫_0^1 |g(α)| ≤ 3 * L1
  have hg_abs_le : ∀ α : ℝ, |g α| ≤
      2 * (∫ θ in (0 : ℝ)..1, f θ * fejerK (2 * H) (α - θ)) +
      (∫ θ in (0 : ℝ)..1, f θ * fejerK H (α - θ)) := by
    intro α
    have hi2H : IntervalIntegrable (fun θ => f θ * fejerK (2 * H) (α - θ)) volume 0 1 :=
      (intervalIntegrable_const (c := Bf * ((2 * H : ℕ) : ℝ))).mono_fun'
        (hf_meas.mul ((fejerK_continuous (2 * H)).measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => by
          dsimp only
          rw [Real.norm_of_nonneg (mul_nonneg (hf_nn θ) (fejerK_nonneg _ _))]
          exact mul_le_mul (hf_bd θ) (fejerK_le_N h2H1 _) (fejerK_nonneg _ _) hBf_nn)
    have hiH : IntervalIntegrable (fun θ => f θ * fejerK H (α - θ)) volume 0 1 :=
      (intervalIntegrable_const (c := Bf * (H : ℝ))).mono_fun'
        (hf_meas.mul ((fejerK_continuous H).measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => by
          dsimp only
          rw [Real.norm_of_nonneg (mul_nonneg (hf_nn θ) (fejerK_nonneg _ _))]
          exact mul_le_mul (hf_bd θ) (fejerK_le_N hH1 _) (fejerK_nonneg _ _) hBf_nn)
    have hge_eq : g α = 2 * (∫ θ in (0 : ℝ)..1, f θ * fejerK (2 * H) (α - θ)) -
        (∫ θ in (0 : ℝ)..1, f θ * fejerK H (α - θ)) := by
      dsimp only [g, vpK]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi2H.const_mul 2) hiH]
      exact intervalIntegral.integral_congr fun θ _ => by ring
    rw [hge_eq]
    have h1 : 0 ≤ ∫ θ in (0 : ℝ)..1, f θ * fejerK (2 * H) (α - θ) :=
      intervalIntegral.integral_nonneg zero_le_one fun θ _ => mul_nonneg (hf_nn θ) (fejerK_nonneg _ _)
    have h2 : 0 ≤ ∫ θ in (0 : ℝ)..1, f θ * fejerK H (α - θ) :=
      intervalIntegral.integral_nonneg zero_le_one fun θ _ => mul_nonneg (hf_nn θ) (fejerK_nonneg _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg_sup : ∀ α : ℝ, |g α| ≤ 18 * (H : ℝ) * M_loc := fun α => by
    have h1 := fejerK_conv_le hH (by omega : H ≤ 2 * H) le_rfl hf_meas hf_per hf_nn hf_bd hM_loc α
    have h2 := fejerK_conv_le hH le_rfl (by omega : H ≤ 2 * H) hf_meas hf_per hf_nn hf_bd hM_loc α
    linarith [hg_abs_le α]
  have hfejer_L1 : ∀ N : ℕ, 1 ≤ N →
      ∫ α in (0 : ℝ)..1, (∫ θ in (0 : ℝ)..1, f θ * fejerK N (α - θ)) = ∫ θ in (0 : ℝ)..1, f θ := by
    intro N hN1
    have hjointN : Integrable (Function.uncurry fun α θ : ℝ => f θ * fejerK N (α - θ))
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const (Bf * (N : ℝ))).mono'
        ((hf_meas.comp measurable_snd).mul ((fejerK_continuous N).measurable.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          dsimp only [Function.uncurry]
          rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (fejerK_nonneg N _))]
          exact mul_le_mul (hf_bd _) (fejerK_le_N hN1 _) (fejerK_nonneg N _) hBf_nn)
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [MeasureTheory.integral_integral_swap hjointN]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_right (f := fejerK N) (d := θ)]
    have hsh := (fejerK_periodic N).intervalIntegral_add_eq (0 - θ) 0
    have htop : (0 - θ) + 1 = 1 - θ := by ring
    rw [htop, zero_add] at hsh
    rw [hsh, integral_fejerK_eq_one hN1, mul_one]
  have hg_meas : Measurable g := by
    have hjoint : Measurable (fun p : ℝ × ℝ => f p.2 * vpK H (p.1 - p.2)) :=
      (hf_meas.comp measurable_snd).mul ((vpK_continuous H).measurable.comp (measurable_fst.sub measurable_snd))
    have hm := hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
    have heq : g = fun α => ∫ θ, f θ * vpK H (α - θ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      ext α; exact intervalIntegral.integral_of_le zero_le_one
    rw [heq]; exact hm.measurable
  have hg_abs_i : IntervalIntegrable (fun α => |g α|) volume 0 1 :=
    (intervalIntegrable_const (c := 18 * (H : ℝ) * M_loc)).mono_fun' hg_meas.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by dsimp only; rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hg_sup α)
  have hg_L1 : ∫ α in (0 : ℝ)..1, |g α| ≤ 3 * L1 := by
    have hfejer_i : ∀ N : ℕ, 1 ≤ N →
        IntervalIntegrable (fun α => ∫ θ in (0 : ℝ)..1, f θ * fejerK N (α - θ)) volume 0 1 := fun N hN1 => by
      have hm : Measurable (fun α => ∫ θ in (0 : ℝ)..1, f θ * fejerK N (α - θ)) := by
        have hj : Measurable (fun p : ℝ × ℝ => f p.2 * fejerK N (p.1 - p.2)) :=
          (hf_meas.comp measurable_snd).mul ((fejerK_continuous N).measurable.comp (measurable_fst.sub measurable_snd))
        have heq : (fun α => ∫ θ in (0 : ℝ)..1, f θ * fejerK N (α - θ)) =
            fun α => ∫ θ, f θ * fejerK N (α - θ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          ext α; exact intervalIntegral.integral_of_le zero_le_one
        rw [heq]; exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable
      refine (intervalIntegrable_const (c := Bf * (N : ℝ))).mono_fun' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => ?_)
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..1, f θ * fejerK N (α - θ) :=
        intervalIntegral.integral_nonneg zero_le_one fun θ _ => mul_nonneg (hf_nn θ) (fejerK_nonneg N _)
      dsimp only
      rw [Real.norm_of_nonneg hnn]
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, f θ * fejerK N (α - θ) ≤ Bf * (N : ℝ) := fun θ _ =>
        mul_le_mul (hf_bd θ) (fejerK_le_N hN1 _) (fejerK_nonneg N _) hBf_nn
      have hiN : IntervalIntegrable (fun θ => f θ * fejerK N (α - θ)) volume 0 1 :=
        (intervalIntegrable_const (c := Bf * (N : ℝ))).mono_fun'
          (hf_meas.mul ((fejerK_continuous N).measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun θ => by
            dsimp only
            rw [Real.norm_of_nonneg (mul_nonneg (hf_nn θ) (fejerK_nonneg N _))]
            exact mul_le_mul (hf_bd θ) (fejerK_le_N hN1 _) (fejerK_nonneg N _) hBf_nn)
      exact (intervalIntegral.integral_mono_on zero_le_one hiN intervalIntegrable_const hpt).trans_eq (by simp)
    have hm := intervalIntegral.integral_mono_on zero_le_one hg_abs_i
      (((hfejer_i (2 * H) h2H1).const_mul 2).add (hfejer_i H hH1)) (fun α _ => hg_abs_le α)
    rw [intervalIntegral.integral_add ((hfejer_i (2 * H) h2H1).const_mul 2) (hfejer_i H hH1),
      intervalIntegral.integral_const_mul, hfejer_L1 (2 * H) h2H1, hfejer_L1 H hH1] at hm
    linarith
  have hg2_i : IntervalIntegrable (fun α => |g α| ^ 2) volume 0 1 :=
    (intervalIntegrable_const (c := (18 * (H : ℝ) * M_loc) ^ 2)).mono_fun'
      (hg_meas.abs.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_sup α) 2)
  have hg_L2 : ∫ α in (0 : ℝ)..1, |g α| ^ 2 ≤ 54 * (H : ℝ) * M_loc * L1 := by
    have hm := intervalIntegral.integral_mono_on zero_le_one hg2_i
      (hg_abs_i.const_mul (18 * (H : ℝ) * M_loc)) fun α _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hg_sup α) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hm
    calc _ ≤ (18 * (H : ℝ) * M_loc) * (3 * L1) :=
          hm.trans (mul_le_mul_of_nonneg_left hg_L1 (by positivity))
      _ = 54 * (H : ℝ) * M_loc * L1 := by ring
  -- Step 3: Cauchy-Schwarz on ∫ |g(α)| * ‖K(α)‖^2 dα
  have hK2_i : IntervalIntegrable (fun α => (‖K α‖ ^ 2) ^ 2) volume 0 1 :=
    ((hK_cont.norm.pow 2).pow 2).intervalIntegrable 0 1
  have hgK_i : IntervalIntegrable (fun α => g α * ‖K α‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_const (c := 18 * (H : ℝ) * M_loc * (B.card : ℝ) ^ 2)).mono_fun'
      (hg_meas.mul (hK_cont.norm.pow 2).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖K α‖)]
        exact mul_le_mul (hg_sup α) (pow_le_pow_left₀ (norm_nonneg _) (hK_bd α) 2) (sq_nonneg _) (by positivity))
  have habsK_i : IntervalIntegrable (fun α => |g α| * ‖K α‖ ^ 2) volume 0 1 := by
    have heq : (fun α => |g α| * ‖K α‖ ^ 2) = fun α => ‖g α * ‖K α‖ ^ 2‖ := by
      ext α; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖K α‖)]
    rw [heq]; exact hgK_i.norm
  have hcs := integral_mul_le_sqrt_mul_sqrt (fun α => abs_nonneg (g α)) (fun α => sq_nonneg ‖K α‖)
    hg2_i hK2_i habsK_i
  have hK4 : (fun α => (‖K α‖ ^ 2) ^ 2) = fun α => ‖K α‖ ^ 4 := by ext α; ring
  rw [hK4] at hcs
  have hle_abs : ∫ α in (0 : ℝ)..1, g α * ‖K α‖ ^ 2 ≤ ∫ α in (0 : ℝ)..1, |g α| * ‖K α‖ ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one hgK_i habsK_i fun α _ =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  rw [hconv_eq]
  exact (hle_abs.trans hcs).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg_L2) (Real.sqrt_nonneg _))



end KcPWPS

end

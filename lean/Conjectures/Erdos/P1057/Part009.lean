import Conjectures.Erdos.P1057.Part008

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQSlotChoices (c L : ℝ) (r jStar : ℕ)
    (slot : (candidateQIndices c L) × Fin r) : Finset ℕ :=
  if slot.1.val = jStar ∧ slot.2.val = 0 then candidateRoughBand c L jStar
  else candidateQBand (c * L) slot.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQWeight (c L : ℝ) (r jStar n : ℕ) : ℝ :=
  orderedSlotWeight (candidateQSlotChoices c L r jStar)
    ((r.factorial : ℝ) ^ (candidateQIndices c L).card) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQHarmonicMass (c L : ℝ) (r jStar : ℕ) : ℝ :=
  ∑' n : ℕ, candidateQWeight c L r jStar n / (n : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_weight_nonneg (c L : ℝ) (r jStar n : ℕ) :
    0 ≤ candidateQWeight c L r jStar n :=
  ordered_slot_weight_nonneg _ (by positivity) n
section
variable
  (c L : ℝ)
  (r jStar : ℕ)
include c L r jStar
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_harmonic_summable  :
    Summable (fun n : ℕ => candidateQWeight c L r jStar n / (n : ℝ)) :=
  ordered_slot_harmonic_summable _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_harmonic_eq_product  :
    candidateQHarmonicMass c L r jStar =
      (∏ slot : (candidateQIndices c L) × Fin r,
        ∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ)) /
          ((r.factorial : ℝ) ^ (candidateQIndices c L).card) :=
  ordered_slot_harmonic_sum _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_slot_harmonic_nonneg
    (slot : (candidateQIndices c L) × Fin r) :
    0 ≤ ∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ) :=
  sum_nonneg (fun _ _ => by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_slot_nonzero
    (slot : (candidateQIndices c L) × Fin r) {n : ℕ}
    (hn : n ∈ candidateQSlotChoices c L r jStar slot) : n ≠ 0 := by
  unfold candidateQSlotChoices at hn
  split_ifs at hn
  · exact (roughBand_pos hn).ne'
  · exact (mem_filter.mp hn).2.ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_weight_zero_at_zero  :
    candidateQWeight c L r jStar 0 = 0 := by
  classical
  unfold candidateQWeight orderedSlotWeight
  apply sum_eq_zero
  intro x _
  have hprod : orderedSlotProduct (candidateQSlotChoices c L r jStar) x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro slot _
    exact candidate_Q_slot_nonzero c L r jStar slot (x slot).property
  exact if_neg hprod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_harmonic_eq_group_product  :
    candidateQHarmonicMass c L r jStar =
      ∏ j : candidateQIndices c L,
        (∏ k : Fin r, ∑ p ∈ candidateQSlotChoices c L r jStar (j, k), 1 / (p : ℝ)) /
          (r.factorial : ℝ) := by
  classical
  rw [candidate_Q_harmonic_eq_product, Fintype.prod_prod_type]
  simp only [prod_div_distrib, prod_const, card_univ, Fintype.card_coe]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_le_with_one_exception {I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → ℝ) (P : I → Prop) {V Z : ℝ}
    (hV : 1 ≤ V) (hZ : 1 ≤ Z)
    (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hsmall : ∀ i ∈ s, ¬P i → f i ≤ V)
    (hlarge : ∀ i ∈ s, P i → f i ≤ Z)
    (hunique : ∀ i ∈ s, ∀ j ∈ s, P i → P j → i = j) :
    (∏ i ∈ s, f i) ≤ Z * V^s.card := by
  classical
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨a, ha, hPa⟩ := h
    rw [← mul_prod_erase s f ha]
    have hprod : (∏ i ∈ s.erase a, f i) ≤ V^(s.erase a).card := by
      rw [← prod_const]
      apply prod_le_prod₀ (fun i hi => hf0 i (mem_of_mem_erase hi))
      intro i hi
      apply hsmall i (mem_of_mem_erase hi)
      intro hPi
      exact (mem_erase.mp hi).1 (hunique i (mem_of_mem_erase hi) a ha hPi hPa)
    refine (mul_le_mul (hlarge a ha hPa) hprod
      (prod_nonneg (fun i hi => hf0 i (mem_of_mem_erase hi))) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV (card_erase_le)) (by linarith)
  · have hprod : (∏ i ∈ s, f i) ≤ V^s.card := by
      rw [← prod_const]
      exact prod_le_prod₀ hf0 (fun i hi => hsmall i hi (fun hp => h ⟨i, hi, hp⟩))
    exact hprod.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hZ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_lower_of_log_card {I : Type*} (s : Finset I) (f : I → ℝ)
    {v L K : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hL : 0 < L)
    (hf : ∀ i ∈ s, v ≤ f i) (hcard : (s.card : ℝ) ≤ K * Real.log L) :
    L^(K * Real.log v) ≤ ∏ i ∈ s, f i := by
  have hvlog : Real.log v ≤ 0 := Real.log_nonpos hv.le hv1
  calc
    _ = Real.exp ((K * Real.log L) * Real.log v) := by
      rw [Real.rpow_def_of_pos hL]
      congr 1
      ring
    _ ≤ Real.exp ((s.card : ℝ) * Real.log v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hcard hvlog)
    _ = v^s.card := by rw [Real.exp_nat_mul, Real.exp_log hv]
    _ = ∏ _i ∈ s, v := by simp
    _ ≤ ∏ i ∈ s, f i := prod_le_prod₀ (fun _ _ => hv.le) hf
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_harmonic_lower_of_slot_bounds {c L a v K : ℝ} {r jStar : ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hv : 0 ≤ v) (hL : 0 < L)
    (hav : a ≤ v^r / (r.factorial : ℝ))
    (hslot : ∀ slot : (candidateQIndices c L) × Fin r,
      v ≤ ∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ))
    (hcard : ((candidateQIndices c L).card : ℝ) ≤ K * Real.log L) :
    L^(K * Real.log a) ≤ candidateQHarmonicMass c L r jStar := by
  classical
  rw [candidate_Q_harmonic_eq_group_product]
  apply product_lower_of_log_card univ _ ha ha1 hL _ (by simpa using hcard)
  intro j _
  refine hav.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  calc
    v^r = ∏ _k : Fin r, v := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => hv) (fun k _ => hslot (j, k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_harmonic_upper_of_slot_bounds {c L V Z K : ℝ} {r jStar : ℕ}
    (hV : 1 ≤ V) (hZ : 1 ≤ Z) (hL : 0 < L)
    (hsmall : ∀ slot : (candidateQIndices c L) × Fin r,
      ¬(slot.1.val = jStar ∧ slot.2.val = 0) →
      (∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ)) ≤ V)
    (hlarge : ∀ slot : (candidateQIndices c L) × Fin r,
      slot.1.val = jStar ∧ slot.2.val = 0 →
      (∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ)) ≤ Z)
    (hcard : ((candidateQIndices c L).card : ℝ) ≤ K * Real.log L) :
    candidateQHarmonicMass c L r jStar ≤ Z * L^((r : ℝ) * K * Real.log V) := by
  classical
  rw [candidate_Q_harmonic_eq_product]
  let f : (candidateQIndices c L) × Fin r → ℝ := fun slot =>
    ∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ)
  have hf0 : ∀ slot, 0 ≤ f slot := candidate_Q_slot_harmonic_nonneg c L r jStar
  have hnorm : 1 ≤ (r.factorial : ℝ)^(candidateQIndices c L).card :=
    one_le_pow₀ (by exact_mod_cast Nat.factorial_pos r)
  have hprod := product_le_with_one_exception univ f
    (fun slot => slot.1.val = jStar ∧ slot.2.val = 0) hV hZ
    (fun slot _ => hf0 slot) (fun slot _ => hsmall slot) (fun slot _ => hlarge slot) (by
      intro i _ j _ hi hj
      exact Prod.ext (Subtype.ext (hi.1.trans hj.1.symm)) (Fin.ext (hi.2.trans hj.2.symm)))
  have hcardslot : ((univ : Finset ((candidateQIndices c L) × Fin r)).card : ℝ) ≤
      ((r : ℝ) * K) * Real.log L := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg r)
    nlinarith only [h]
  have hp := group_product_bound_of_log_card univ (fun _slot : (candidateQIndices c L) × Fin r => V)
    hV hL (fun _ _ => by linarith) (fun _ _ => le_rfl) hcardslot
  simp only [prod_const] at hp
  exact (div_le_self (prod_nonneg (fun slot _ => hf0 slot)) hnorm).trans
    (hprod.trans (mul_le_mul_of_nonneg_left hp (by linarith)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_Q_harmonic_polynomial_bounds {c : ℝ} (hc : 0 < c) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ jStar : ℕ, ∀ᶠ L : ℝ in atTop,
      L^(-C) ≤ candidateQHarmonicMass c L r jStar ∧
      candidateQHarmonicMass c L r jStar ≤ L^C := by
  obtain ⟨vl, vu, hvl, hvu, hbands⟩ := exists_candidateQBands_bounds hc
  obtain ⟨vr, hvr, hrough⟩ := exists_candidate_rough_slot_harmonic_bounds hc
  let v : ℝ := min vl vr
  let V : ℝ := max 1 vu
  let K : ℝ := 1 / Real.log 2 + 1
  let a : ℝ := min 1 (v^r / (r.factorial : ℝ))
  let D : ℝ := K * Real.log a
  let E : ℝ := (r : ℝ) * K * Real.log V
  let C : ℝ := max (-D) (E + 2)
  have hv : 0 < v := lt_min hvl hvr
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hV : 1 ≤ V := le_max_left _ _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) (Real.log_nonneg hV)
  have hC0 : 0 ≤ C := (by linarith : 0 ≤ E + 2).trans (le_max_right _ _)
  refine ⟨C, hC0, ?_⟩
  intro jStar
  filter_upwards [hbands, hrough jStar, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (1 + (6/5 : ℝ) * c)] with L hb hr hL hLbig
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hslots : ∀ slot : (candidateQIndices c L) × Fin r,
      v ≤ ∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ) := by
    intro slot
    unfold candidateQSlotChoices
    split_ifs
    · exact (min_le_right vl vr).trans hr.1
    · exact (min_le_left vl vr).trans ((hb.2.2 slot.1.val slot.1.property).2.2.1)
  have hlo : L^D ≤ candidateQHarmonicMass c L r jStar :=
    candidate_Q_harmonic_lower_of_slot_bounds ha ha1 hv.le hL0 (min_le_right _ _) hslots hb.2.1
  have hZ : 1 ≤ 1 + (6/5 : ℝ) * c * L := le_add_of_nonneg_right (by positivity)
  have hhi : candidateQHarmonicMass c L r jStar ≤
      (1 + (6/5 : ℝ) * c * L) * L^E := by
    apply candidate_Q_harmonic_upper_of_slot_bounds hV hZ hL0 _ _ hb.2.1
    · intro slot hslot
      rw [candidateQSlotChoices, if_neg hslot]
      exact ((hb.2.2 slot.1.val slot.1.property).2.2.2).trans (le_max_right 1 vu)
    · intro slot hslot
      rw [candidateQSlotChoices, if_pos hslot]
      exact hr.2
  have hZL : 1 + (6/5 : ℝ) * c * L ≤ L^2 := by
    calc
      _ ≤ L * (1 + (6/5 : ℝ) * c) := by nlinarith
      _ ≤ L * L := mul_le_mul_of_nonneg_left hLbig hL0.le
      _ = _ := by ring
  have hpow : (1 + (6/5 : ℝ) * c * L) * L^E ≤ L^(E + 2) := by
    calc
      _ ≤ L^2 * L^E := mul_le_mul_of_nonneg_right hZL (Real.rpow_nonneg hL0.le E)
      _ = L^(E + 2) := by rw [Real.rpow_add hL0, Real.rpow_two]; ring
  constructor
  · refine (Real.rpow_le_rpow_of_exponent_le hL ?_).trans hlo
    have hDC : -D ≤ C := le_max_left _ _
    linarith
  · exact hhi.trans (hpow.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)))
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBand_card_eq_counting_sub {A B : ℝ} (hAB : A ≤ B) :
    ((primeBand A B).card : ℝ) = primeCountingReal B - primeCountingReal A := by
  have hfloor := Nat.floor_le_floor hAB
  have hset : Ioc ⌊A⌋₊ ⌊B⌋₊ = Ico (⌊A⌋₊ + 1) (⌊B⌋₊ + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have hsum := sum_Ico_eq_sub (fun n : ℕ => if n.Prime then (1 : ℝ) else 0)
    (Nat.add_le_add_right hfloor 1)
  rw [← hset] at hsum
  rw [sum_boole] at hsum
  simpa only [primeBand, primeCountingReal_eq_sum, Nat.range_succ_eq_Icc_zero] using hsum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBandHarmonic_card_bounds {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ((primeBand A B).card : ℝ) / B ≤ primeBandHarmonic A B ∧
      primeBandHarmonic A B ≤ ((primeBand A B).card : ℝ) / A := by
  have hB : 0 < B := hA.trans_le hAB
  have hlow : (∑ _p ∈ primeBand A B, 1 / B) ≤ primeBandHarmonic A B := by
    apply sum_le_sum
    intro p hp
    have hdata := (mem_primeBand_iff hA.le hB.le p).mp hp
    exact one_div_le_one_div_of_le (hA.trans hdata.2.1) hdata.2.2
  have hhigh : primeBandHarmonic A B ≤ ∑ _p ∈ primeBand A B, 1 / A := by
    apply sum_le_sum
    intro p hp
    have hdata := (mem_primeBand_iff hA.le hB.le p).mp hp
    exact one_div_le_one_div_of_le hA hdata.2.1.le
  simpa only [sum_const, nsmul_eq_mul, mul_one_div] using And.intro hlow hhigh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBandHarmonic_fixed_ratio_bounds_of_counting {A R a b : ℝ}
    (hA : 1 < A) (hR : 1 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlog : Real.log (R * A) ≤ 2 * Real.log A)
    (hlow : a * (R * A) / Real.log (R * A) ≤ primeCountingReal (R * A))
    (hup : primeCountingReal A ≤ b * A / Real.log A)
    (hupR : primeCountingReal (R * A) ≤ b * (R * A) / Real.log (R * A)) :
    (a / 2 - b / R) / Real.log A ≤ primeBandHarmonic A (R * A) ∧
      primeBandHarmonic A (R * A) ≤ R * b / Real.log A := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hAB : A ≤ R * A := le_mul_of_one_le_left hA0.le hR
  have hRA : 1 < R * A := hA.trans_le hAB
  have hlA : 0 < Real.log A := Real.log_pos hA
  have hlRA : 0 < Real.log (R * A) := Real.log_pos hRA
  have hlogs : Real.log A ≤ Real.log (R * A) := Real.log_le_log hA0 hAB
  obtain ⟨hcardlo, hcardhi⟩ := primeBandHarmonic_card_bounds hA0 hAB
  rw [primeBand_card_eq_counting_sub hAB] at hcardlo hcardhi
  constructor
  · have hlow' : a * (R * A) / (2 * Real.log A) ≤ primeCountingReal (R * A) :=
      (div_le_div_of_nonneg_left (by positivity) hlRA hlog).trans hlow
    have hdiff := sub_le_sub hlow' hup
    refine (le_trans ?_ (div_le_div_of_nonneg_right hdiff (by positivity))).trans hcardlo
    have heq : (a / 2 - b / R) / Real.log A =
        (a * (R * A) / (2 * Real.log A) - b * A / Real.log A) / (R * A) := by
      field_simp
    exact heq.le
  · have hdiff : primeCountingReal (R * A) - primeCountingReal A ≤
        b * (R * A) / Real.log A := by
      have h : b * (R * A) / Real.log (R * A) ≤ b * (R * A) / Real.log A :=
        div_le_div_of_nonneg_left (by positivity) hlA hlogs
      have h' := hupR.trans h
      linarith [primeCountingReal_nonneg A]
    refine hcardhi.trans ((div_le_div_of_nonneg_right hdiff hA0.le).trans ?_)
    have heq : (b * (R * A) / Real.log A) / A = R * b / Real.log A := by field_simp
    exact heq.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_prime_window_lower_constant_pos : 0 < (2 * Real.log 2 - 1) / 16 := by
  linarith [Real.log_two_gt_d9]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_wide_prime_window_harmonic_bounds :
    ∀ᶠ y : ℝ in atTop,
      ((2 * Real.log 2 - 1) / 16) / Real.log y ≤ primeBandHarmonic y (16 * y) ∧
      primeBandHarmonic y (16 * y) ≤ (16 * (Real.log 4 + 1)) / Real.log y := by
  obtain ⟨y0, hcount⟩ := eventually_atTop.mp eventually_primeCounting_chebyshev_bounds
  filter_upwards [eventually_ge_atTop y0, eventually_ge_atTop (16 : ℝ)] with y hy0 hy
  have hy1 : 1 < y := by linarith
  have hyle : y ≤ 16 * y := by linarith
  have hcounty := hcount y hy0
  have hcount16 := hcount (16 * y) (hy0.trans hyle)
  have hlog : Real.log (16 * y) ≤ 2 * Real.log y := by
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by linarith : y ≠ 0)]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hy
    linarith
  have h := primeBandHarmonic_fixed_ratio_bounds_of_counting hy1 (by norm_num : (1 : ℝ) ≤ 16)
    prime_counting_lower_constant_pos.le prime_counting_upper_constant_pos.le
    hlog hcount16.1 hcounty.2 hcount16.2
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 2
  have hcoeff : (Real.log 2 / 2) / 2 - (Real.log 4 + 1) / 16 =
      (2 * Real.log 2 - 1) / 16 := by rw [hlog4]; ring
  simpa only [hcoeff] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_wide_prime_log_window_harmonic_bounds :
    ∀ᶠ t : ℝ in atTop,
      ((2 * Real.log 2 - 1) / 16) / t ≤
        primeBandHarmonic (Real.exp t) (Real.exp (t + Real.log 16)) ∧
      primeBandHarmonic (Real.exp t) (Real.exp (t + Real.log 16)) ≤
        (16 * (Real.log 4 + 1)) / t := by
  have h := Real.tendsto_exp_atTop.eventually eventually_wide_prime_window_harmonic_bounds
  simpa only [Real.log_exp, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16),
    mul_comm (Real.exp _) 16] using h
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_uniform_wide_prime_log_window {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, a * L ≤ t → t ≤ b * L →
      (((2 * Real.log 2 - 1) / 16) / b) / L ≤
        primeBandHarmonic (Real.exp t) (Real.exp (t + Real.log 16)) ∧
      primeBandHarmonic (Real.exp t) (Real.exp (t + Real.log 16)) ≤
        ((16 * (Real.log 4 + 1)) / a) / L := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp eventually_wide_prime_log_window_harmonic_bounds
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (t0 / a)] with L hL hlarge
  intro t hat htb
  have ht : 0 < t := (mul_pos ha hL).trans_le hat
  have hthreshold : t0 ≤ t := by
    have h := (div_le_iff₀ ha).mp hlarge
    nlinarith only [h, hat]
  obtain ⟨hlo, hhi⟩ := ht0 t hthreshold
  constructor
  · have h := div_le_div_of_nonneg_left wide_prime_window_lower_constant_pos.le ht htb
    have hid : (((2 * Real.log 2 - 1) / 16) / b) / L =
        ((2 * Real.log 2 - 1) / 16) / (b * L) := by ring
    rw [hid]
    exact h.trans hlo
  · have h := div_le_div_of_nonneg_left
      (show 0 ≤ 16 * (Real.log 4 + 1) by positivity) (mul_pos ha hL) hat
    have hid : ((16 * (Real.log 4 + 1)) / a) / L =
        (16 * (Real.log 4 + 1)) / (a * L) := by ring
    rw [hid]
    exact hhi.trans h
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeProductWindow (P : Finset ℕ) (r X : ℝ) : Finset ℕ :=
  P.filter (fun p => X < (p : ℝ) * r ∧ (p : ℝ) * r ≤ 16 * X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeProductWindow_eq_primeBand {P : Finset ℕ} {r X : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hr : 0 < r) (hX : 0 < X)
    (hsubset : primeBand (X / r) (16 * (X / r)) ⊆ P) :
    primeProductWindow P r X = primeBand (X / r) (16 * (X / r)) := by
  ext p
  rw [primeProductWindow, mem_filter, mem_primeBand_iff (by positivity) (by positivity)]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    refine ⟨hP p hp, (div_lt_iff₀ hr).mpr hlo, ?_⟩
    simpa only [mul_div_assoc] using (le_div_iff₀ hr).mpr hhi
  · rintro ⟨hpp, hlo, hhi⟩
    have hp : p ∈ primeBand (X / r) (16 * (X / r)) :=
      (mem_primeBand_iff (by positivity) (by positivity) p).mpr ⟨hpp, hlo, hhi⟩
    refine ⟨hsubset hp, (div_lt_iff₀ hr).mp hlo, ?_⟩
    have hhi' : (p : ℝ) ≤ (16 * X) / r := by simpa only [mul_div_assoc] using hhi
    exact (le_div_iff₀ hr).mp hhi'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBand_card_ge_lower_endpoint_mul_harmonic {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    A * primeBandHarmonic A B ≤ ((primeBand A B).card : ℝ) := by
  have h := (primeBandHarmonic_card_bounds hA hAB).2
  have h' := (le_div_iff₀ hA).mp h
  simpa only [mul_comm A] using h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeProductWindow_card_lower {P : Finset ℕ} {r X H : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hr : 0 < r) (hX : 0 < X)
    (hsubset : primeBand (X / r) (16 * (X / r)) ⊆ P)
    (hmass : H ≤ primeBandHarmonic (X / r) (16 * (X / r))) :
    (X / r) * H ≤ ((primeProductWindow P r X).card : ℝ) := by
  rw [primeProductWindow_eq_primeBand hP hr hX hsubset]
  refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans ?_
  exact primeBand_card_ge_lower_endpoint_mul_harmonic (by positivity) (by nlinarith [div_pos hX hr])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_primeProductWindow_card_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset ℕ) (r X : ℝ),
      (∀ p ∈ P, p.Prime) → 0 < r → 0 < X →
      primeBand (X / r) (16 * (X / r)) ⊆ P →
      a * L ≤ Real.log (X / r) → Real.log (X / r) ≤ b * L →
      (X / r) * ((((2 * Real.log 2 - 1) / 16) / b) / L) ≤
        ((primeProductWindow P r X).card : ℝ) := by
  filter_upwards [eventually_uniform_wide_prime_log_window ha hab] with L hL
  intro P r X hP hr hX hsubset hlo hhi
  apply primeProductWindow_card_lower hP hr hX hsubset
  have h := (hL (Real.log (X / r)) hlo hhi).1
  simpa only [Real.exp_add, Real.exp_log (div_pos hX hr),
    Real.exp_log (by norm_num : (0 : ℝ) < 16), mul_comm (X / r) 16] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_prime_window_subset_candidateQBand {c L r X : ℝ}
    (hr : 0 < r) (hX : 0 < X)
    (hlo : c * L ≤ Real.log (X / r))
    (hhi : Real.log (X / r) + Real.log 16 ≤ (6/5 : ℝ) * c * L) :
    primeBand (X / r) (16 * (X / r)) ⊆ candidateQBand (c * L) 0 := by
  have hlo' : Real.exp (c * L) ≤ X / r :=
    (Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log (div_pos hX hr))
  have hhi' : 16 * (X / r) ≤ Real.exp ((6/5 : ℝ) * c * L) := by
    have h := Real.exp_le_exp.mpr hhi
    simpa only [Real.exp_add, Real.exp_log (div_pos hX hr),
      Real.exp_log (by norm_num : (0 : ℝ) < 16), mul_comm (X / r) 16] using h
  simpa only [candidateQBand, dyadicPrimeBand, pow_zero, div_one, one_mul, mul_assoc] using
    primeBand_subset_of_bounds (by positivity : 0 ≤ X / r) (by positivity : 0 ≤ 16 * (X / r))
      (Real.exp_pos (c * L)).le (Real.exp_pos ((6/5 : ℝ) * c * L)).le hlo' hhi'
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSharedProduct {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (d : PhysicalSharedLists P J) : ℕ :=
  ∏ g, ∏ j, (d g j).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_empty_iff {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (L R : PhysicalMarkLists P J ell) :
    physicalSharedCompatible (fun _ => (∅ : Finset (Fin J))) L R ↔
      physicalSharedPrefix L = physicalSharedPrefix R := by
  constructor
  · intro h
    funext g
    apply Function.Embedding.ext
    intro j
    exact h g j (Finset.notMem_empty j)
  · intro h g j _
    exact congrArg (fun d : PhysicalSharedLists P J => d g j) h
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
include G P J ell aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_avoids_empty
    (L : PhysicalMarkLists P J ell) :
    physicalAuxAvoids (fun _ => (∅ : Finset (Fin J))) aux L := by
  intro g j
  exact False.elim (Finset.notMem_empty j.val j.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_list_admissible_empty_iff
    (L R : PhysicalMarkLists P J ell) :
    physicalListAdmissible (fun _ => (∅ : Finset (Fin J))) aux L R ↔
      physicalSharedPrefix L = physicalSharedPrefix R := by
  simp only [physicalListAdmissible, physical_aux_avoids_empty, and_true,
    physical_shared_empty_iff]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_mass_empty {G : Type*} [Fintype G] {P : G → Finset ℕ} {J : ℕ}
    (V : G → ℝ) (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J)))) :
    physicalAuxMass V (fun _ => (∅ : Finset (Fin J))) aux = 1 := by
  simp [physicalAuxMass]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_empty {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (L : PhysicalMarkLists P J ell) :
    physicalD (fun _ => (∅ : Finset (Fin J))) L aux =
      physicalSharedProduct (physicalSharedPrefix L) := by
  simp [physicalD, physicalGroupD, physicalSharedProduct, physical_shared_prefix_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_empty_prefix {G : Type*} [Fintype G] {P : G → Finset ℕ}
    {J ell : ℕ} (V : G → ℝ) (ζ : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ) (L R : PhysicalMarkLists P J ell) :
    physicalBarePatternScalar V (fun _ => (∅ : Finset (Fin J))) ζ
      (fun L _ _ => κ (physicalSharedPrefix L)) aux L R =
      if physicalSharedPrefix L = physicalSharedPrefix R then
        (physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell : ℂ) *
          κ (physicalSharedPrefix L) * physicalPhase ζ (physicalSharedProduct (physicalSharedPrefix L))
      else 0 := by
  simp only [physicalBarePatternScalar, physical_list_admissible_empty_iff,
    physical_aux_mass_empty, one_mul, physical_D_empty]
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fiber_bilinear_sum {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (π : X → Y) (a : X → ℂ) (b : Y → X → ℂ) (c : Y → ℂ) :
    (∑ d, (∑ x ∈ Finset.univ.filter (fun x => π x = d), a x) * c d *
      (∑ y ∈ Finset.univ.filter (fun y => π y = d), b d y)) =
      ∑ x, ∑ y, if π x = π y then a x * c (π x) * b (π x) y else 0 := by
  classical
  simp only [Finset.sum_filter]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    (∑ d, (if π x = d then a x else 0) * c d * (if π y = d then b d y else 0)) =
        ∑ d, if π x = d then (if π y = d then a x * c d * b d y else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ = _ := by simp [eq_comm]
end
section
open scoped BigOperators Classical
end
section
open scoped BigOperators
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResidueTranslationEquiv {G : Type*} {P : G → Finset ℕ} (h : ℤ) :
    PhysicalResidues P ≃ PhysicalResidues P where
  toFun r := physicalTranslateResidues r h
  invFun r := physicalTranslateResidues r (-h)
  left_inv r := by dsimp only; rw [physical_translate_residues_add]; simp [physical_translate_residues_zero]
  right_inv r := by dsimp only; rw [physical_translate_residues_add]; simp [physical_translate_residues_zero]
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_frequency_add (θ η : ℝ) (n : ℤ) :
    physicalReturnPhase (θ + η) n = physicalReturnPhase θ n * physicalReturnPhase η n := by
  unfold physicalReturnPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_scale (θ : ℝ) (c n : ℤ) :
    physicalReturnPhase θ (c * n) = physicalReturnPhase (θ * c) n := by
  unfold physicalReturnPhase
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_character_phase {R : Type*} [AddCommGroup R] [Finite R]
    (χ : AddChar R ℂ) (φ : ℤ →+ R) (c n : ℤ) :
    χ (φ (c * n)) =
      physicalReturnPhase ((Complex.arg (χ (φ c))) / (2 * Real.pi)) n := by
  have hunit : Complex.exp ((Complex.arg (χ (φ c)) : ℂ) * Complex.I) = χ (φ c) := by
    simpa only [χ.norm_apply, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (χ (φ c))
  have hdir : φ (c * n) = n • φ c := by
    rw [← map_zsmul]
    congr 1
    simp only [zsmul_eq_mul, Int.cast_id, mul_comm]
  rw [hdir, AddChar.map_zsmul_eq_zpow]
  calc
    χ (φ c) ^ n = Complex.exp ((Complex.arg (χ (φ c)) : ℂ) * Complex.I) ^ n :=
      congrArg (fun z : ℂ => z ^ n) hunit.symm
    _ = Complex.exp ((n : ℂ) * ((Complex.arg (χ (φ c)) : ℂ) * Complex.I)) :=
      (Complex.exp_int_mul _ n).symm
    _ = _ := by
      unfold physicalReturnPhase
      congr 1
      push_cast
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_character_return_frequency {R : Type*}
    [AddCommGroup R] [Finite R] (χ : AddChar R ℂ) (φ : ℤ →+ R) (θ : ℝ) (c : ℤ) :
    ∃ Θ : ℝ, ∀ n : ℤ,
      χ (φ (c * n)) * physicalReturnPhase θ (c * n) = physicalReturnPhase Θ n := by
  refine ⟨Complex.arg (χ (φ c)) / (2 * Real.pi) + θ * c, ?_⟩
  intro n
  rw [physical_character_phase, physicalReturnPhase_scale, physicalReturnPhase_frequency_add]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FixedTargetEdgeEvent (S J P : Type*) (eligible : Finset J) :=
  Σ U : Finset S, (U ↪ eligible) × UnrestrictedFreshLabels P U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FixedTargetEdgeEventValid {S J P : Type*} [Fintype J]
    [DecidableEq S] [DecidableEq P] (f : J ↪ P) (t : S ↪ P)
    {eligible : Finset J} (event : FixedTargetEdgeEvent S J P eligible) : Prop :=
  unrestrictedTargetLabels event.1 (fun s => f (event.2.1 s).val) event.2.2 = t ∧
    ∀ s, event.2.2 s ∉ univ.image f
section
variable
  {S J P : Type*}
  [sharedInstance1 : Fintype J]
  [sharedInstance2 : DecidableEq S]
  [sharedInstance3 : DecidableEq P]
  (f : J ↪ P)
  (t : S ↪ P)
  {eligible : Finset J}
  (event : FixedTargetEdgeEvent S J P eligible)
  (h : FixedTargetEdgeEventValid f t event)
include S J P sharedInstance1 sharedInstance2 sharedInstance3 f t eligible event h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_edge_event_matches  (s : event.1) :
    f (event.2.1 s).val = t s.val := by
  have hs := congrFun h.1 s.val
  rw [unrestrictedTargetLabels_promoted] at hs
  exact hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_edge_event_fresh  :
    event.2.2 = fun s => t s.val := by
  funext s
  have hs := congrFun h.1 s.val
  rw [unrestrictedTargetLabels_fresh] at hs
  exact hs
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_edge_event_slots {S J P : Type*} [Fintype S] [Fintype J]
    [DecidableEq S] [DecidableEq P] (f : J ↪ P) (t : S ↪ P)
    {eligible : Finset J} (event : FixedTargetEdgeEvent S J P eligible)
    (h : FixedTargetEdgeEventValid f t event) :
    event.1 = distinctPromotedTargetSlots f t := by
  apply distinct_promoted_slots_forced f t event.1
    (event.2.1.trans ⟨Subtype.val, Subtype.val_injective⟩)
    (fixed_target_edge_event_matches f t event h)
  intro s hs
  have hf := h.2 ⟨s, hs⟩
  rw [fixed_target_edge_event_fresh f t event h] at hf
  exact hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_edge_event_injection_unique {S J P : Type*} [Fintype J]
    [DecidableEq S] [DecidableEq P] (f : J ↪ P) (t : S ↪ P)
    {eligible : Finset J} (event : FixedTargetEdgeEvent S J P eligible)
    (h : FixedTargetEdgeEventValid f t event) (e : event.1 ↪ eligible)
    (he : ∀ s, f (e s).val = t s.val) : event.2.1 = e := by
  ext s
  exact f.injective ((fixed_target_edge_event_matches f t event h s).trans (he s).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fixedTargetCanonicalEvent {S J P : Type*}
    [Fintype S] [Fintype J] [DecidableEq P] (f : J ↪ P) (t : S ↪ P)
    {eligible : Finset J} (e : distinctPromotedTargetSlots f t ↪ eligible) :
    FixedTargetEdgeEvent S J P eligible :=
  ⟨distinctPromotedTargetSlots f t, e, distinctCanonicalFresh f t⟩
section
variable
  {S J P : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : Fintype J]
  [sharedInstance3 : DecidableEq S]
  [sharedInstance4 : DecidableEq P]
  (f : J ↪ P)
  (t : S ↪ P)
  {eligible : Finset J}
  (e : distinctPromotedTargetSlots f t ↪ eligible)
  (he : ∀ s, f (e s).val = t s.val)
include S J P sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4 f t eligible e he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_canonical_event_valid  :
    FixedTargetEdgeEventValid f t (fixedTargetCanonicalEvent f t e) := by
  exact ⟨distinct_unrestricted_target_labels f t eligible e he,
    distinct_canonical_fresh_outside_old f t⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_edge_event_unique
    (event : FixedTargetEdgeEvent S J P eligible)
    (h : FixedTargetEdgeEventValid f t event) :
    event = fixedTargetCanonicalEvent f t e := by
  rcases event with ⟨U, g, fresh⟩
  have hU := fixed_target_edge_event_slots f t ⟨U, g, fresh⟩ h
  change U = distinctPromotedTargetSlots f t at hU
  subst U
  have hg := fixed_target_edge_event_injection_unique f t
    ⟨distinctPromotedTargetSlots f t, g, fresh⟩ h e he
  have hf := fixed_target_edge_event_fresh f t
    ⟨distinctPromotedTargetSlots f t, g, fresh⟩ h
  change g = e at hg
  change fresh = distinctCanonicalFresh f t at hf
  rw [hg, hf]
  rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fixedTargetEdgeEvents {S J P : Type*}
    [Fintype S] [Fintype J] [Fintype P] [DecidableEq S] [DecidableEq P]
    (f : J ↪ P) (t : S ↪ P) (eligible : Finset J) :
    Finset (FixedTargetEdgeEvent S J P eligible) :=
  univ.filter (FixedTargetEdgeEventValid f t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_edge_events_eq_singleton {S J P : Type*}
    [Fintype S] [Fintype J] [Fintype P] [DecidableEq S] [DecidableEq P]
    (f : J ↪ P) (t : S ↪ P) (eligible : Finset J)
    (e : distinctPromotedTargetSlots f t ↪ eligible)
    (he : ∀ s, f (e s).val = t s.val) :
    fixedTargetEdgeEvents f t eligible = {fixedTargetCanonicalEvent f t e} := by
  ext event
  simp only [fixedTargetEdgeEvents, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · exact fixed_target_edge_event_unique f t e he event
  · intro h
    rw [h]
    exact fixed_target_canonical_event_valid f t e he
section
variable
  {S J P M : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : Fintype J]
  [sharedInstance3 : Fintype P]
  [sharedInstance4 : DecidableEq S]
  [sharedInstance5 : DecidableEq P]
  [sharedInstance6 : AddCommMonoid M]
  (f : J ↪ P)
  (t : S ↪ P)
  (eligible : Finset J)
  (e : distinctPromotedTargetSlots f t ↪ eligible)
  (he : ∀ s, f (e s).val = t s.val)
  (F : FixedTargetEdgeEvent S J P eligible → M)
include S J P M sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4 sharedInstance5 sharedInstance6 f t eligible e he F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_fixed_target_edge_events  :
    (∑ event ∈ fixedTargetEdgeEvents f t eligible, F event) =
      F (fixedTargetCanonicalEvent f t e) := by
  rw [fixed_target_edge_events_eq_singleton f t eligible e he, sum_singleton]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_fixed_target_edge_subsets_injections_fresh  :
    (∑ U : Finset S, ∑ g : U ↪ eligible, ∑ fresh : UnrestrictedFreshLabels P U,
      if FixedTargetEdgeEventValid f t ⟨U, g, fresh⟩ then F ⟨U, g, fresh⟩ else 0) =
      F (fixedTargetCanonicalEvent f t e) := by
  have h := sum_fixed_target_edge_events f t eligible e he F
  simpa only [fixedTargetEdgeEvents, sum_filter, Fintype.sum_sigma,
    Fintype.sum_prod_type] using h
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem canonical_promotion_mem_required {S J P : Type*}
    [Fintype S] [Fintype J] [DecidableEq P]
    (f : J ↪ P) (t : S ↪ P) (s : distinctPromotedTargetSlots f t) :
    distinctCanonicalPromotion f t s ∈ univ.filter (fun j => f j ∈ univ.image t) := by
  exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr
    ⟨s.val, mem_univ _, (distinct_canonical_promotion_matches f t s).symm⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def canonicalEligiblePromotion {S J P : Type*}
    [Fintype S] [Fintype J] [DecidableEq P]
    (f : J ↪ P) (t : S ↪ P) (eligible : Finset J)
    (h : univ.filter (fun j => f j ∈ univ.image t) ⊆ eligible) :
    distinctPromotedTargetSlots f t ↪ eligible where
  toFun s := ⟨distinctCanonicalPromotion f t s, h (canonical_promotion_mem_required f t s)⟩
  inj' := by
    intro s r hsr
    exact (distinctCanonicalPromotion f t).injective (congrArg Subtype.val hsr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem canonical_eligible_promotion_matches {S J P : Type*}
    [Fintype S] [Fintype J] [DecidableEq P]
    (f : J ↪ P) (t : S ↪ P) (eligible : Finset J)
    (h : univ.filter (fun j => f j ∈ univ.image t) ⊆ eligible)
    (s : distinctPromotedTargetSlots f t) :
    f (canonicalEligiblePromotion f t eligible h s).val = t s.val :=
  distinct_canonical_promotion_matches f t s
end
section
open Finset
open scoped Classical
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_fixed_target {P Z : Type*}
    [Fintype P] [DecidableEq P] {t N : ℕ}
    (source : Fin t → P) (old : Fin N → Z) (label : Z → P)
    (seed : P → Z) (transport : Z → Z) (hit : Z → Prop) (μ : P → ℝ)
    (ρ V : ℝ) (eligible : Finset (Fin N)) (B : ℕ)
    (f : Fin N ↪ P) (hlabel : ∀ j, label (old j) = f j) (target : Fin t ↪ P)
    (e : distinctPromotedTargetSlots f target ↪ eligible)
    (hmatch : ∀ s : distinctPromotedTargetSlots f target, f (e s).val = target s.val)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ eligible) → UnrestrictedFreshLabels P promotions → ℂ)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B
      (fun stores promotions g fresh =>
        if FixedTargetEdgeEventValid f target ⟨promotions, g, fresh⟩
          then phase stores promotions g fresh else 0) F =
      ∑ stores : Finset (Fin t),
        (unrestrictedEdgeEventMass source old seed transport hit μ ρ V stores
          (distinctPromotedTargetSlots f target) e (distinctCanonicalFresh f target) : ℂ) *
        phase stores (distinctPromotedTargetSlots f target) e (distinctCanonicalFresh f target) *
        (if (unrestrictedEdgeOutput source old seed transport stores
            (distinctPromotedTargetSlots f target) e).1 ≤ B then
          F target (unrestrictedEdgeOutput source old seed transport stores
            (distinctPromotedTargetSlots f target) e) else 0) := by
  classical
  unfold unrestrictedEdgeAction
  apply sum_congr rfl
  intro stores _
  have h := sum_fixed_target_edge_subsets_injections_fresh f target eligible e hmatch
    (fun event : FixedTargetEdgeEvent (Fin t) (Fin N) P eligible =>
      (unrestrictedEdgeEventMass source old seed transport hit μ ρ V stores
        event.1 event.2.1 event.2.2 : ℂ) *
      phase stores event.1 event.2.1 event.2.2 *
      (if (unrestrictedEdgeOutput source old seed transport stores event.1 event.2.1).1 ≤ B then
        F (unrestrictedEdgeTarget old label event.1 event.2.1 event.2.2)
          (unrestrictedEdgeOutput source old seed transport stores event.1 event.2.1) else 0))
  dsimp only [fixedTargetCanonicalEvent] at h
  rw [distinct_unrestricted_edge_target old label f hlabel target eligible e hmatch] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro fresh _
  by_cases hv : FixedTargetEdgeEventValid f target ⟨U, g, fresh⟩ <;>
    simp only [hv, if_true, if_false, mul_zero, zero_mul]
end
section
open Finset
open scoped Classical
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseParticleReadout {P : Type*} {R : P → Type*}
    (particle : Σ p, R p) (p : P) (h : particle.1 = p) : GhostPhaseState (R p) :=
  h ▸ some (some (some particle.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_particle_readout_eq {P : Type*} {R : P → Type*}
    (z : (p : P) → GhostPhaseState (R p)) (particle : Σ p, R p)
    (hp : z particle.1 = some (some (some particle.2)))
    (p : P) (h : particle.1 = p) : ghostPhaseParticleReadout particle p h = z p := by
  cases h
  exact hp.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_particle_readout_congr {P : Type*} {R : P → Type*}
    (x y : Σ p, R p) (p : P) (hx : x.1 = p) (hy : y.1 = p) (h : x = y) :
    ghostPhaseParticleReadout x p hx = ghostPhaseParticleReadout y p hy := by
  subst y
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseMemoryReadout {P : Type*} {R : P → Type*}
    (base : (p : P) → GhostPhaseState (R p))
    (memory : FiniteOrderedTuple (Σ p, R p)) : (p : P) → GhostPhaseState (R p) := by
  classical
  exact fun p => if h : ∃ j, (memory.2 j).1 = p then
    ghostPhaseParticleReadout (memory.2 h.choose) p h.choose_spec else base p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_memory_readout_at {P : Type*} {R : P → Type*}
    (base : (p : P) → GhostPhaseState (R p))
    (memory : FiniteOrderedTuple (Σ p, R p))
    (hinj : Function.Injective (Sigma.fst ∘ memory.2)) (j : Fin memory.1) :
    ghostPhaseMemoryReadout base memory (memory.2 j).1 =
      some (some (some (memory.2 j).2)) := by
  classical
  have h : ∃ k, (memory.2 k).1 = (memory.2 j).1 := ⟨j, rfl⟩
  rw [ghostPhaseMemoryReadout, dif_pos h]
  have hj : h.choose = j := hinj h.choose_spec
  exact ghost_phase_particle_readout_congr (memory.2 h.choose) (memory.2 j)
    (memory.2 j).1 h.choose_spec rfl (congrArg memory.2 hj)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_memory_readout_eq {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (base z : (p : P) → GhostPhaseState (R p))
    (memory : FiniteOrderedTuple (Σ p, R p))
    (hsupport : univ.image (fun j => (memory.2 j).1) = ghostPhasePendingSupport z)
    (hparticle : ∀ j, z (memory.2 j).1 = some (some (some (memory.2 j).2)))
    (hbase : ∀ p, p ∉ ghostPhasePendingSupport z → base p = z p) :
    ghostPhaseMemoryReadout base memory = z := by
  classical
  funext p
  by_cases h : ∃ j, (memory.2 j).1 = p
  · rw [ghostPhaseMemoryReadout, dif_pos h]
    exact ghost_phase_particle_readout_eq z (memory.2 h.choose)
      (hparticle h.choose) p h.choose_spec
  · rw [ghostPhaseMemoryReadout, dif_neg h]
    apply hbase p
    rw [← hsupport]
    simpa only [mem_image, mem_univ, true_and] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_memory_length_eq {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (z : (p : P) → GhostPhaseState (R p))
    (memory : FiniteOrderedTuple (Σ p, R p))
    (hinj : Function.Injective (Sigma.fst ∘ memory.2))
    (hsupport : univ.image (fun j => (memory.2 j).1) = ghostPhasePendingSupport z) :
    memory.1 = (ghostPhasePendingSupport z).card := by
  rw [← hsupport, card_image_of_injective _
    (show Function.Injective (fun j => (memory.2 j).1) from hinj), card_univ,
    Fintype.card_fin]
section ActualOutput
variable {P : Type*} [Fintype P] [DecidableEq P]
  {R : P → Type*} [∀ p, AddGroup (R p)] {t N : ℕ}
  (source : Fin t ↪ P) (stores promotions : Finset (Fin t))
  (atgt asrc : P → Bool) (delta : (p : P) → R p)
  (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
  (hsource : ∀ j, asrc (source j) = true)
  (hstores : ∀ j ∈ stores, atgt (source j) = false)
  (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
  (old : (j : Fin N) → R (f.val j))
  {eligible : Finset (Fin N)} (e : promotions ↪ ↥eligible)
  (he : ∀ j, j ∈ promotionSelectedIndices e ↔ atgt (f.val j) = true)
include hw hsource hstores he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_unrestricted_output_length :
    (unrestrictedEdgeOutput source (fun j => (⟨f.val j, old j⟩ : Σ p, R p))
      (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) stores promotions e).1 =
      (ghostPhasePendingSupport (fun p => ghostPhaseMovingChoiceTarget (atgt p) (asrc p)
        (delta p) (distinctUnrestrictedStorageChoice source stores p) (w p))).card := by
  apply ghost_phase_memory_length_eq
  · exact distinct_unrestricted_output_label_injective source stores promotions atgt asrc
      delta w hw hsource hstores f old e
  · exact distinct_unrestricted_output_support source stores promotions atgt asrc delta w
      hw hsource hstores f old e he
end ActualOutput
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_fixed_target_phase_coefficients {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    {N t : ℕ} (atgt asrc : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (source target : Fin t ↪ P)
    (hsource : ∀ j, asrc (source j) = true)
    (hdepart : ∀ j, atgt (source j) = false)
    (htarget : univ.image target = ghostPhaseNewRunSet atgt asrc)
    (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
    (old : (j : Fin N) → R (f.val j))
    (hold : ∀ j, w (f.val j) = some (some (some (old j))))
    (eligible : Finset (Fin N)) (e : distinctPromotedTargetSlots f.val target ↪ eligible)
    (hmatch : ∀ s : distinctPromotedTargetSlots f.val target, f.val (e s).val = target s.val)
    (hc : ∀ p, ghostPhaseMovingEdgeCompatible (atgt p) (asrc p) (delta p) (w p) = true)
    (β : P → ℝ) (ρ V : ℝ) (B : ℕ)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ eligible) → UnrestrictedFreshLabels P promotions → ℂ)
    (F : (Fin t → P) → FiniteOrderedTuple (Σ p, R p) → ℂ) :
    unrestrictedEdgeAction source (fun j => (⟨f.val j, old j⟩ : Σ p, R p)) Sigma.fst
      (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) (fun z => z.2 = 0)
      (fun p => β p / V) ρ V eligible B
      (fun stores promotions g fresh =>
        if FixedTargetEdgeEventValid f.val target ⟨promotions, g, fresh⟩
          then phase stores promotions g fresh else 0) F =
      ∑ stores : Finset (Fin t),
        ((∏ p, (if atgt p && !(asrc p) then V⁻¹ else 1) *
          ghostPhaseDampedMovingEdge (atgt p) (asrc p) (delta p) (β p) ρ ρ
            (ghostPhaseMovingChoiceTarget (atgt p) (asrc p) (delta p)
              (distinctUnrestrictedStorageChoice source stores p) (w p)) (w p) : ℝ) : ℂ) *
        phase stores (distinctPromotedTargetSlots f.val target) e
          (distinctCanonicalFresh f.val target) *
        (if (unrestrictedEdgeOutput source (fun j => (⟨f.val j, old j⟩ : Σ p, R p))
            (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) stores
            (distinctPromotedTargetSlots f.val target) e).1 ≤ B then
          F target (unrestrictedEdgeOutput source (fun j => (⟨f.val j, old j⟩ : Σ p, R p))
            (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) stores
            (distinctPromotedTargetSlots f.val target) e) else 0) := by
  rw [unrestricted_edge_action_fixed_target source
    (fun j => (⟨f.val j, old j⟩ : Σ p, R p)) Sigma.fst
    (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) (fun z => z.2 = 0)
    (fun p => β p / V) ρ V eligible B f.val (fun _ => rfl) target e hmatch phase F]
  apply sum_congr rfl
  intro stores _
  rw [distinct_unrestricted_phase_event_mass atgt asrc delta w hw source target stores
    hsource (fun j _ => hdepart j) htarget f old hold eligible e hmatch hc β ρ V]
end
section
open Finset
open scoped Classical
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GhostPhaseReadoutSupported {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (base : (p : P) → GhostPhaseState (R p))
    (q : FiniteOrderedTuple (Σ p, R p)) : Prop :=
  Function.Injective (Sigma.fst ∘ q.2) ∧
    univ.image (fun j => (q.2 j).1) = ghostPhasePendingSupport (ghostPhaseMemoryReadout base q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def symmetricPhaseReadout {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (base : (p : P) → GhostPhaseState (R p))
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ)
    (q : FiniteOrderedTuple (Σ p, R p)) : ℂ := by
  classical
  exact if GhostPhaseReadoutSupported base q then F (ghostPhaseMemoryReadout base q) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symmetric_phase_readout_eq_of_reconstruction {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    (base z : (p : P) → GhostPhaseState (R p))
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ)
    (q : FiniteOrderedTuple (Σ p, R p))
    (hinj : Function.Injective (Sigma.fst ∘ q.2))
    (hsupport : univ.image (fun j => (q.2 j).1) = ghostPhasePendingSupport z)
    (hread : ghostPhaseMemoryReadout base q = z) :
    symmetricPhaseReadout base F q = F z := by
  classical
  have hs : GhostPhaseReadoutSupported base q := ⟨hinj, by rw [hread]; exact hsupport⟩
  rw [symmetricPhaseReadout, if_pos hs, hread]
section ActualOutput
variable {P : Type*} [Fintype P] [DecidableEq P]
  {R : P → Type*} [∀ p, AddGroup (R p)] {t N : ℕ}
  (source : Fin t ↪ P) (stores promotions : Finset (Fin t))
  (atgt asrc : P → Bool) (delta : (p : P) → R p)
  (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
  (hsource : ∀ j, asrc (source j) = true)
  (hstores : ∀ j ∈ stores, atgt (source j) = false)
  (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
  (old : (j : Fin N) → R (f.val j))
  {eligible : Finset (Fin N)} (e : promotions ↪ ↥eligible)
  (he : ∀ j, j ∈ promotionSelectedIndices e ↔ atgt (f.val j) = true)
include hw hsource hstores he
end ActualOutput
end
section
open Finset
open scoped Classical
end
section
open Finset Classical
open scoped ComplexConjugate
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedRetrievedOutput {P : Type*} {b : ℕ} (n : P → ℕ) (Δ : ℤ)
    (s : Fin b → P) (u : FiniteOrderedTuple (UnrestrictedResidueParticle n)) :
    FiniteOrderedTuple (UnrestrictedResidueParticle n) :=
  unrestrictedJointOutput n Δ u.2 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_memory_eq_retrieved {P : Type*} {N a b : ℕ}
    (n : P → ℕ) (Δ : ℤ) (q : Fin N → UnrestrictedResidueParticle n)
    (s : Fin b → P) {eligible : Finset (Fin N)} (e : Fin a ↪ ↥eligible) :
    unrestrictedEdgeMemory q (unrestrictedResidueTransport n Δ)
        (unrestrictedResidueSeed n ∘ s) e =
      unrestrictedRetrievedOutput n Δ s
        ⟨(unrestrictedEdgeSurvivors e).card,
          retainedOrderedTuple q (unrestrictedEdgeSurvivors e)⟩ := by
  unfold unrestrictedEdgeMemory retainedBirthTuple unrestrictedRetrievedOutput
    unrestrictedJointOutput unrestrictedJointInput
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.addCases_left]
    rfl
  · simp only [Fin.addCases_right, Function.comp_apply,
      unrestrictedResidueTransport_seed, Int.cast_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_extracted_selection_to_joint {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ : ℤ)
    (ban : P → Prop) (k a b : ℕ)
    (F : (Fin a → P) → (Fin b → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    (∑ u : Fin k → UnrestrictedResidueParticle n,
      ((∏ j, unrestrictedResidueWeight μ (u j)) / (k.factorial : ℝ)) •
        ∑ x : Fin a → UnrestrictedResidueParticle n,
          if ∀ i, unrestrictedResidueHit (unrestrictedResidueTransport n Δ (x i)) ∧
              ban (x i).1
          then (∏ i, unrestrictedResidueWeight μ (x i)) •
            ∑ s : Fin b → P, (∏ i, μ (s i)) •
              F (fun i => (x i).1) s (retrievalSourceTuple x ⟨k, u⟩)
                (unrestrictedRetrievedOutput n Δ s ⟨k, u⟩)
          else 0) =
      unrestrictedJointIntegral n μ Δ k a b
        (fun p s X Y => if ∀ i, ban (p i) then F p s X Y else 0) := by
  unfold unrestrictedJointIntegral
  apply sum_congr rfl
  intro u hu
  rw [unrestricted_residue_tuple_selection_sum n μ Δ ban a]
  rw [smul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hban : ∀ i, ban (p i)
  · simp only [if_pos hban, smul_sum, Complex.real_smul]
    apply sum_congr rfl
    intro s hs
    change _ * (_ * (_ * F p s _ _)) = _ * F p s _ _
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    push_cast
    ring
  · simp [hban]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_retrieval_sum {P : Type*} {N a : ℕ}
    (n : P → ℕ) (Δ D : ℤ) (q : Fin N → UnrestrictedResidueParticle n)
    (F : (Fin a → UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    (∑ e : Fin a ↪ ↥(unrestrictedResidueEligible n Δ D q),
      F (fun i => q (e i).val)
        ⟨(unrestrictedEdgeSurvivors e).card,
          retainedOrderedTuple q (unrestrictedEdgeSurvivors e)⟩) =
      ∑ e : Fin a ↪ Fin N,
        if ∀ i, unrestrictedResidueHit (unrestrictedResidueTransport n Δ (q (e i))) ∧
            ¬ (n (q (e i)).1 : ℤ) ∣ D
        then F (fun i => q (e i))
          ⟨(retrievalSurvivorIndices e).card,
            retainedOrderedTuple q (retrievalSurvivorIndices e)⟩ else 0 := by
  have h := promotionChoice_sum_ambient (unrestrictedResidueEligible n Δ D q)
    (fun e : Fin a ↪ Fin N => F (fun i => q (e i))
      ⟨(retrievalSurvivorIndices e).card,
        retainedOrderedTuple q (retrievalSurvivorIndices e)⟩)
  simpa only [unrestrictedEdgeSurvivors, retrievalSurvivorIndices,
    promotionSelectedIndices, unrestrictedResidueEligible_iff_hit,
    Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_retrieval_normalized {P : Type*} [Fintype P]
    {N a : ℕ} (ha : a ≤ N) (n : P → ℕ) [∀ p, NeZero (n p)]
    (μ : P → ℝ) (Δ D : ℤ)
    (F : (Fin a → UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hF : ∀ x u, OrderedTupleSymmetric (fun X => F x X u)) :
    (∑ q : Fin N → UnrestrictedResidueParticle n,
      ((∏ j, unrestrictedResidueWeight μ (q j) : ℝ) : ℂ) *
        ∑ e : Fin a ↪ ↥(unrestrictedResidueEligible n Δ D q),
          F (fun i => q (e i).val) ⟨N, q⟩
            ⟨(unrestrictedEdgeSurvivors e).card,
              retainedOrderedTuple q (unrestrictedEdgeSurvivors e)⟩) /
        ((N.factorial : ℝ) : ℂ) =
      ((1 / ((N - a).factorial : ℝ) : ℝ) : ℂ) *
        ∑ x : Fin a → UnrestrictedResidueParticle n,
          ∑ u : Fin (N - a) → UnrestrictedResidueParticle n,
            (((∏ i, unrestrictedResidueWeight μ (x i)) *
              ∏ j, unrestrictedResidueWeight μ (u j) : ℝ) : ℂ) *
              if ∀ i, unrestrictedResidueHit (unrestrictedResidueTransport n Δ (x i)) ∧
                  ¬ (n (x i).1 : ℤ) ∣ D
              then F x (retrievalSourceTuple x ⟨N - a, u⟩) ⟨N - a, u⟩ else 0 := by
  let G : (Fin a → UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ := fun x X u =>
    if ∀ i, unrestrictedResidueHit (unrestrictedResidueTransport n Δ (x i)) ∧
        ¬ (n (x i).1 : ℤ) ∣ D then F x X u else 0
  have hG : ∀ x u, OrderedTupleSymmetric (fun X => G x X u) := by
    intro x u m q e
    dsimp only [G]
    split_ifs
    · exact hF x u m q e
    · rfl
  have hnormalize := ordered_retrieval_symmetric_normalized_sum_complex ha
    (unrestrictedResidueWeight μ) G hG
  change _ = _ at hnormalize
  rw [← hnormalize]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  have hs := unrestricted_residue_retrieval_sum n Δ D q (fun x u => F x ⟨N, q⟩ u)
  rw [hs, mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedOrderedTransferBlock {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (N a b : ℕ)
    (F : (Fin a → P) → (Fin b → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) : ℂ :=
  (∑ q : Fin N → UnrestrictedResidueParticle n,
    ((∏ j, unrestrictedResidueWeight μ (q j) : ℝ) : ℂ) *
      ∑ e : Fin a ↪ ↥(unrestrictedResidueEligible n Δ D q),
        ∑ s : Fin b → P, ((∏ i, μ (s i) : ℝ) : ℂ) *
          F (fun i => (q (e i).val).1) s ⟨N, q⟩
            (unrestrictedEdgeMemory q (unrestrictedResidueTransport n Δ)
              (unrestrictedResidueSeed n ∘ s) e)) / ((N.factorial : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_ordered_transfer_eq_joint {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    {N a : ℕ} (ha : a ≤ N) (b : ℕ)
    (F : (Fin a → P) → (Fin b → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hF : ∀ p s Y, OrderedTupleSymmetric (fun X => F p s X Y)) :
    unrestrictedOrderedTransferBlock n μ Δ D N a b F =
      unrestrictedJointIntegral n μ Δ (N - a) a b
        (fun p s X Y => if ∀ i, ¬ (n (p i) : ℤ) ∣ D then F p s X Y else 0) := by
  let G : (Fin a → UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ := fun x X u =>
    ∑ s : Fin b → P, ((∏ i, μ (s i) : ℝ) : ℂ) *
      F (fun i => (x i).1) s X (unrestrictedRetrievedOutput n Δ s u)
  have hG : ∀ x u, OrderedTupleSymmetric (fun X => G x X u) := by
    intro x u m q e
    apply sum_congr rfl
    intro s hs
    congr 1
    exact hF (fun i => (x i).1) s (unrestrictedRetrievedOutput n Δ s u) m q e
  have hn := unrestricted_residue_retrieval_normalized ha
    n μ Δ D G hG
  unfold unrestrictedOrderedTransferBlock
  simp_rw [unrestricted_edge_memory_eq_retrieved]
  dsimp only [G] at hn
  rw [hn]
  have hsel := unrestricted_extracted_selection_to_joint n μ Δ
    (fun p => ¬ (n p : ℤ) ∣ D) (N - a) a b F
  convert hsel using 1
  rw [sum_comm]
  simp_rw [Complex.real_smul, mul_sum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro x hx
  by_cases he : ∀ i, unrestrictedResidueHit (unrestrictedResidueTransport n Δ (x i)) ∧
      ¬ (n (x i).1 : ℤ) ∣ D
  · simp only [if_pos he, mul_sum]
    apply sum_congr rfl
    intro s hs
    push_cast
    ring
  · simp only [if_neg he, mul_zero]
  all_goals
    congr 1
    funext p s X Y
    split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_ordered_transfer_reverse {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (k a b : ℕ)
    (F : (Fin a → P) → (Fin b → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hX : ∀ p s Y, OrderedTupleSymmetric (fun X => F p s X Y))
    (hY : ∀ p s X, OrderedTupleSymmetric (fun Y => F p s X Y)) :
    unrestrictedOrderedTransferBlock n μ Δ D (k + a) a b
      (fun p s X Y => if ∀ i, ¬ (n (s i) : ℤ) ∣ D then F p s X Y else 0) =
    unrestrictedOrderedTransferBlock n μ (-Δ) D (k + b) b a
      (fun s p Y X => if ∀ i, ¬ (n (p i) : ℤ) ∣ D then F p s X Y else 0) := by
  have hforward := unrestricted_ordered_transfer_eq_joint n μ Δ D
    (Nat.le_add_left a k) b
    (fun p s X Y => if ∀ i, ¬ (n (s i) : ℤ) ∣ D then F p s X Y else 0)
    (by
      intro p s Y m q e
      split_ifs
      · exact hX p s Y m q e
      · rfl)
  have hback := unrestricted_ordered_transfer_eq_joint n μ (-Δ) D
    (Nat.le_add_left b k) a
    (fun s p Y X => if ∀ i, ¬ (n (p i) : ℤ) ∣ D then F p s X Y else 0)
    (by
      intro s p X m q e
      split_ifs
      · exact hY p s X m q e
      · rfl)
  simp only [Nat.add_sub_cancel_right] at hforward hback
  rw [hforward, hback, unrestricted_joint_integral_reverse]
  congr 1
  funext s p Y X
  by_cases hp : ∀ i, ¬ (n (p i) : ℤ) ∣ D
  · by_cases hs : ∀ i, ¬ (n (s i) : ℤ) ∣ D
    · simp only [if_pos hp, if_pos hs]
    · simp only [if_pos hp, if_neg hs]
  · by_cases hs : ∀ i, ¬ (n (s i) : ℤ) ∣ D
    · simp only [if_neg hp, if_pos hs]
    · simp only [if_neg hp, if_neg hs]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_bounded_phase_norm_le_row_mass
    {P Z : Type*} [Fintype P] {t N : ℕ}
    (source : Fin t → P) (old : Fin N → Z) (label : Z → P)
    (seed : P → Z) (transport : Z → Z) (hit : Z → Prop) (μ : P → ℝ)
    {ρ V v C H : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (hv : 0 ≤ v)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hμ : ∀ p, 0 ≤ μ p)
    (eligible : Finset (Fin N)) (B : ℕ)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥eligible) → UnrestrictedFreshLabels P promotions → ℂ)
    (hphase : ∀ stores promotions e fresh, ‖phase stores promotions e fresh‖ ≤ H)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ)
    (hF : ∀ target memory, memory.1 ≤ B → ‖F target memory‖ ≤ C * v ^ memory.1) :
    ‖unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B phase F‖ ≤
      (H * C) * unrestrictedEdgeRowMass source old seed transport hit μ ρ V v eligible := by
  unfold unrestrictedEdgeAction unrestrictedEdgeRowMass unrestrictedEdgeChoiceRowMass
  simp_rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun stores _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun promotions _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun fresh _ => ?_)
  have hm := unrestrictedEdgeEventMass_nonneg source old seed transport hit μ hρ hV hμ
    stores promotions e fresh
  have hf : ‖(if (unrestrictedEdgeOutput source old seed transport stores promotions e).1 ≤ B then
        F (unrestrictedEdgeTarget old label promotions e fresh)
          (unrestrictedEdgeOutput source old seed transport stores promotions e) else 0 : ℂ)‖ ≤
      C * v ^ (unrestrictedEdgeOutput source old seed transport stores promotions e).1 := by
    split_ifs with hout
    · exact hF _ _ hout
    · simpa only [norm_zero] using mul_nonneg hC (pow_nonneg hv _)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
  calc
    _ ≤ (unrestrictedEdgeEventMass source old seed transport hit μ ρ V stores promotions e fresh * H) *
        (C * v ^ (unrestrictedEdgeOutput source old seed transport stores promotions e).1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hphase stores promotions e fresh) hm) hf
        (norm_nonneg _) (mul_nonneg hm hH)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_reverse_residue_edge_action_norm_le
    {P : Type*} [Fintype P] {t N : ℕ}
    (n : P → ℕ) (Δ D : ℤ) (source : Fin t → P)
    (old : Fin N → UnrestrictedResidueParticle n) (μ : P → ℝ)
    {ρ V v vmin vmax C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : vmin ≤ V) (hVhi : V ≤ vmax)
    (hC : 0 ≤ C) (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p ≤ 2)
    (B T : ℕ) (ht : t ≤ T)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥(unrestrictedResidueEligible n Δ D old)) →
        UnrestrictedFreshLabels P promotions → ℂ)
    (hphase : ∀ stores promotions e fresh, ‖phase stores promotions e fresh‖ ≤ 1)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hF : ∀ target memory, memory.1 ≤ B → ‖F target memory‖ ≤ C * v ^ memory.1) :
    ‖unrestrictedResidueEdgeAction n Δ D source old μ ρ V B
        (fun stores promotions e fresh =>
          ((V ^ promotions.card / V ^ stores.card : ℝ) : ℂ) * phase stores promotions e fresh) F‖ ≤
      C * v ^ N * unrestrictedEdgeRowBound ρ v vmin T *
        unrestrictedEdgeReversalBound vmin vmax T := by
  let H := unrestrictedEdgeReversalBound vmin vmax T
  have hH : 0 ≤ H := by
    unfold H unrestrictedEdgeReversalBound
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hV : 0 ≤ V := (hvmin.trans_le hVlo).le
  have hv0 : 0 ≤ v := (zero_lt_one.trans hv).le
  have hp : ∀ (stores promotions : Finset (Fin t))
      (e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D old))
      (fresh : UnrestrictedFreshLabels P promotions),
      ‖(if unrestrictedResidueStorageAllowed n D source stores then
        ((V ^ promotions.card / V ^ stores.card : ℝ) : ℂ) * phase stores promotions e fresh else 0)‖ ≤ H := by
    intro stores promotions e fresh
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (pow_nonneg hV _) (pow_nonneg hV _))]
      calc
        _ ≤ (V ^ promotions.card / V ^ stores.card) * 1 :=
          mul_le_mul_of_nonneg_left (hphase stores promotions e fresh)
            (div_nonneg (pow_nonneg hV _) (pow_nonneg hV _))
        _ ≤ H := by
          rw [mul_one]
          apply unrestricted_edge_reversal_ratio_le hvmin hVlo hVhi T
          · exact ((by simpa using card_le_card (subset_univ stores)) : stores.card ≤ t).trans ht
          · exact ((by simpa using card_le_card (subset_univ promotions)) : promotions.card ≤ t).trans ht
    · simpa only [norm_zero] using hH
  calc
    _ ≤ (H * C) * unrestrictedEdgeRowMass source old (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ ρ V v
          (unrestrictedResidueEligible n Δ D old) :=
      unrestricted_edge_action_bounded_phase_norm_le_row_mass source old Sigma.fst
        (unrestrictedResidueSeed n) (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ
        hρ0.le hV hv0 hC hH hμ (unrestrictedResidueEligible n Δ D old) B _ hp F hF
    _ ≤ (H * C) * (v ^ N * unrestrictedEdgeRowBound ρ v vmin T) :=
      mul_le_mul_of_nonneg_left
        (unrestricted_edge_row_mass_le source old (unrestrictedResidueSeed n)
          (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ hρ0 hρ1 hv hvmin hVlo hμ
          hmass (unrestrictedResidueEligible n Δ D old)
          (unrestrictedResidueEligible_translated_hit n Δ D old) T ht) (mul_nonneg hH hC)
    _ = _ := by dsimp [H]; ring
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedPermutedEligible {N : ℕ} (τ : Equiv.Perm (Fin N))
    (eligible : Finset (Fin N)) : Finset (Fin N) :=
  eligible.map τ.symm.toEmbedding
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_unrestrictedPermutedEligible {N : ℕ} (τ : Equiv.Perm (Fin N))
    (eligible : Finset (Fin N)) (j : Fin N) :
    j ∈ unrestrictedPermutedEligible τ eligible ↔ τ j ∈ eligible := by
  simp [unrestrictedPermutedEligible]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedEligiblePermEquiv {N : ℕ} (τ : Equiv.Perm (Fin N))
    (eligible : Finset (Fin N)) : eligible ≃ unrestrictedPermutedEligible τ eligible where
  toFun j := ⟨τ.symm j, (mem_unrestrictedPermutedEligible τ eligible _).mpr (by simp)⟩
  invFun j := ⟨τ j, (mem_unrestrictedPermutedEligible τ eligible _).mp j.property⟩
  left_inv j := by ext; simp
  right_inv j := by ext; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedPromotionPermEquiv {A : Type*} {N : ℕ} (τ : Equiv.Perm (Fin N))
    (eligible : Finset (Fin N)) :
    (A ↪ ↥eligible) ≃ (A ↪ ↥(unrestrictedPermutedEligible τ eligible)) where
  toFun e := e.trans (unrestrictedEligiblePermEquiv τ eligible).toEmbedding
  invFun e := e.trans (unrestrictedEligiblePermEquiv τ eligible).symm.toEmbedding
  left_inv e := by ext; simp
  right_inv e := by ext; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedPromotionPermEquiv_val {A : Type*} {N : ℕ}
    (τ : Equiv.Perm (Fin N)) (eligible : Finset (Fin N))
    (e : A ↪ ↥eligible) (a : A) :
    (unrestrictedPromotionPermEquiv τ eligible e a).val = τ.symm (e a).val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedPromotionPermEquiv_selected {A : Type*} [Fintype A] {N : ℕ}
    (τ : Equiv.Perm (Fin N)) (eligible : Finset (Fin N)) (e : A ↪ ↥eligible) :
    promotionSelectedIndices (unrestrictedPromotionPermEquiv τ eligible e) =
      (promotionSelectedIndices e).map τ.symm.toEmbedding := by
  simp only [promotionSelectedIndices, Finset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedPromotionPermEquiv_survivors {A : Type*} [Fintype A] {N : ℕ}
    (τ : Equiv.Perm (Fin N)) (eligible : Finset (Fin N)) (e : A ↪ ↥eligible) :
    unrestrictedEdgeSurvivors (unrestrictedPromotionPermEquiv τ eligible e) =
      (unrestrictedEdgeSurvivors e).map τ.symm.toEmbedding := by
  rw [unrestrictedEdgeSurvivors, unrestrictedPromotionPermEquiv_selected]
  simp [unrestrictedEdgeSurvivors, Finset.map_sdiff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_target_perm {P Z : Type*} {t N : ℕ}
    (old : Fin N → Z) (label : Z → P) (τ : Equiv.Perm (Fin N))
    (promotions : Finset (Fin t)) (eligible : Finset (Fin N))
    (e : promotions ↪ ↥eligible) (fresh : UnrestrictedFreshLabels P promotions) :
    unrestrictedEdgeTarget (old ∘ τ) label promotions
        (unrestrictedPromotionPermEquiv τ eligible e) fresh =
      unrestrictedEdgeTarget old label promotions e fresh := by
  unfold unrestrictedEdgeTarget
  congr 1
  funext i
  simp [Function.comp_apply, unrestrictedPromotionPermEquiv_val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_memory_perm_occupancy {A Z : Type*} [Fintype A]
    [DecidableEq Z] {N b : ℕ} (old : Fin N → Z) (transport : Z → Z)
    (stored : Fin b → Z) (τ : Equiv.Perm (Fin N))
    (eligible : Finset (Fin N)) (e : A ↪ ↥eligible) :
    orderedTupleOccupancy (unrestrictedEdgeMemory (old ∘ τ) transport stored
        (unrestrictedPromotionPermEquiv τ eligible e)) =
      orderedTupleOccupancy (unrestrictedEdgeMemory old transport stored e) := by
  simp only [unrestrictedEdgeMemory, retained_birth_tuple_occupancy]
  rw [unrestrictedPromotionPermEquiv_survivors]
  congr 1
  simp [retainedTupleOccupancy, Finset.sum_map, Function.comp_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_memory_perm_symmetric {A Z K : Type*} [Fintype A]
    [Fintype Z] [DecidableEq Z] {N b : ℕ} (old : Fin N → Z) (transport : Z → Z)
    (stored : Fin b → Z) (τ : Equiv.Perm (Fin N))
    (eligible : Finset (Fin N)) (e : A ↪ ↥eligible)
    (F : FiniteOrderedTuple Z → K) (hF : OrderedTupleSymmetric F) :
    F (unrestrictedEdgeMemory (old ∘ τ) transport stored
        (unrestrictedPromotionPermEquiv τ eligible e)) =
      F (unrestrictedEdgeMemory old transport stored e) :=
  symmetric_tuple_equal_on_occupancy F hF _ _
    (unrestricted_edge_memory_perm_occupancy old transport stored τ eligible e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_event_mass_perm {P Z : Type*} [Fintype Z] [DecidableEq Z]
    {t N : ℕ} (source : Fin t → P) (old : Fin N → Z) (seed : P → Z)
    (transport : Z → Z) (hit : Z → Prop) (μ : P → ℝ) (ρ V : ℝ)
    (τ : Equiv.Perm (Fin N)) (stores promotions : Finset (Fin t))
    (eligible : Finset (Fin N)) (e : promotions ↪ ↥eligible)
    (fresh : UnrestrictedFreshLabels P promotions) :
    unrestrictedEdgeEventMass source (old ∘ τ) seed transport hit μ ρ V stores promotions
        (unrestrictedPromotionPermEquiv τ eligible e) fresh =
      unrestrictedEdgeEventMass source old seed transport hit μ ρ V stores promotions e fresh := by
  have hc : orderedPredicateCount
        (unrestrictedEdgeMemory (old ∘ τ) transport (unrestrictedStoredTuple source seed stores)
          (unrestrictedPromotionPermEquiv τ eligible e)) hit =
      orderedPredicateCount
        (unrestrictedEdgeMemory old transport (unrestrictedStoredTuple source seed stores) e) hit :=
    unrestricted_edge_memory_perm_symmetric old transport
      (unrestrictedStoredTuple source seed stores) τ eligible e
      (fun q => orderedPredicateCount q hit)
      (fun _ q e' => orderedPredicateCount_permutation q hit e')
  unfold unrestrictedEdgeEventMass unrestrictedEdgeOutput
  rw [orderedPredicateCount_permutation, hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_perm {P Z : Type*} [Fintype P] [Fintype Z] [DecidableEq Z]
    {t N : ℕ} (source : Fin t → P) (old : Fin N → Z) (label : Z → P)
    (seed : P → Z) (transport : Z → Z) (hit : Z → Prop) (μ : P → ℝ)
    (ρ V : ℝ) (τ : Equiv.Perm (Fin N)) (eligible : Finset (Fin N)) (B : ℕ)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥eligible) → UnrestrictedFreshLabels P promotions → ℂ)
    (phase' : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥(unrestrictedPermutedEligible τ eligible)) →
        UnrestrictedFreshLabels P promotions → ℂ)
    (hphase : ∀ stores promotions e fresh,
      phase' stores promotions (unrestrictedPromotionPermEquiv τ eligible e) fresh =
        phase stores promotions e fresh)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ)
    (hF : ∀ target, OrderedTupleSymmetric (F target)) :
    unrestrictedEdgeAction source (old ∘ τ) label seed transport hit μ ρ V
        (unrestrictedPermutedEligible τ eligible) B phase' F =
      unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B phase F := by
  unfold unrestrictedEdgeAction
  apply Finset.sum_congr rfl
  intro stores hs
  apply Finset.sum_congr rfl
  intro promotions hp
  rw [← (unrestrictedPromotionPermEquiv (A := ↥promotions) τ eligible).sum_comp]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro fresh hf
  rw [unrestricted_edge_event_mass_perm, hphase, unrestricted_edge_target_perm]
  have hlength :
      (unrestrictedEdgeOutput source (old ∘ τ) seed transport stores promotions
        (unrestrictedPromotionPermEquiv τ eligible e)).1 =
      (unrestrictedEdgeOutput source old seed transport stores promotions e).1 := by
    simp only [unrestrictedEdgeOutput, unrestrictedEdgeMemory_length]
  rw [hlength]
  congr 2
  exact unrestricted_edge_memory_perm_symmetric old transport
    (unrestrictedStoredTuple source seed stores) τ eligible e _ (hF _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_eligible_perm {P : Type*} {N : ℕ}
    (n : P → ℕ) (Δ D : ℤ) (old : Fin N → UnrestrictedResidueParticle n)
    (τ : Equiv.Perm (Fin N)) :
    unrestrictedResidueEligible n Δ D (old ∘ τ) =
      unrestrictedPermutedEligible τ (unrestrictedResidueEligible n Δ D old) := by
  ext j
  rw [mem_unrestrictedResidueEligible, mem_unrestrictedPermutedEligible,
    mem_unrestrictedResidueEligible]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_edge_one_symmetric {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] {t : ℕ} (Δ D : ℤ) (source : Fin t → P)
    (μ : P → ℝ) (ρ V : ℝ) (B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hF : ∀ target, OrderedTupleSymmetric (F target)) :
    OrderedTupleSymmetric (fun old : FiniteOrderedTuple (UnrestrictedResidueParticle n) =>
      unrestrictedResidueEdgeAction n Δ D source old.2 μ ρ V B (fun _ _ _ _ => 1) F) := by
  intro N old τ
  dsimp only
  unfold unrestrictedResidueEdgeAction
  rw [unrestricted_residue_eligible_perm]
  apply unrestricted_edge_action_perm
  · intro stores promotions e fresh
    rfl
  · exact hF
end
section
open Finset
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  (choices : I → Finset ℕ)
  (i : I)
include I sharedInstance1 sharedInstance2 choices i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_product_split  (x : ∀ j, choices j) :
    orderedSlotProduct choices x = (x i).val *
      orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) (fun j => x j.val) :=
  Fintype.prod_eq_mul_prod_subtype_ne (fun j => (x j).val) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_sum_test_split  (F : ℕ → ℝ) :
    (∑ x : ∀ j, choices j, F (orderedSlotProduct choices x)) =
      ∑ p : choices i, ∑ y : ∀ j : {j : I // j ≠ i}, choices j.val,
        F (p.val * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y) := by
  classical
  let f : choices i × (∀ j : {j : I // j ≠ i}, choices j.val) → ℝ := fun z =>
    F (z.1.val * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) z.2)
  calc
    _ = ∑ z, f z := by
      apply Fintype.sum_equiv (Equiv.piSplitAt i (fun j => choices j))
      intro x
      simp only [f, Equiv.piSplitAt_apply]
      rw [ordered_slot_product_split choices i x]
    _ = _ := Fintype.sum_prod_type f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_weight_split  (normalization : ℝ) (n : ℕ) :
    orderedSlotWeight choices normalization n =
      ∑ p : choices i, ∑ y : ∀ j : {j : I // j ≠ i}, choices j.val,
        if p.val * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y = n
        then 1 / normalization else 0 := by
  classical
  unfold orderedSlotWeight
  have h := ordered_slot_sum_test_split choices i (fun m => if m = n then 1 / normalization else 0)
  convert h using 1
  apply Finset.sum_congr
  · ext x
    simp
  · intro x _
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_harmonic_split  (normalization : ℝ) :
    (∑' n : ℕ, orderedSlotWeight choices normalization n / (n : ℝ)) =
      (∑ p ∈ choices i, 1 / (p : ℝ)) *
        (∑' n : ℕ,
          orderedSlotWeight (fun j : {j : I // j ≠ i} => choices j.val) normalization n / (n : ℝ)) := by
  rw [ordered_slot_harmonic_sum, ordered_slot_harmonic_sum,
    Fintype.prod_eq_mul_prod_subtype_ne (fun j => ∑ p ∈ choices j, 1 / (p : ℝ)) i]
  ring
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def restrictedSlotChoices {I : Type*} [DecidableEq I]
    (choices restricted : I → Finset ℕ) (E : Finset I) (i : I) : Finset ℕ :=
  if i ∈ E then restricted i else choices i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_slot_harmonic_lower {I : Type*} [Fintype I] [DecidableEq I]
    (choices restricted : I → Finset ℕ) (E : Finset I) {eta normalization : ℝ}
    (heta : 0 ≤ eta) (hnorm : 0 ≤ normalization)
    (hmass : ∀ i ∈ E, eta * (∑ p ∈ choices i, 1 / (p : ℝ)) ≤
      ∑ p ∈ restricted i, 1 / (p : ℝ)) :
    eta^E.card * (∑' n : ℕ, orderedSlotWeight choices normalization n / (n : ℝ)) ≤
      ∑' n : ℕ,
        orderedSlotWeight (restrictedSlotChoices choices restricted E) normalization n / (n : ℝ) := by
  classical
  rw [ordered_slot_harmonic_sum, ordered_slot_harmonic_sum]
  have hprod : eta^E.card * (∏ i, ∑ p ∈ choices i, 1 / (p : ℝ)) ≤
      ∏ i, ∑ p ∈ restrictedSlotChoices choices restricted E i, 1 / (p : ℝ) := by
    have hid : eta^E.card * (∏ i, ∑ p ∈ choices i, 1 / (p : ℝ)) =
        ∏ i, (if i ∈ E then eta else 1) * (∑ p ∈ choices i, 1 / (p : ℝ)) := by
      rw [prod_mul_distrib, prod_ite_mem]
      simp [Finset.univ_inter]
    rw [hid]
    apply prod_le_prod₀
    · intro i _
      exact mul_nonneg (by split_ifs <;> positivity) (sum_nonneg (fun _ _ => by positivity))
    · intro i _
      by_cases hi : i ∈ E
      · simpa only [restrictedSlotChoices, if_pos hi] using hmass i hi
      · simp only [restrictedSlotChoices, if_neg hi, one_mul, le_refl]
  have h := div_le_div_of_nonneg_right hprod hnorm
  simpa only [mul_div_assoc] using h
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def narrowQBand (s eps : ℝ) (j : ℕ) : Finset ℕ :=
  dyadicPrimeBand s ((11/10 : ℝ) - eps) ((11/10 : ℝ) + eps) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem narrowQBand_subset_candidateQBand {s eps : ℝ} (hs : 0 ≤ s)
    (heps : eps ≤ 1/10) (j : ℕ) : narrowQBand s eps j ⊆ candidateQBand s j := by
  exact dyadicPrimeBand_subset_of_bounds j hs (by linarith) (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_narrowQBand_harmonic_lower {c eps : ℝ} (hc : 0 < c)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1/10) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ L : ℝ in atTop, ∀ j ∈ candidateQIndices c L,
      v ≤ ∑ p ∈ narrowQBand (c * L) eps j, 1 / (p : ℝ) := by
  have ha : 0 < (11/10 : ℝ) - eps := by linarith
  have hab : (11/10 : ℝ) - eps < (11/10 : ℝ) + eps := by linarith
  obtain ⟨v, V, t0, hv, _, _, ht0⟩ :=
    exists_primeBandHarmonic_threshold ((one_lt_div ha).mpr hab)
  refine ⟨v, hv, ?_⟩
  filter_upwards [eventually_candidateQIndices_geometry hc, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (t0 / 20))] with L hg hL ht
  intro j hj
  have hlo := (hg.2 j hj).1
  have hscale : t0 ≤ ((11/10 : ℝ) - eps) * (c * L) / 2^j := by
    have hbase : 0 ≤ c * L / 2^j := by positivity
    have hh : 1 ≤ (11/10 : ℝ) - eps := by linarith
    have hmul := le_mul_of_one_le_left hbase hh
    rw [← mul_div_assoc] at hmul
    linarith
  have h := (ht0 (((11/10 : ℝ) - eps) * (c * L) / 2^j) hscale).1
  rw [← dyadicPrimeBand_harmonic_eq_log_ratio (c * L) ((11/10 : ℝ) - eps)
    ((11/10 : ℝ) + eps) j ha.ne'] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_narrowQBand_harmonic_ratio {c eps : ℝ} (hc : 0 < c)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1/10) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧ ∀ᶠ L : ℝ in atTop, ∀ j ∈ candidateQIndices c L,
      eta * (∑ p ∈ candidateQBand (c * L) j, 1 / (p : ℝ)) ≤
        ∑ p ∈ narrowQBand (c * L) eps j, 1 / (p : ℝ) := by
  obtain ⟨v, hv, hnarrow⟩ := exists_narrowQBand_harmonic_lower hc heps0 heps1
  obtain ⟨vl, V, _, hV, hwide⟩ := exists_candidateQBands_bounds hc
  let eta : ℝ := min 1 (v / V)
  have heta : 0 < eta := lt_min zero_lt_one (div_pos hv hV)
  refine ⟨eta, heta, min_le_left _ _, ?_⟩
  filter_upwards [hnarrow, hwide] with L hn hw
  intro j hj
  calc
    eta * (∑ p ∈ candidateQBand (c * L) j, 1 / (p : ℝ)) ≤ eta * V :=
      mul_le_mul_of_nonneg_left ((hw.2.2 j hj).2.2.2) heta.le
    _ ≤ v := (le_div_iff₀ hV).mp (min_le_right _ _)
    _ ≤ _ := hn j hj
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrefixSlots (c L : ℝ) (r J : ℕ) :
    Finset ((candidateQIndices c L) × Fin r) := by
  classical
  exact univ.filter (fun slot => slot.1.val ≤ J ∧ ¬(slot.1.val = 0 ∧ slot.2.val = 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrefixChoices (c L eps : ℝ) (r jStar J : ℕ) :
    (candidateQIndices c L) × Fin r → Finset ℕ :=
  restrictedSlotChoices (candidateQSlotChoices c L r jStar)
    (fun slot => narrowQBand (c * L) eps slot.1.val) (candidatePrefixSlots c L r J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrefixHarmonicMass (c L eps : ℝ) (r jStar J : ℕ) : ℝ :=
  ∑' n : ℕ,
    orderedSlotWeight (candidatePrefixChoices c L eps r jStar J)
      ((r.factorial : ℝ)^(candidateQIndices c L).card) n / (n : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidatePrefixSlots_card_le (c L : ℝ) (r J : ℕ) :
    (candidatePrefixSlots c L r J).card ≤ (J + 1) * r := by
  classical
  have h := card_le_card_of_injOn (s := candidatePrefixSlots c L r J)
    (t := Icc 0 J ×ˢ (univ : Finset (Fin r)))
    (fun slot => (slot.1.val, slot.2)) (by
      intro slot hslot
      have hJ := (mem_filter.mp hslot).2.1
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hJ⟩, mem_univ _⟩) (by
      intro x _ y _ hxy
      exact Prod.ext (Subtype.ext (congrArg (fun z : ℕ × Fin r => z.1) hxy))
        (congrArg (fun z : ℕ × Fin r => z.2) hxy))
  simpa only [card_product, Nat.card_Icc, Nat.sub_zero, card_univ, Fintype.card_fin] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidatePrefixChoices_subset {c L eps : ℝ} (hcL : 0 ≤ c * L)
    (heps : eps ≤ 1/10) {r jStar J : ℕ} (hJ : J < jStar)
    (slot : (candidateQIndices c L) × Fin r) :
    candidatePrefixChoices c L eps r jStar J slot ⊆ candidateQSlotChoices c L r jStar slot := by
  classical
  unfold candidatePrefixChoices restrictedSlotChoices
  split_ifs with hslot
  · have hidx : slot.1.val ≤ J := (mem_filter.mp hslot).2.1
    have hneq : ¬(slot.1.val = jStar ∧ slot.2.val = 0) := by omega
    rw [candidateQSlotChoices, if_neg hneq]
    exact narrowQBand_subset_candidateQBand hcL heps slot.1.val
  · exact subset_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_prefix_harmonic_fraction {c eps : ℝ} (hc : 0 < c)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1/10) (r J : ℕ) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      rho * candidateQHarmonicMass c L r jStar ≤
        candidatePrefixHarmonicMass c L eps r jStar J := by
  obtain ⟨eta, heta, heta1, hratio⟩ := exists_narrowQBand_harmonic_ratio hc heps0 heps1
  refine ⟨eta^((J + 1) * r), pow_pos heta _, ?_⟩
  filter_upwards [hratio] with L hL
  intro jStar hJ
  have hmass : ∀ slot ∈ candidatePrefixSlots c L r J,
      eta * (∑ p ∈ candidateQSlotChoices c L r jStar slot, 1 / (p : ℝ)) ≤
        ∑ p ∈ narrowQBand (c * L) eps slot.1.val, 1 / (p : ℝ) := by
    intro slot hslot
    have hidx : slot.1.val ≤ J := (mem_filter.mp hslot).2.1
    have hneq : ¬(slot.1.val = jStar ∧ slot.2.val = 0) := by omega
    rw [candidateQSlotChoices, if_neg hneq]
    exact hL slot.1.val slot.1.property
  have h := restricted_slot_harmonic_lower (candidateQSlotChoices c L r jStar)
    (fun slot => narrowQBand (c * L) eps slot.1.val) (candidatePrefixSlots c L r J)
    heta.le (by positivity : 0 ≤ (r.factorial : ℝ)^(candidateQIndices c L).card) hmass
  have hnonneg : 0 ≤ candidateQHarmonicMass c L r jStar := by
    exact tsum_nonneg (fun n => div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n))
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one heta.le heta1 (candidatePrefixSlots_card_le c L r J)) hnonneg).trans h
end
section
open scoped BigOperators Classical
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_bilinear_factorization_with_prefix {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (q ζ : ℝ) (k : ℤ) (r : PhysicalResidues P)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (f : PhysicalMarkLists P J ell → ℂ)
    (g : PhysicalSharedLists P J → PhysicalResidues P → PhysicalMarkLists P J ell → ℂ) :
    let tr := fun d : PhysicalSharedLists P J =>
      physicalTranslateResidues r (k * (physicalSharedProduct d : ℕ))
    (∑ L, ∑ R, (physicalStateMass V J ell : ℂ) * (starRingEnd ℂ) (f L) *
      physicalBarePatternScalar V (fun _ => (∅ : Finset (Fin J))) ζ
        (fun L _ _ => κ (physicalSharedPrefix L)) aux L R *
      ((physicalResidueVertexWeight L (Real.sqrt q) r *
        physicalResidueVertexWeight R (Real.sqrt q) (tr (physicalSharedPrefix L)) : ℝ) : ℂ) *
      g (physicalSharedPrefix L) (tr (physicalSharedPrefix L)) R) =
    ∑ d, (starRingEnd ℂ) (physicalSmallCondition V q r d f) *
      (κ d * physicalPhase ζ (physicalSharedProduct d)) *
      physicalSmallCondition V q (tr d) d (g d (tr d)) := by
  classical
  intro tr
  let s : ℂ := physicalSmallConditioningScale V J ell
  let N : ℂ := (physicalStateMass V J ell *
    physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell : ℝ)
  let a : PhysicalMarkLists P J ell → ℂ := fun L =>
    (physicalResidueVertexWeight L (Real.sqrt q) r : ℂ) * (starRingEnd ℂ) (f L)
  let b : PhysicalSharedLists P J → PhysicalMarkLists P J ell → ℂ := fun d R =>
    (physicalResidueVertexWeight R (Real.sqrt q) (tr d) : ℂ) * g d (tr d) R
  let c : PhysicalSharedLists P J → ℂ := fun d => κ d * physicalPhase ζ (physicalSharedProduct d)
  have hs : (starRingEnd ℂ) s * s = N := by
    dsimp [s, N]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two,
      physical_small_conditioning_scale_sq V hV]
  have hf (d : PhysicalSharedLists P J) :
      (starRingEnd ℂ) (physicalSmallCondition V q r d f) =
        (starRingEnd ℂ) s * ∑ L ∈ Finset.univ.filter (fun L => physicalSharedPrefix L = d), a L := by
    rw [physical_small_condition_eq_vertex_sum, map_mul]
    congr 1
    rw [map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro L _
    by_cases h : physicalSharedPrefix L = d
    · simp only [if_pos h, map_mul, Complex.conj_ofReal]
      rfl
    · simp only [if_neg h, map_zero]
  have hg (d : PhysicalSharedLists P J) :
      physicalSmallCondition V q (tr d) d (g d (tr d)) =
        s * ∑ R ∈ Finset.univ.filter (fun R => physicalSharedPrefix R = d), b d R := by
    rw [physical_small_condition_eq_vertex_sum, Finset.sum_filter]
  symm
  calc
    _ = N * ∑ d, (∑ L ∈ Finset.univ.filter (fun L => physicalSharedPrefix L = d), a L) * c d *
        (∑ R ∈ Finset.univ.filter (fun R => physicalSharedPrefix R = d), b d R) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [hf, hg]
      change (starRingEnd ℂ) s * _ * c d * (s * _) = _
      rw [← hs]
      ring
    _ = N * ∑ L, ∑ R, if physicalSharedPrefix L = physicalSharedPrefix R then
        a L * c (physicalSharedPrefix L) * b (physicalSharedPrefix L) R else 0 := by
      rw [finite_fiber_bilinear_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro L _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R _
      rw [physical_bare_empty_prefix]
      by_cases h : physicalSharedPrefix L = physicalSharedPrefix R
      · simp only [if_pos h]
        dsimp [N, a, b, c]
        push_cast
        ring
      · simp only [if_neg h, mul_zero, zero_mul]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedPromotionSlotEquiv {I : Type*} [DecidableEq I] {N : ℕ}
    (T : Finset I) (eligible : Finset (Fin N)) :
    (T ↪ ↥eligible) ≃ (Fin T.card ↪ ↥eligible) :=
  Equiv.embeddingCongr T.equivFin (Equiv.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedPromotionSlotEquiv_apply {I : Type*} [DecidableEq I] {N : ℕ}
    (T : Finset I) (eligible : Finset (Fin N)) (e : T ↪ ↥eligible)
    (i : Fin T.card) :
    unrestrictedPromotionSlotEquiv T eligible e i = e (T.equivFin.symm i) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedPromotionSlotEquiv_selected {I : Type*} [DecidableEq I] {N : ℕ}
    (T : Finset I) (eligible : Finset (Fin N)) (e : T ↪ ↥eligible) :
    promotionSelectedIndices (unrestrictedPromotionSlotEquiv T eligible e) =
      promotionSelectedIndices e := by
  ext j
  simp only [promotionSelectedIndices, mem_map, mem_univ, true_and,
    Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    unrestrictedPromotionSlotEquiv_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨T.equivFin.symm i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨T.equivFin i, by simpa using hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedPromotionSlotEquiv_survivors {I : Type*} [DecidableEq I] {N : ℕ}
    (T : Finset I) (eligible : Finset (Fin N)) (e : T ↪ ↥eligible) :
    unrestrictedEdgeSurvivors (unrestrictedPromotionSlotEquiv T eligible e) =
      unrestrictedEdgeSurvivors e := by
  simp only [unrestrictedEdgeSurvivors, unrestrictedPromotionSlotEquiv_selected]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_memory_slot_reindex {I Z : Type*} [DecidableEq I] {N b : ℕ}
    (T : Finset I) (eligible : Finset (Fin N)) (e : T ↪ ↥eligible)
    (old : Fin N → Z) (transport : Z → Z) (stored : Fin b → Z) :
    unrestrictedEdgeMemory old transport stored (unrestrictedPromotionSlotEquiv T eligible e) =
      unrestrictedEdgeMemory old transport stored e := by
  simp only [unrestrictedEdgeMemory, unrestrictedPromotionSlotEquiv_survivors]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_promotion_slot_sum {I Z E : Type*} [DecidableEq I]
    [AddCommMonoid E] {N b : ℕ} (T : Finset I) (eligible : Finset (Fin N))
    (old : Fin N → Z) (transport : Z → Z) (stored : Fin b → Z)
    (F : (T → Z) → FiniteOrderedTuple Z → E) :
    (∑ e : T ↪ ↥eligible, F (fun i => old (e i).val)
      (unrestrictedEdgeMemory old transport stored e)) =
      ∑ e : Fin T.card ↪ ↥eligible, F (fun i => old (e (T.equivFin i)).val)
        (unrestrictedEdgeMemory old transport stored e) := by
  rw [← (unrestrictedPromotionSlotEquiv T eligible).sum_comp]
  apply sum_congr rfl
  intro e he
  simp only [unrestrictedPromotionSlotEquiv_apply, Equiv.symm_apply_apply,
    unrestricted_edge_memory_slot_reindex]
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_size_reindex {E : Type*} [AddCommMonoid E]
    (F : ℕ → E) (a b Bsrc Btgt : ℕ) :
    (∑ N ∈ range (Bsrc + 1),
      if a ≤ N ∧ N - a + b ≤ Btgt then F (N - a) else 0) =
      ∑ M ∈ range (Btgt + 1),
        if b ≤ M ∧ M - b + a ≤ Bsrc then F (M - b) else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun N _ => N - a + b)
  · intro N hN
    simp only [mem_filter, mem_range] at hN ⊢
    omega
  · intro N hN N' hN' hNN'
    simp only [mem_filter, mem_range] at hN hN'
    omega
  · intro M hM
    simp only [mem_filter, mem_range] at hM
    refine ⟨M - b + a, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      omega
    · omega
  · intro N hN
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_paired_size_reindex {E : Type*} [AddCommMonoid E]
    (A B : ℕ → E) (a b Bsrc Btgt : ℕ)
    (hA : ∀ N, N < a → A N = 0) (hB : ∀ M, M < b → B M = 0)
    (hAB : ∀ k, A (k + a) = B (k + b)) :
    (∑ N ∈ range (Bsrc + 1), if N - a + b ≤ Btgt then A N else 0) =
      ∑ M ∈ range (Btgt + 1), if M - b + a ≤ Bsrc then B M else 0 := by
  calc
    _ = ∑ N ∈ range (Bsrc + 1),
        if a ≤ N ∧ N - a + b ≤ Btgt then A (N - a + a) else 0 := by
      apply sum_congr rfl
      intro N hN
      by_cases ha : a ≤ N
      · simp only [ha, true_and, Nat.sub_add_cancel ha]
      · simp [ha, hA N (Nat.lt_of_not_ge ha)]
    _ = ∑ M ∈ range (Btgt + 1),
        if b ≤ M ∧ M - b + a ≤ Bsrc then A (M - b + a) else 0 :=
      unrestricted_size_reindex (fun k => A (k + a)) a b Bsrc Btgt
    _ = _ := by
      apply sum_congr rfl
      intro M hM
      by_cases hb : b ≤ M
      · simp only [hb, true_and, hAB, Nat.sub_add_cancel hb]
      · simp [hb, hB M (Nat.lt_of_not_ge hb)]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev BoundedOrderedTuple (Z : Type*) (B : ℕ) :=
  Σ N : Fin (B + 1), Fin N.val → Z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedOrderedTupleToFinite {Z : Type*} {B : ℕ}
    (q : BoundedOrderedTuple Z B) : FiniteOrderedTuple Z :=
  ⟨q.1.val, q.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedOrderedTupleToFinite_length_le {Z : Type*} {B : ℕ}
    (q : BoundedOrderedTuple Z B) : (boundedOrderedTupleToFinite q).1 ≤ B := by
  exact Nat.le_of_lt_succ q.1.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedOrderedMemoryWeight {Z : Type*} {B : ℕ}
    (ν : Z → ℝ) (q : BoundedOrderedTuple Z B) : ℝ :=
  (∏ j, ν (q.2 j)) / (q.1.val.factorial : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedOrderedMemoryWeight_nonneg {Z : Type*} {B : ℕ}
    (ν : Z → ℝ) (hν : ∀ z, 0 ≤ ν z) (q : BoundedOrderedTuple Z B) :
    0 ≤ boundedOrderedMemoryWeight ν q := by
  exact div_nonneg (prod_nonneg fun j _ => hν (q.2 j)) (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_memory_smul_sum {Z E : Type*} [Fintype Z]
    [AddCommMonoid E] [Module ℝ E] (ν : Z → ℝ) (B : ℕ)
    (F : FiniteOrderedTuple Z → E) :
    (∑ q : BoundedOrderedTuple Z B,
      boundedOrderedMemoryWeight ν q • F (boundedOrderedTupleToFinite q)) =
    ∑ N : Fin (B + 1), (1 / (N.val.factorial : ℝ)) •
      ∑ q : Fin N.val → Z, (∏ j, ν (q j)) • F ⟨N.val, q⟩ := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro N _
  rw [smul_sum]
  apply sum_congr rfl
  intro q _
  change ((∏ j, ν (q j)) / (N.val.factorial : ℝ)) • F ⟨N.val, q⟩ = _
  rw [smul_smul]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_memory_smul_sum_range {Z E : Type*} [Fintype Z]
    [AddCommMonoid E] [Module ℝ E] (ν : Z → ℝ) (B : ℕ)
    (F : FiniteOrderedTuple Z → E) :
    (∑ q : BoundedOrderedTuple Z B,
      boundedOrderedMemoryWeight ν q • F (boundedOrderedTupleToFinite q)) =
    ∑ N ∈ range (B + 1), (1 / (N.factorial : ℝ)) •
      ∑ q : Fin N → Z, (∏ j, ν (q j)) • F ⟨N, q⟩ := by
  rw [bounded_ordered_memory_smul_sum]
  exact Fin.sum_univ_eq_sum_range
    (fun N => (1 / (N.factorial : ℝ)) • ∑ q : Fin N → Z, (∏ j, ν (q j)) • F ⟨N, q⟩)
    (B + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev BoundedOrderedState (P Z : Type*) (t B : ℕ) :=
  (Fin t → P) × BoundedOrderedTuple Z B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedOrderedStateWeight {P Z : Type*} {t B : ℕ}
    (μ : P → ℝ) (ν : Z → ℝ) (s : BoundedOrderedState P Z t B) : ℝ :=
  (∏ i, μ (s.1 i)) * boundedOrderedMemoryWeight ν s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedOrderedStateWeight_nonneg {P Z : Type*} {t B : ℕ}
    (μ : P → ℝ) (ν : Z → ℝ) (hμ : ∀ p, 0 ≤ μ p) (hν : ∀ z, 0 ≤ ν z)
    (s : BoundedOrderedState P Z t B) : 0 ≤ boundedOrderedStateWeight μ ν s :=
  mul_nonneg (prod_nonneg fun i _ => hμ (s.1 i))
    (boundedOrderedMemoryWeight_nonneg ν hν s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_state_smul_sum {P Z E : Type*} [Fintype P] [Fintype Z]
    [AddCommMonoid E] [Module ℝ E] (μ : P → ℝ) (ν : Z → ℝ) (t B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple Z → E) :
    (∑ s : BoundedOrderedState P Z t B,
      boundedOrderedStateWeight μ ν s • F s.1 (boundedOrderedTupleToFinite s.2)) =
    ∑ active : Fin t → P, ∑ N : Fin (B + 1), (1 / (N.val.factorial : ℝ)) •
      ∑ q : Fin N.val → Z,
        ((∏ i, μ (active i)) * ∏ j, ν (q j)) • F active ⟨N.val, q⟩ := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro active _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro N _
  rw [smul_sum]
  apply sum_congr rfl
  intro q _
  change ((∏ i, μ (active i)) * ((∏ j, ν (q j)) / (N.val.factorial : ℝ))) •
    F active ⟨N.val, q⟩ = _
  rw [smul_smul]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_state_smul_sum_range {P Z E : Type*} [Fintype P] [Fintype Z]
    [AddCommMonoid E] [Module ℝ E] (μ : P → ℝ) (ν : Z → ℝ) (t B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple Z → E) :
    (∑ s : BoundedOrderedState P Z t B,
      boundedOrderedStateWeight μ ν s • F s.1 (boundedOrderedTupleToFinite s.2)) =
    ∑ active : Fin t → P, ∑ N ∈ range (B + 1), (1 / (N.factorial : ℝ)) •
      ∑ q : Fin N → Z,
        ((∏ i, μ (active i)) * ∏ j, ν (q j)) • F active ⟨N, q⟩ := by
  rw [bounded_ordered_state_smul_sum]
  apply sum_congr rfl
  intro active _
  exact Fin.sum_univ_eq_sum_range (fun N => (1 / (N.factorial : ℝ)) •
    ∑ q : Fin N → Z, ((∏ i, μ (active i)) * ∏ j, ν (q j)) • F active ⟨N, q⟩) (B + 1)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_energy_of_pairing {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → ℝ) (ν w : J → ℝ) (v A : I → ℝ) (D : J → ℝ)
    (u : I → ℂ) (f : J → ℂ) {R C : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hw : ∀ j, 0 < w j)
    (hR : 0 ≤ R)
    (hcauchy : ∀ i, ‖u i‖ ^ 2 ≤ R * v i * A i)
    (hpair : (∑ i, μ i * v i * A i) =
      ∑ j, ν j * D j * (‖f j‖ ^ 2 / w j))
    (hreverse : ∀ j, D j ≤ C * w j) :
    (∑ i, μ i * ‖u i‖ ^ 2) ≤ R * C * ∑ j, ν j * ‖f j‖ ^ 2 := by
  calc
    _ ≤ ∑ i, μ i * (R * v i * A i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcauchy i) (hμ i)
    _ = R * ∑ i, μ i * v i * A i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ = R * ∑ j, ν j * D j * (‖f j‖ ^ 2 / w j) := by rw [hpair]
    _ ≤ R * ∑ j, ν j * (C * w j) * (‖f j‖ ^ 2 / w j) := by
      apply mul_le_mul_of_nonneg_left _ hR
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hreverse j) (hν j))
        (div_nonneg (sq_nonneg _) (hw j).le)
    _ = _ := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hwj : w j ≠ 0 := (hw j).ne'
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_energy_of_complex_pairing {I J : Type*}
    [Fintype I] [Fintype J] (μ : I → ℝ) (ν w : J → ℝ) (v : I → ℝ)
    (A : I → ℂ) (D : J → ℂ) (u : I → ℂ) (f : J → ℂ) {R C : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) (hw : ∀ j, 0 < w j)
    (hR : 0 ≤ R)
    (hcauchy : ∀ i, ‖u i‖ ^ 2 ≤ R * v i * (A i).re)
    (hpair : (∑ i, (μ i : ℂ) * (v i : ℂ) * A i) =
      ∑ j, (ν j : ℂ) * D j * ((‖f j‖ ^ 2 / w j : ℝ) : ℂ))
    (hreverse : ∀ j, (D j).re ≤ C * w j) :
    (∑ i, μ i * ‖u i‖ ^ 2) ≤ R * C * ∑ j, ν j * ‖f j‖ ^ 2 := by
  apply finite_weighted_energy_of_pairing μ ν w v (fun i => (A i).re) (fun j => (D j).re)
    u f hμ hν hw hR hcauchy _ hreverse
  simpa only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero, sub_zero] using congrArg Complex.re hpair
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanAuxiliaryWeight {A P : Type*} [Fintype A] [DecidableEq A]
    (μ : P → ℝ) (aux : A → P) : ℝ := ∏ a, μ (aux a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanAuxiliaryCollision {A S I P : Type*}
    (source : S → P) (target : I → P) (aux : A → P) : Prop :=
  ∃ a, (∃ s, aux a = source s) ∨ (∃ i, aux a = target i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_coordinate_mass {A P : Type*} [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ : ∑ p, μ p = 1) (a : A) (p : P) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux * (if aux a = p then 1 else 0)) = μ p := by
  have hprod (aux : A → P) :
      cleanAuxiliaryWeight μ aux * (if aux a = p then 1 else 0) =
        ∏ i, μ (aux i) * (if i = a then (if aux i = p then 1 else 0) else 1) := by
    rw [prod_mul_distrib]
    congr 1
    rw [prod_eq_single a]
    · simp
    · intro b hb hba
      simp only [if_neg hba]
    · simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (z : P) => μ z *
    (if i = a then (if z = p then 1 else 0) else 1))]
  have hlocal (i : A) :
      (∑ z : P, μ z * (if i = a then (if z = p then 1 else 0) else 1)) =
        if i = a then μ p else 1 := by
    by_cases hi : i = a
    · simp [hi]
    · simp [hi, hμ]
  simp_rw [hlocal]
  rw [prod_eq_single a]
  · simp
  · intro b hb hba
    simp only [if_neg hba]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_weighted_exists_le_sum {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (event : J → Ω → Prop) :
    (∑ x, w x * (if ∃ j, event j x then 1 else 0)) ≤
      ∑ j, ∑ x, w x * (if event j x then 1 else 0) := by
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  by_cases he : ∃ j, event j x
  · obtain ⟨j, hj⟩ := he
    rw [if_pos ⟨j, hj⟩, mul_one]
    calc
      w x = w x * (if event j x then 1 else 0) := by rw [if_pos hj, mul_one]
      _ ≤ ∑ i, w x * (if event i x then 1 else 0) := by
        have hnn : ∀ i ∈ (univ : Finset J), 0 ≤ w x * (if event i x then 1 else 0) := by
          intro i hi
          exact mul_nonneg (hw x) (by split_ifs <;> norm_num)
        exact single_le_sum hnn (mem_univ j)
  · rw [if_neg he, mul_zero]
    exact sum_nonneg (fun i _ => mul_nonneg (hw x) (by split_ifs <;> norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_hits_mass_le {A S P : Type*}
    [Fintype A] [DecidableEq A] [Fintype S] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (labels : S → P) (a₀ : ℝ) (hatom : ∀ p, μ p ≤ a₀) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
      (if ∃ a s, aux a = labels s then 1 else 0)) ≤
        (Fintype.card A : ℝ) * Fintype.card S * a₀ := by
  have he (aux : A → P) : (∃ a s, aux a = labels s) ↔
      ∃ z : A × S, aux z.1 = labels z.2 := by
    constructor
    · rintro ⟨a, s, h⟩
      exact ⟨⟨a, s⟩, h⟩
    · rintro ⟨⟨a, s⟩, h⟩
      exact ⟨a, s, h⟩
  simp_rw [he]
  calc
    _ ≤ ∑ z : A × S, ∑ aux : A → P,
        cleanAuxiliaryWeight μ aux * (if aux z.1 = labels z.2 then 1 else 0) :=
      clean_weighted_exists_le_sum _ (fun aux => prod_nonneg (fun a _ => hμ0 (aux a))) _
    _ = ∑ z : A × S, μ (labels z.2) := by simp_rw [clean_auxiliary_coordinate_mass μ hμ]
    _ ≤ ∑ _z : A × S, a₀ := sum_le_sum (fun z _ => hatom (labels z.2))
    _ = _ := by simp [Fintype.card_prod, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_collision_mass_le {A S I P : Type*}
    [Fintype A] [DecidableEq A] [Fintype S] [Fintype I] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (source : S → P) (target : I → P) (a₀ : ℝ) (hatom : ∀ p, μ p ≤ a₀) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
      (if cleanAuxiliaryCollision source target aux then 1 else 0)) ≤
        (Fintype.card A : ℝ) * (Fintype.card S + Fintype.card I) * a₀ := by
  have he (aux : A → P) : cleanAuxiliaryCollision source target aux ↔
      ∃ a s, aux a = Sum.elim source target s := by
    constructor
    · rintro ⟨a, ⟨s, hs⟩ | ⟨i, hi⟩⟩
      · exact ⟨a, Sum.inl s, hs⟩
      · exact ⟨a, Sum.inr i, hi⟩
    · rintro ⟨a, s | i, h⟩
      · exact ⟨a, Or.inl ⟨s, h⟩⟩
      · exact ⟨a, Or.inr ⟨i, h⟩⟩
  simp_rw [he]
  simpa only [Fintype.card_sum, Nat.cast_add] using
    clean_auxiliary_hits_mass_le μ hμ0 hμ (Sum.elim source target) a₀ hatom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_label_law_atom_le {G : Type*} {P : G → Finset ℕ}
    (V : G → ℝ) (g : G) (hV : 0 < V g) {P₀ : ℝ} (hP₀ : 0 < P₀)
    (p : P g) (hp : P₀ ≤ (p.val : ℝ)) :
    physicalLabelLaw V g p ≤ 1 / (V g * P₀) := by
  unfold physicalLabelLaw
  exact one_div_le_one_div_of_le (mul_pos hV hP₀)
    (mul_le_mul_of_nonneg_left hp hV.le)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_dyadic_reciprocal_Icc (J : ℕ) :
    (∑ j ∈ Icc 0 J, (1 : ℝ) / 2^j) = 2 - 1 / 2^J := by
  rw [← Nat.range_succ_eq_Icc_zero]
  simp_rw [← one_div_pow]
  rw [geom_sum_eq (by norm_num : (1 / (2 : ℝ)) ≠ 1)]
  rw [pow_succ]
  rw [one_div_pow]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_dyadic_reciprocal_Icc_le_two (J : ℕ) :
    (∑ j ∈ Icc 0 J, (1 : ℝ) / 2^j) ≤ 2 := by
  rw [sum_dyadic_reciprocal_Icc]
  have h : (0 : ℝ) ≤ 1 / 2^J := by positivity
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_dyadic_reciprocal_Ioc_le (J N : ℕ) :
    (∑ j ∈ Ioc J N, (1 : ℝ) / 2^j) ≤ 1 / 2^J := by
  have hset : Ioc J N = Ico (J + 1) (N + 1) := by
    ext j
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset]
  simp_rw [← one_div_pow]
  have h := geom_sum_Ico_le_of_lt_one (m := J + 1) (n := N + 1)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 / (2 : ℝ)) < 1)
  have hid : (1 / (2 : ℝ))^(J + 1) / (1 - 1 / 2) = (1 / 2)^J := by
    rw [pow_succ]
    ring
  rwa [hid] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_Icc_zero_split {N J : ℕ} (hJN : J ≤ N) (f : ℕ → ℝ) :
    (∑ j ∈ Icc 0 N, f j) = (∑ j ∈ Icc 0 J, f j) + ∑ j ∈ Ioc J N, f j := by
  have hu : Icc 0 N = Icc 0 J ∪ Ioc J N := by
    ext j
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Icc 0 J) (Ioc J N) := by
    apply disjoint_left.mpr
    intro j hj hk
    have h1 := (mem_Icc.mp hj).2
    have h2 := (mem_Ioc.mp hk).1
    omega
  rw [hu, sum_union hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_prefix_sum_error {J : ℕ} {B eps : ℝ}
    (hB : 0 ≤ B) (heps : 0 ≤ eps) (f : ℕ → ℝ)
    (hprefix : ∀ j ∈ Icc 0 J,
      |f j - (11/10 : ℝ) * B / 2^j| ≤ eps * B / 2^j) :
    |(∑ j ∈ Icc 0 J, f j) - ((11/5 : ℝ) * B - (11/10 : ℝ) * B / 2^J)| ≤
      2 * eps * B := by
  have hm : (∑ j ∈ Icc 0 J, (11/10 : ℝ) * B / 2^j) =
      (11/5 : ℝ) * B - (11/10 : ℝ) * B / 2^J := by
    simp_rw [div_eq_mul_inv]
    rw [← mul_sum]
    have hs : (∑ j ∈ Icc 0 J, ((2 : ℝ)^j)⁻¹) = 2 - 1 / 2^J := by
      simpa only [one_div] using sum_dyadic_reciprocal_Icc J
    rw [hs]
    ring
  rw [← hm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hprefix).trans ?_)
  calc
    (∑ j ∈ Icc 0 J, eps * B / 2^j) = eps * B * (∑ j ∈ Icc 0 J, (1 : ℝ) / 2^j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ eps * B * 2 := mul_le_mul_of_nonneg_left (sum_dyadic_reciprocal_Icc_le_two J) (mul_nonneg heps hB)
    _ = 2 * eps * B := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_sum_midpoint_error {N J : ℕ} (hJN : J ≤ N) {B eps : ℝ}
    (hB : 0 ≤ B) (heps : 0 ≤ eps) (f : ℕ → ℝ)
    (hprefix : ∀ j ∈ Icc 0 J,
      |f j - (11/10 : ℝ) * B / 2^j| ≤ eps * B / 2^j)
    (htail : ∀ j ∈ Ioc J N, 0 ≤ f j ∧ f j ≤ (6/5 : ℝ) * B / 2^j) :
    |(∑ j ∈ Icc 0 N, f j) - (11/5 : ℝ) * B| ≤
      2 * eps * B + (6/5 : ℝ) * B / 2^J := by
  have hpre := abs_le.mp (dyadic_prefix_sum_error hB heps f hprefix)
  have htail0 : 0 ≤ ∑ j ∈ Ioc J N, f j := sum_nonneg (fun j hj => (htail j hj).1)
  have htail1 : (∑ j ∈ Ioc J N, f j) ≤ (6/5 : ℝ) * B / 2^J := by
    calc
      _ ≤ ∑ j ∈ Ioc J N, (6/5 : ℝ) * B / 2^j := sum_le_sum (fun j hj => (htail j hj).2)
      _ = (6/5 : ℝ) * B * (∑ j ∈ Ioc J N, (1 : ℝ) / 2^j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intros
        ring
      _ ≤ (6/5 : ℝ) * B * (1 / 2^J) :=
        mul_le_mul_of_nonneg_left (sum_dyadic_reciprocal_Ioc_le J N) (by positivity)
      _ = _ := by ring
  rw [sum_Icc_zero_split hJN]
  apply abs_le.mpr
  have hcompare : (11/10 : ℝ) * B / 2^J ≤ (6/5 : ℝ) * B / 2^J := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hmid : 0 ≤ (11/10 : ℝ) * B / 2^J := by positivity
  constructor <;> linarith
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_candidateQIndices_of_scale {c L : ℝ} {j : ℕ}
    (hlog : 0 < Real.log L)
    (hscale : 20 * Real.log L ≤ c * L / 2^j) : j ∈ candidateQIndices c L := by
  have hd : 0 < 20 * Real.log L := by positivity
  have hp0 : (0 : ℝ) < 2^j := by positivity
  have hpow : (2 : ℝ)^j ≤ c * L / (20 * Real.log L) := by
    apply (le_div_iff₀ hd).mpr
    have h := (le_div_iff₀ hp0).mp hscale
    nlinarith only [h]
  have hz1 : 1 ≤ c * L / (20 * Real.log L) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hpow
  have hz0 : 0 < c * L / (20 * Real.log L) := zero_lt_one.trans_le hz1
  have hf : 0 ≤ Real.log (c * L / (20 * Real.log L)) / Real.log 2 := by
    exact div_nonneg (Real.log_nonneg hz1) (by positivity)
  have hlg := Real.log_le_log hp0 hpow
  rw [Real.log_pow] at hlg
  apply mem_Icc.mpr
  refine ⟨Nat.zero_le _, (Nat.le_floor_iff hf).mpr ?_⟩
  exact (le_div_iff₀ (by positivity : 0 < Real.log 2)).mpr hlg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_fixed_candidateQ_prefix {c : ℝ} (hc : 0 < c) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, Icc 0 J ⊆ candidateQIndices c L := by
  have hlogdiv : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall := hlogdiv.eventually_le_const
    (show (0 : ℝ) < c / (20 * 2^J) by positivity)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with L hratio hL
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hscale : 20 * Real.log L ≤ c * L / 2^J := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^J)).mpr
    have h := (div_le_div_iff₀ hL0 (show (0 : ℝ) < 20 * 2^J by positivity)).mp hratio
    nlinarith only [h]
  have hJ := mem_candidateQIndices_of_scale (Real.log_pos hL) hscale
  intro j hj
  exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hj).2.trans (mem_Icc.mp hJ).2⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roughBand_value_bounds {A B W : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {n : ℕ} (hn : n ∈ roughBand A B W) : A < (n : ℝ) ∧ (n : ℝ) ≤ B := by
  have h := mem_Ioc.mp (mem_filter.mp hn).1
  exact ⟨(Nat.floor_lt hA).mp h.1, (Nat.le_floor_iff hB).mp h.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_slot_log_bounds (c L : ℝ) (r jStar : ℕ)
    (slot : (candidateQIndices c L) × Fin r) {n : ℕ}
    (hn : n ∈ candidateQSlotChoices c L r jStar slot) :
    c * L / 2^slot.1.val < Real.log n ∧
      Real.log n ≤ (6/5 : ℝ) * (c * L) / 2^slot.1.val := by
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero (candidate_Q_slot_nonzero c L r jStar slot hn)
  unfold candidateQSlotChoices at hn
  split_ifs at hn with hslot
  · have h := roughBand_value_bounds (Real.exp_pos (c * L / 2^jStar)).le
      (Real.exp_pos ((6/5 : ℝ) * c * L / 2^jStar)).le hn
    rw [hslot.1]
    exact ⟨(Real.lt_log_iff_exp_lt hn0).mpr h.1,
      (Real.log_le_iff_le_exp hn0).mpr (by simpa only [mul_assoc] using h.2)⟩
  · have h := (mem_dyadicPrimeBand_iff (c * L) 1 (6/5) slot.1.val n).mp hn
    exact ⟨(Real.lt_log_iff_exp_lt hn0).mpr (by simpa only [one_mul] using h.2.1),
      (Real.log_le_iff_le_exp hn0).mpr h.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem narrowQBand_log_deviation (s eps : ℝ) (j : ℕ) {n : ℕ}
    (hn : n ∈ narrowQBand s eps j) :
    |Real.log n - (11/10 : ℝ) * s / 2^j| ≤ eps * s / 2^j := by
  have h := (mem_dyadicPrimeBand_iff s ((11/10 : ℝ) - eps) ((11/10 : ℝ) + eps) j n).mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h.1.pos
  have hlo := (Real.lt_log_iff_exp_lt hn0).mpr h.2.1
  have hhi := (Real.log_le_iff_le_exp hn0).mpr h.2.2
  have hloweq : ((11/10 : ℝ) - eps) * s / 2^j = (11/10 : ℝ) * s / 2^j - eps * s / 2^j := by ring
  have hhieq : ((11/10 : ℝ) + eps) * s / 2^j = (11/10 : ℝ) * s / 2^j + eps * s / 2^j := by ring
  rw [hloweq] at hlo
  rw [hhieq] at hhi
  apply abs_le.mpr
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prefix_slot_log_deviation {c L eps : ℝ} {r jStar J : ℕ}
    (slot : (candidateQIndices c L) × Fin r)
    (hidx : slot.1.val ≤ J) (hfree : ¬(slot.1.val = 0 ∧ slot.2.val = 0))
    {n : ℕ} (hn : n ∈ candidatePrefixChoices c L eps r jStar J slot) :
    |Real.log n - (11/10 : ℝ) * (c * L) / 2^slot.1.val| ≤
      eps * (c * L) / 2^slot.1.val := by
  classical
  have hm : slot ∈ candidatePrefixSlots c L r J := mem_filter.mpr ⟨mem_univ _, hidx, hfree⟩
  simp only [candidatePrefixChoices, restrictedSlotChoices, if_pos hm] at hn
  exact narrowQBand_log_deviation (c * L) eps slot.1.val hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prefix_slot_log_bounds {c L eps : ℝ} (hcL : 0 ≤ c * L)
    (heps : eps ≤ 1/10) {r jStar J : ℕ} (hJ : J < jStar)
    (slot : (candidateQIndices c L) × Fin r) {n : ℕ}
    (hn : n ∈ candidatePrefixChoices c L eps r jStar J slot) :
    0 ≤ Real.log n ∧ Real.log n ≤ (6/5 : ℝ) * (c * L) / 2^slot.1.val := by
  have h := candidate_Q_slot_log_bounds c L r jStar slot
    (candidatePrefixChoices_subset hcL heps hJ slot hn)
  exact ⟨(by positivity : (0 : ℝ) ≤ c * L / 2^slot.1.val).trans h.1.le, h.2⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def completedSlotLog {I : Type*} [DecidableEq I]
    (x : I → ℕ) (free : I) (midpoint : ℝ) (i : I) : ℝ :=
  if i = free then midpoint else Real.log (x i)
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  (x : I → ℕ)
  (free : I)
  (midpoint : ℝ)
  (hx : ∀ i : {i : I // i ≠ free}, x i.val ≠ 0)
include I sharedInstance1 sharedInstance2 x free midpoint hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem completed_slot_log_sum  :
    (∑ i, completedSlotLog x free midpoint i) = midpoint +
      Real.log (∏ i : {i : I // i ≠ free}, (x i.val : ℝ)) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ free]
  simp only [completedSlotLog]
  congr 1
  rw [Real.log_prod (fun i _ => by exact_mod_cast hx i)]
  apply sum_congr rfl
  intro i _
  simp only [if_neg i.property]
end
end
end Bounty
end

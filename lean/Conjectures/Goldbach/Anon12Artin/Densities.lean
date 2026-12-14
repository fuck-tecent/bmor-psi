import Conjectures.Goldbach.Anon12Artin.Normalizer
import Conjectures.Goldbach.Anon12Artin.Local

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset Filter AnalyticNumberTheory.PrimeDistribution Ogp12FiWeighted_aux

noncomputable section

def sieving (z q : ℕ) := (Nat.primesLE z).filter fun r => 3 < r ∧ r ≠ q

def dimension (both : Bool) : ℕ := if both then 2 else 1

def probability (both : Bool) (r : ℕ) : ℝ :=
  if both then (2*r-1 + ((r : ℝ)-1) * ZMod.χ₄ r) / (r : ℝ)^2
  else 1 / ((r : ℝ) - ZMod.χ₄ r)

def model (both : Bool) (r : ℕ) : ℝ :=
  (dimension both : ℝ) * (r : ℝ)⁻¹ + (if both then (ZMod.χ₄ r : ℝ)/r else 0) -
    2 * ((r : ℝ)^2)⁻¹

lemma chi_bounds (r : ℕ) : -1 ≤ (ZMod.χ₄ r : ℝ) ∧ (ZMod.χ₄ r : ℝ) ≤ 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

lemma probability_bounds (both : Bool) {r : ℕ} (hr : 3 < r) :
    (0 < probability both r ∧ probability both r < 1) ∧
    model both r ≤ probability both r ∧ probability both r ≤ 3 / r := by
  have hl : (3 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨hneg,hpos⟩ := chi_bounds r
  have hden : 0 < (r : ℝ) - ZMod.χ₄ r := by linarith
  have hlow := mul_le_mul_of_nonneg_left hneg (show 0 ≤ (r : ℝ)-1 by linarith)
  have hhigh := mul_le_mul_of_nonneg_left hpos (show 0 ≤ (r : ℝ)-1 by linarith)
  cases both <;> simp only [probability, dimension, model, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_ofNat, Nat.cast_one] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> nlinarith

lemma admissible_prob (both : Bool) {z q r : ℕ} (hr : r ∈ sieving z q) :
    r.Prime ∧ 0 < probability both r ∧ probability both r < 1 :=
  ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hr).1, (probability_bounds both (mem_filter.mp hr).2.1).1⟩

lemma model_le (both : Bool) {r : ℕ} (hr : r.Prime) : model both r ≤ 3 := by
  have htwo : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hr0 : (0 : ℝ) < r := by linarith
  have hchi := (chi_bounds r).2
  have hinv : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs : (ZMod.χ₄ r : ℝ) / r ≤ 1 := (div_le_one hr0).mpr (by linarith)
  have hsq : 0 ≤ ((r : ℝ)^2)⁻¹ := by positivity
  cases both <;> simp only [model, dimension, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_ofNat, Nat.cast_one] <;> linarith

lemma removed (both : Bool) (z q : ℕ) :
    (∑ r ∈ Nat.primesLE z, model both r) - 15 ≤ ∑ r ∈ sieving z q, probability both r := by
  let omitted := (Nat.primesLE z).filter fun r => ¬ (3 < r ∧ r ≠ q)
  have hs : omitted ⊆ insert q (range 4) := by
    intro r hr
    have hn := (mem_filter.mp hr).2
    simp only [mem_insert, mem_range]
    omega
  have hc : omitted.card ≤ 5 := by
    have := (card_le_card hs).trans (card_insert_le q (range 4))
    simpa using this
  have ho : (∑ r ∈ omitted, model both r) ≤ 15 := by
    refine (sum_le_sum (fun r hr => model_le both (Nat.prime_of_mem_primesLE
      (mem_filter.mp (show r ∈ omitted from hr)).1))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    linarith [show (omitted.card : ℝ) ≤ 5 by exact_mod_cast hc]
  have hkeep : (∑ r ∈ sieving z q, model both r) ≤ ∑ r ∈ sieving z q, probability both r :=
    sum_le_sum fun r hr => (probability_bounds both (mem_filter.mp hr).2.1).2.1
  have heq : (∑ r ∈ sieving z q, model both r) + (∑ r ∈ omitted, model both r) =
      ∑ r ∈ Nat.primesLE z, model both r := sum_filter_add_sum_filter_not _ _ _
  linarith only [heq, hkeep, ho]

lemma signed_model (both : Bool) : ∃ bound : ℝ, ∀ᶠ z : ℕ in atTop,
    -bound ≤ ∑ r ∈ Nat.primesLE z, (if both then (ZMod.χ₄ r : ℝ) / r else 0) := by
  cases both
  · exact ⟨0, Eventually.of_forall (by simp)⟩
  obtain ⟨limit,ht⟩ := signedRecip_limit
  refine ⟨1-limit, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (show limit-1 < limit by linarith))] with z hz
  have heq : Nat.primesLE z = (range (z+1)).filter Nat.Prime := by
    ext r
    simp only [Nat.mem_primesLE, mem_filter, mem_range, Nat.lt_succ_iff]
  rw [heq, sum_filter, neg_sub]
  exact hz.le

lemma log_lower (both : Bool) : ∃ cost : ℝ, ∀ᶠ z : ℕ in atTop, ∀ q : ℕ,
    (dimension both : ℝ) * Real.log (Real.log z) - cost ≤
      ∑ r ∈ sieving z q, probability both r := by
  obtain ⟨bound,hsigned⟩ := signed_model both
  let cost := 2*mertensOneBound / Real.log 2 - meisselMertensConstant
  refine ⟨(dimension both : ℝ) * cost + bound + 17, ?_⟩
  filter_upwards [hsigned, eventually_ge_atTop 2] with z hs hz
  intro q
  have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hm := (abs_le.mp (abs_mertens_two_sub_le hz2)).1
  rw [Nat.floor_natCast] at hm
  have hb : 2*mertensOneBound / Real.log z ≤ 2*mertensOneBound / Real.log 2 :=
    div_le_div_of_nonneg_left (by linarith [mertensOneBound_pos])
      (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hz2)
  have hrec : Real.log (Real.log z) - cost ≤ ∑ r ∈ Nat.primesLE z, (r : ℝ)⁻¹ := by
    unfold cost
    linarith only [hb, hm]
  have hsq : (∑ r ∈ Nat.primesLE z, ((r : ℝ)^2)⁻¹) ≤ 1 := by
    have hsub : Nat.primesLE z ⊆ Ioc 1 z := by
      intro r hr
      exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hr).one_lt, (Nat.mem_primesLE.mp hr).1⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
    refine (sum_Ioc_inv_sq_le_sub (by decide : (1 : ℕ) ≠ 0) (by omega : 1 ≤ z)).trans ?_
    simp
  refine le_trans ?_ (removed both z q)
  simp only [model, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg (α := ℝ) (dimension both)),hs,hsq]

lemma log_upper (both : Bool) {z : ℕ} (hz : 1 < z) (hbig : mertensOneBound ≤ Real.log z)
    (q : ℕ) : 2 * (∑ r ∈ sieving z q, probability both r * Real.log r) ≤ Real.log (↑(z^16 : ℕ)) := by
  have hm := (abs_le.mp (abs_mertens_one_sub_log_le
    (show (1 : ℝ) ≤ z by exact_mod_cast hz.le))).2
  rw [Nat.floor_natCast] at hm
  have hh : (∑ r ∈ sieving z q, probability both r * Real.log r) ≤
      3 * ∑ r ∈ Nat.primesLE z, Real.log r / r := by
    rw [mul_sum]
    apply le_trans (b := ∑ r ∈ sieving z q, 3 * (Real.log r / r))
    · apply sum_le_sum
      intro r hr
      have hprime := (admissible_prob both hr).1
      have hl : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hprime.one_le)
      refine (mul_le_mul_of_nonneg_right (probability_bounds both (mem_filter.mp hr).2.1).2.2 hl).trans_eq ?_
      ring
    · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro r hr _
      have hl : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hr).one_le)
      positivity
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  linarith only [hm, hh, hbig, mertensOneBound_pos]

theorem uniform_normalizer (both : Bool) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in atTop, ∀ q : ℕ,
    c * Real.log z ^ dimension both ≤ normalizer (z^16) (sieving z q) (probability both) := by
  obtain ⟨cost,hcost⟩ := log_lower both
  refine ⟨Real.exp (-cost) / 2, by positivity, ?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcost, ht.eventually_ge_atTop mertensOneBound, eventually_gt_atTop 1]
    with z hb hl hz
  intro q
  have hl0 : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  refine le_trans ?_ (normalizer_lower (one_lt_pow₀ hz (by decide : (16 : ℕ) ≠ 0))
    (fun _ hr => admissible_prob both hr) (log_upper both hz hl q))
  have he := Real.exp_le_exp.mpr (hb q)
  rw [← Real.log_pow, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)] at he
  linarith only [he]

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg

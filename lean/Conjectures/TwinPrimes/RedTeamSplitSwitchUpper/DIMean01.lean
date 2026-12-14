import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DILimits00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RecursionPayments
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
theorem initial_small_scale_payment {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L) (hY : 0 ≤ Y) (hYL : Y ≤ L ^ (2 : ℕ)) (hLR : L ≤ recursionThreshold) :
    initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := initialConstant_pos
  have hB := averageConstant_pos
  have hR : 1 ≤ recursionThreshold := hL.trans hLR
  have hprod : 2 * L * P * Y ≤ 2 * L ^ (4 : ℕ) := by
    calc
      _ ≤ 2 * L * L * L ^ (2 : ℕ) := by gcongr
      _ = _ := by ring
  have hfactor : (2 * L * P * Y) ^ epsilon ≤ 2 * L := by
    apply (Real.rpow_le_rpow (by positivity) hprod epsilon_pos.le).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hL0.le _),
      ← Real.rpow_natCast_mul hL0.le]
    have htwo : (2 : ℝ) ^ epsilon ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [epsilon, d] : epsilon ≤ 1)
    have hfour : L ^ ((4 : ℝ) * epsilon) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (by norm_num [epsilon, d] : (4 : ℝ) * epsilon ≤ 1)
    convert mul_le_mul htwo hfour (by positivity) (by norm_num) using 1 <;> norm_num
  have hsq : L ≤ L ^ (2 : ℕ) := le_self_pow₀ hL (by decide)
  have hsum : L + P + Y ≤ 3 * L ^ (2 : ℕ) := by linarith
  have hrough : initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      6 * initialConstant * L ^ (3 : ℕ) * P := by
    calc
      _ ≤ initialConstant * (2 * L) * P * (3 * L ^ (2 : ℕ)) := by gcongr
      _ = _ := by ring
  have hL3 : L ^ (3 : ℕ) ≤ recursionThreshold ^ (4 : ℕ) :=
    (pow_le_pow_left₀ hL0.le hLR _).trans (pow_le_pow_right₀ hR (by decide))
  have hpay : 6 * initialConstant * L ^ (3 : ℕ) ≤ averageConstant / 2 := by
    apply le_trans _ Threshold.initial_recursion_base_payment
    calc
      _ ≤ 6 * initialConstant * recursionThreshold ^ (4 : ℕ) := by gcongr
      _ ≤ 10 * initialConstant * recursionThreshold ^ (4 : ℕ) := by gcongr; norm_num
  have hgrowth : 1 ≤ L ^ (1 + 4 * d) := Real.one_le_rpow hL (by have := d_pos; positivity)
  exact hrough.trans ((mul_le_mul_of_nonneg_right hpay (by linarith)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hgrowth) (by linarith)))

set_option maxHeartbeats 2600000 in
theorem initial_high_frequency_payment {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L) (hY : 0 ≤ Y) (hYL : Y ≤ L) :
    initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := initialConstant_pos
  have hprod : 2 * L * P * Y ≤ 2 * L ^ (3 : ℕ) := by
    calc
      _ ≤ 2 * L * L * L := by gcongr
      _ = _ := by ring
  have hfactor : (2 * L * P * Y) ^ epsilon ≤ 2 * L ^ (3 * epsilon) := by
    apply (Real.rpow_le_rpow (by positivity) hprod epsilon_pos.le).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hL0.le _),
      ← Real.rpow_natCast_mul hL0.le]
    have htwo : (2 : ℝ) ^ epsilon ≤ 2 := by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [epsilon, d] : epsilon ≤ 1))
    convert mul_le_mul_of_nonneg_right htwo
      (Real.rpow_nonneg hL0.le (3 * epsilon)) using 1 <;> norm_num
  have hsum : L + P + Y ≤ 3 * L := by linarith
  have hrough : initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      6 * initialConstant * L ^ (1 + 3 * epsilon) * P := by
    calc
      _ ≤ initialConstant * (2 * L ^ (3 * epsilon)) * P * (3 * L) := by gcongr
      _ = 6 * initialConstant * (L ^ (1 : ℝ) * L ^ (3 * epsilon)) * P := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hL0]
  have hexp : L ^ (1 + 3 * epsilon) ≤ L ^ (1 + 4 * d) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num [epsilon, d])
  calc
    _ ≤ 6 * initialConstant * L ^ (1 + 3 * epsilon) * P := hrough
    _ ≤ 6 * initialConstant * L ^ (1 + 4 * d) * P := by gcongr
    _ ≤ _ := by gcongr; exact Threshold.initial_high_P_payment

set_option maxHeartbeats 2600000 in
theorem additive_power_payment {L : ℝ} (hL : 1 ≤ L) :
    exchangeConstant * (1 + 3 * Real.log (2 * L)) * (3 * L) ≤
      (10 * exchangeConstant / d) * L ^ (1 + 4 * d) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := exchangeConstant_pos
  have hd := d_pos
  have hb := logarithmic_budget_le_power hL (by positivity : 0 < 4 * d)
    (by norm_num [d] : 4 * d ≤ 1)
  calc
    _ ≤ exchangeConstant * ((10 / (4 * d)) * L ^ (4 * d)) * (3 * L) := by gcongr
    _ = ((15 / 2 : ℝ) * exchangeConstant / d) * (L ^ (1 : ℝ) * L ^ (4 * d)) := by rw [Real.rpow_one]; ring
    _ = ((15 / 2 : ℝ) * exchangeConstant / d) * L ^ (1 + 4 * d) := by rw [← Real.rpow_add hL0]
    _ ≤ _ := by gcongr; norm_num

set_option maxHeartbeats 2600000 in
theorem recursion_additive_payment {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        ((L + P + L ^ (1 - 2 * d)) * P) ≤
      (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := exchangeConstant_pos
  have hB := averageConstant_pos
  have hsum : L + P + L ^ (1 - 2 * d) ≤ 3 * L := by
    linarith [recursion_center_le_level hL]
  have hlog := recursion_logarithmic_bound hL hP
  have hlog3 : 0 ≤ 1 + 3 * Real.log (2 * L) := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * L)
    linarith
  calc
    _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) * (3 * L * P) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlog hC.le)
        (mul_le_mul_of_nonneg_right hsum (by linarith))
      · exact mul_nonneg (by positivity [Real.rpow_nonneg hL0.le (1 - 2 * d)]) (by linarith)
      · exact mul_nonneg hC.le hlog3
    _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) * (3 * L)) * P := by ring
    _ ≤ ((10 * exchangeConstant / d) * L ^ (1 + 4 * d)) * P :=
      mul_le_mul_of_nonneg_right (additive_power_payment hL) (by linarith)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right Threshold.exchange_additive_payment (Real.rpow_nonneg hL0.le _)) (by linarith)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InverseMean
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
def nondegenerateIndices (S : Finset ℕ+) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  (inverseIndices S).filter (fun x => (inversePair x.2).1 * (inversePair x.2).2 ≠ 1)

set_option maxHeartbeats 2600000 in
def inversePairWeight (p : ℤ × ℤ) : ℝ := (p.1.natAbs : ℝ)⁻¹ * (p.2.natAbs : ℝ)⁻¹

set_option maxHeartbeats 2600000 in
theorem inversePair_integer_size {K : ℕ} (hK : 0 < K) {p : ℤ × ℤ}
    (hp : p ∈ (signedRange K) ×ˢ (signedRange K)) :
    (p.1 * p.2 - 1).natAbs ≤ 5 * K ^ 2 := by
  have hp' := mem_product.mp hp
  have ha := (mem_signedRange.mp hp'.1).2
  have hb := (mem_signedRange.mp hp'.2).2
  have h := Int.natAbs_sub_le (p.1 * p.2) 1
  rw [Int.natAbs_mul, Int.natAbs_one] at h
  have hm := Nat.mul_le_mul ha hb
  nlinarith

set_option maxHeartbeats 2600000 in
theorem nondegenerate_inverse_mean {K : ℕ} (hK : 0 < K) (S : Finset ℕ+)
    (hlo : ∀ q ∈ S, 2 ≤ (q : ℕ)) (hhi : ∀ q ∈ S, (q : ℕ) ≤ 2 * K) {U : ℝ}
    (hU : 0 ≤ U) (hdiv : ∀ j : ℕ, 0 < j → j ≤ 5 * K ^ 2 → (j.divisors.card : ℝ) ≤ U) :
    (∑ x ∈ nondegenerateIndices S, inversePairWeight (inversePair x.2)) ≤
      4 * U * (1 + Real.log K) ^ 2 := by
  let D := signedRange K
  let T := (D ×ˢ D).filter (fun p => p.1 * p.2 ≠ 1)
  have hmap (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ nondegenerateIndices S) : inversePair x.2 ∈ T := by
    have hx' := mem_filter.mp hx
    have hqS := (mem_sigma.mp hx'.1).1
    have hq2 := hlo x.1 hqS
    have hqK := hhi x.1 hqS
    letI : NeZero (x.1 : ℕ) := ⟨x.1.pos.ne'⟩
    have hn := inversePair_nonzero (by omega : 1 < (x.1 : ℕ)) x.2
    have hb := inversePair_abs_le x.2
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_, ?_⟩, hx'.2⟩
    · apply mem_signedRange.mpr
      exact ⟨Int.natAbs_pos.mpr hn.1, by omega⟩
    · apply mem_signedRange.mpr
      exact ⟨Int.natAbs_pos.mpr hn.2, by omega⟩
  have hcard (p : ℤ × ℤ) (hp : p ∈ T) :
      (((nondegenerateIndices S).filter (fun x => inversePair x.2 = p)).card : ℝ) ≤ U := by
    have hp' := mem_filter.mp hp
    have hs : (nondegenerateIndices S).filter (fun x => inversePair x.2 = p) ⊆ inverseFibre S p := by
      intro x hx
      have hh := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hh.1).1, hh.2⟩
    have hc := (card_le_card hs).trans (inverseFibre_card_le S p hp'.2)
    have hn : 0 < (p.1 * p.2 - 1).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hp'.2)
    exact (Nat.cast_le.mpr hc).trans (hdiv _ hn (inversePair_integer_size hK hp'.1))
  have hsum := fibre_sum_le (nondegenerateIndices S) T (fun x => inversePair x.2) inversePairWeight
    hmap (fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))) hcard
  have hT : (∑ p ∈ T, inversePairWeight p) ≤ ∑ p ∈ D ×ˢ D, inversePairWeight p := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have he : (∑ p ∈ D ×ˢ D, inversePairWeight p) = (∑ a ∈ D, (a.natAbs : ℝ)⁻¹) ^ 2 := by
    rw [sum_product, pow_two, sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    rfl
  have hr := signedRange_reciprocal_bound K
  have hs0 : 0 ≤ ∑ a ∈ D, (a.natAbs : ℝ)⁻¹ := sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hp := pow_le_pow_left₀ hs0 hr 2
  calc
    _ ≤ U * ∑ p ∈ T, inversePairWeight p := hsum
    _ ≤ U * ∑ p ∈ D ×ˢ D, inversePairWeight p := mul_le_mul_of_nonneg_left hT hU
    _ = U * (∑ a ∈ D, (a.natAbs : ℝ)⁻¹) ^ 2 := by rw [he]
    _ ≤ U * (2 * (1 + Real.log K)) ^ 2 := mul_le_mul_of_nonneg_left hp hU
    _ = _ := by ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.DegenerateMean
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
def degenerateIndices (S : Finset ℕ+) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  (inverseIndices S).filter (fun x => (inversePair x.2).1 * (inversePair x.2).2 = 1)

set_option maxHeartbeats 2600000 in
theorem degenerate_modulus_fibre_card_le (S : Finset ℕ+) (q : ℕ+) :
    ((degenerateIndices S).filter (fun x => x.1 = q)).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ => inversePair x.2)
    (t := ({(1, 1), (-1, -1)} : Finset (ℤ × ℤ))) ?_ ?_).trans ?_
  · intro x hx
    have h := (mem_filter.mp (mem_filter.mp hx).1).2
    rcases inversePair_product_one x.2 h with h | h <;> simp [h]
  · intro x hx y hy hxy
    obtain ⟨r, u⟩ := x
    obtain ⟨s, v⟩ := y
    have hr : r = q := (mem_filter.mp hx).2
    have hs : s = q := (mem_filter.mp hy).2
    subst r
    subst s
    have hu : u = v := inversePair_injective (q : ℕ) hxy
    subst v
    rfl
  · simp

set_option maxHeartbeats 2600000 in
theorem positive_modulus_reciprocal_le (S : Finset ℕ+) {K : ℕ}
    (hK : ∀ q ∈ S, (q : ℕ) ≤ K) :
    (∑ q ∈ S, ((q : ℕ) : ℝ)⁻¹) ≤ (harmonic K : ℝ) := by
  have hi : Function.Injective (fun q : ℕ+ => (q : ℕ)) := PNat.coe_injective
  have hs : S.image (fun q : ℕ+ => (q : ℕ)) ⊆ Icc 1 K := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨r.pos, hK r hr⟩
  have he := sum_image (f := fun q : ℕ => (q : ℝ)⁻¹) (g := fun q : ℕ+ => (q : ℕ))
    (s := S) (fun _ _ _ _ h => hi h)
  rw [← he]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hs
    (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
  apply h.trans_eq
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

set_option maxHeartbeats 2600000 in
theorem degenerate_inverse_mean {K : ℕ} (S : Finset ℕ+)
    (hK : ∀ q ∈ S, (q : ℕ) ≤ K) :
    (∑ x ∈ degenerateIndices S, (((x.1 : ℕ) : ℝ)⁻¹)) ≤ 2 * (1 + Real.log K) := by
  have hmap (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ degenerateIndices S) : x.1 ∈ S :=
    (mem_sigma.mp (mem_filter.mp hx).1).1
  have h := fibre_sum_le (C := 2) (degenerateIndices S) S (fun x => x.1)
    (fun q : ℕ+ => ((q : ℕ) : ℝ)⁻¹) hmap
    (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun q _ => by exact_mod_cast degenerate_modulus_fibre_card_le S q)
  exact h.trans ((mul_le_mul_of_nonneg_left (positive_modulus_reciprocal_le S hK) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by norm_num)))

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.DivisorMaximum
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

set_option maxHeartbeats 2600000 in
def divisorMaximum (K : ℕ) : ℕ := (Icc 1 K).sup (fun n => n.divisors.card)

set_option maxHeartbeats 2600000 in
theorem divisor_card_le_maximum {n K : ℕ} (hn : 0 < n) (hnK : n ≤ K) :
    n.divisors.card ≤ divisorMaximum K := by
  unfold divisorMaximum
  exact le_sup (f := fun n : ℕ => n.divisors.card) (mem_Icc.mpr ⟨hn, hnK⟩)

set_option maxHeartbeats 2600000 in
theorem divisorMaximum_le_small_power (K : ℕ) :
    (divisorMaximum K : ℝ) ≤ divisorConstant * (K : ℝ) ^ (2 * v) := by
  classical
  by_cases hK : K = 0
  · subst K
    simp only [divisorMaximum, Icc_eq_empty_of_lt (by omega : 0 < 1), sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    change (0 : ℝ) ≤ divisorConstant * (0 : ℝ) ^ (2 * v)
    unfold divisorConstant
    exact mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _)
  · have hne : (Icc 1 K).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hK⟩⟩
    obtain ⟨n, hn, he⟩ := sup_mem_of_nonempty (f := fun n : ℕ => n.divisors.card) hne
    have hn' := mem_Icc.mp hn
    rw [show divisorMaximum K = n.divisors.card from he.symm]
    exact (divisor_card_small_power hn'.1).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn'.2) (by have := v_pos; positivity))
        (Real.rpow_nonneg (by norm_num) _))

set_option maxHeartbeats 2600000 in
theorem divisorConstant_square_initial_budget :
    divisorConstant ^ (2 : ℕ) ≤ (2 / v) ^ ((2 : ℝ) ^ (1 / v + 1)) := by
  have hv : v ≤ 1 := by norm_num [v]
  have hv0 := v_pos
  have he : (divisorOrder : ℝ) = 1 / v := by unfold divisorOrder v; norm_num
  have hbase : (2 : ℝ) ≤ 2 / v := (le_div_iff₀ hv0).mpr (by linarith)
  have hpow : ((2 : ℝ) ^ divisorOrder) * 2 = (2 : ℝ) ^ (1 / v + 1) := by
    rw [← Real.rpow_natCast, he, Real.rpow_add (by norm_num), Real.rpow_one]
  unfold divisorConstant
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  rw [hpow]
  exact Real.rpow_le_rpow (by norm_num) hbase (Real.rpow_nonneg (by norm_num) _)

set_option maxHeartbeats 2600000 in
theorem initialConstant_covers_divisors :
    Real.exp (10 ^ 9) * (10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ) ≤ initialConstant := by
  exact mul_le_mul_of_nonneg_left divisorConstant_square_initial_budget (by have := v_pos; positivity)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.WeightedInverseMean
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 1200000 in
theorem weighted_inverse_mean {K : ℕ} (hK : 0 < K) (S : Finset ℕ+)
    (hlo : ∀ q ∈ S, 2 ≤ (q : ℕ)) (hhi : ∀ q ∈ S, (q : ℕ) ≤ K)
    (F G : (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) → ℝ)
    {gain M N : ℝ} (hgain : 0 ≤ gain) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hF : ∀ x ∈ inverseIndices S, 0 ≤ F x ∧ 0 ≤ G x)
    (hlen : ∀ x ∈ inverseIndices S, F x ≤ gain * M ∧ G x ≤ gain * N)
    (hrep : ∀ x ∈ inverseIndices S,
      F x ≤ gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ) ∧
      G x ≤ gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).2.natAbs : ℝ)) :
    (∑ x ∈ inverseIndices S, (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) * F x * G x) ≤
      gain ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let T : ℝ := divisorMaximum K
  let U : ℝ := divisorMaximum (5 * K ^ 2)
  let W := fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ =>
    (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) * F x * G x
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hdivq (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ inverseIndices S) :
      (((x.1 : ℕ).divisors.card : ℝ)) ≤ T := by
    dsimp only [T]
    exact_mod_cast divisor_card_le_maximum x.1.pos (hhi x.1 (mem_sigma.mp hx).1)
  have hbad (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ degenerateIndices S) :
      W x ≤ (gain ^ 2 * T * M * N) * (((x.1 : ℕ) : ℝ)⁻¹) := by
    have hx' := (mem_filter.mp hx).1
    have hq : (0 : ℝ) < (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hp := mul_le_mul (hlen x hx').1 (hlen x hx').2 (hF x hx').2 (mul_nonneg hgain hM)
    have hd := div_le_div_of_nonneg_right (hdivq x hx') hq.le
    have hprod := mul_le_mul hd hp (mul_nonneg (hF x hx').1 (hF x hx').2)
      (div_nonneg hT hq.le)
    dsimp only [W]
    convert hprod using 1 <;> simp only [div_eq_mul_inv, pow_two] <;> ring
  have hgood (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ nondegenerateIndices S) :
      W x ≤ (gain ^ 2 * T * (K : ℝ)) * inversePairWeight (inversePair x.2) := by
    have hx' := (mem_filter.mp hx).1
    have hqS := (mem_sigma.mp hx').1
    have hq0 : (0 : ℝ) < (x.1 : ℕ) := by exact_mod_cast x.1.pos
    have hqK : ((x.1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hhi x.1 hqS
    have hz := inversePair_nonzero (by have := hlo x.1 hqS; omega : 1 < (x.1 : ℕ)) x.2
    have ha : (0 : ℝ) < (inversePair x.2).1.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz.1
    have hb : (0 : ℝ) < (inversePair x.2).2.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hz.2
    have hp := mul_le_mul (hrep x hx').1 (hrep x hx').2 (hF x hx').2 (by positivity : 0 ≤ gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ))
    have hm := mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)))
    have he : (((x.1 : ℕ).divisors.card : ℝ) / ((x.1 : ℕ) : ℝ)) *
        ((gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ)) *
          (gain * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).2.natAbs : ℝ))) =
        gain ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (inversePair x.2) := by
      unfold inversePairWeight
      field_simp <;> ring
    rw [he] at hm
    have hm2 : gain ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (inversePair x.2) ≤
        (gain ^ 2 * T * (K : ℝ)) * inversePairWeight (inversePair x.2) := by
      apply mul_le_mul_of_nonneg_right _ (by unfold inversePairWeight; positivity)
      gcongr
      exact hdivq x hx'
    have hm1 : W x ≤ gain ^ 2 * (((x.1 : ℕ).divisors.card : ℝ)) * ((x.1 : ℕ) : ℝ) * inversePairWeight (inversePair x.2) := by
      simpa only [W, mul_assoc] using hm
    exact hm1.trans hm2
  have hb := degenerate_inverse_mean S hhi
  have hg := nondegenerate_inverse_mean hK S hlo (fun q hq => (hhi q hq).trans (by omega)) hU
    (fun j hj hjK => by dsimp only [U]; exact_mod_cast divisor_card_le_maximum hj hjK)
  have hs : (∑ x ∈ inverseIndices S, W x) =
      (∑ x ∈ degenerateIndices S, W x) + ∑ x ∈ nondegenerateIndices S, W x := by
    exact (sum_filter_add_sum_filter_not _ (fun x => (inversePair x.2).1 * (inversePair x.2).2 = 1) W).symm
  rw [hs]
  calc
    _ ≤ (gain ^ 2 * T * M * N) * (∑ x ∈ degenerateIndices S, (((x.1 : ℕ) : ℝ)⁻¹)) +
        (gain ^ 2 * T * K) * (∑ x ∈ nondegenerateIndices S, inversePairWeight (inversePair x.2)) := by
      rw [mul_sum, mul_sum]
      exact add_le_add (sum_le_sum hbad) (sum_le_sum hgood)
    _ ≤ (gain ^ 2 * T * M * N) * (2 * (1 + Real.log K)) +
        (gain ^ 2 * T * K) * (4 * U * (1 + Real.log K) ^ 2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hb (by positivity)
      · exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by dsimp only [T, U]; ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InitialAbsorption
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
theorem divisorConstant_pos : 0 < divisorConstant := by
  unfold divisorConstant
  positivity

set_option maxHeartbeats 2600000 in
theorem one_le_divisorConstant : 1 ≤ divisorConstant := by
  unfold divisorConstant
  exact Real.one_le_rpow (by norm_num) (by positivity)

set_option maxHeartbeats 2600000 in
theorem one_add_log_le_small_power {K : ℝ} (hK : 1 ≤ K) :
    1 + Real.log K ≤ K ^ v / v := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hv := v_pos
  have hv1 : v ≤ 1 := by norm_num [v]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK0 v)
  rw [Real.log_rpow hK0] at h
  apply (le_div_iff₀ hv).mpr
  nlinarith

set_option maxHeartbeats 2600000 in
theorem divisor_maximum_product_le {K : ℕ} (hK : 1 ≤ K) :
    (divisorMaximum K : ℝ) * (divisorMaximum (5 * K ^ 2) : ℝ) ≤
      5 * divisorConstant ^ (2 : ℕ) * (K : ℝ) ^ (6 * v) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hC := divisorConstant_pos
  have hD1 := divisorMaximum_le_small_power K
  have hD2 := divisorMaximum_le_small_power (5 * K ^ 2)
  have h5 : (5 : ℝ) ^ (2 * v) ≤ 5 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
        (by norm_num [v] : 2 * v ≤ 1)
  have hsq : ((K : ℝ) ^ (2 : ℕ)) ^ (2 * v) = (K : ℝ) ^ (4 * v) := by
    rw [← Real.rpow_natCast_mul hK0.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have harg : (((5 * K ^ 2 : ℕ) : ℝ)) ^ (2 * v) ≤ 5 * (K : ℝ) ^ (4 * v) := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg (K : ℝ)), hsq]
    exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hK0.le _)
  have hD2' : (divisorMaximum (5 * K ^ 2) : ℝ) ≤ 5 * divisorConstant * (K : ℝ) ^ (4 * v) := by
    apply hD2.trans
    have h := mul_le_mul_of_nonneg_left harg hC.le
    nlinarith only [h]
  calc
    _ ≤ (divisorConstant * (K : ℝ) ^ (2 * v)) *
        (5 * divisorConstant * (K : ℝ) ^ (4 * v)) :=
      mul_le_mul hD1 hD2' (Nat.cast_nonneg _) (by positivity)
    _ = 5 * divisorConstant ^ (2 : ℕ) * ((K : ℝ) ^ (2 * v) * (K : ℝ) ^ (4 * v)) := by ring
    _ = _ := by rw [← Real.rpow_add hK0, show 2 * v + 4 * v = 6 * v by ring]

set_option maxHeartbeats 2600000 in
theorem small_power_of_box_scale {Z : ℝ} (hZ : 1 ≤ Z) {K : ℕ} (hK : 1 ≤ K)
    (hKZ : (K : ℝ) ≤ 2000000 * Z) :
    (K : ℝ) ^ (8 * v) ≤ 2000000 * Z ^ epsilon := by
  have hv := v_pos
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hconst : (2000000 : ℝ) ^ (8 * v) ≤ 2000000 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2000000)
        (by norm_num [v] : 8 * v ≤ 1)
  calc
    _ ≤ (2000000 * Z) ^ (8 * v) := Real.rpow_le_rpow (Nat.cast_nonneg _) hKZ (by positivity)
    _ = (2000000 : ℝ) ^ (8 * v) * Z ^ (8 * v) := Real.mul_rpow (by norm_num) hZ0
    _ ≤ 2000000 * Z ^ epsilon := mul_le_mul hconst
      (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num [v, epsilon, d]))
      (Real.rpow_nonneg hZ0 _) (by norm_num)

set_option maxHeartbeats 2600000 in
theorem divisor_logarithmic_initial_absorption {Z : ℝ} (hZ : 1 ≤ Z) {K : ℕ}
    (hK : 1 ≤ K) (hKZ : (K : ℝ) ≤ 2000000 * Z) :
    (10 : ℝ) ^ (40 : ℕ) * (divisorMaximum K : ℝ) * (divisorMaximum (5 * K ^ 2) : ℝ) *
        (1 + Real.log K) ^ (2 : ℕ) ≤ (initialConstant / 1000) * Z ^ epsilon := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hv := v_pos
  have hC := divisorConstant_pos
  have hlog0 : 0 ≤ 1 + Real.log (K : ℝ) := by linarith [Real.log_nonneg hK1]
  have hlogsq : (1 + Real.log (K : ℝ)) ^ (2 : ℕ) ≤ (K : ℝ) ^ (2 * v) / v ^ (2 : ℕ) := by
    have hs := pow_le_pow_left₀ hlog0 (one_add_log_le_small_power hK1) 2
    rw [div_pow, ← Real.rpow_mul_natCast hK0.le] at hs
    norm_num only [Nat.cast_ofNat] at hs
    simpa only [show v * 2 = 2 * v by ring] using hs
  have hp := divisor_maximum_product_le hK
  have hZpow : 0 ≤ Z ^ epsilon := Real.rpow_nonneg (zero_le_one.trans hZ) _
  have hrough : (10 : ℝ) ^ (40 : ℕ) * (divisorMaximum K : ℝ) *
      (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ (2 : ℕ) ≤
        ((10 : ℝ) ^ (47 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) * Z ^ epsilon := by
    calc
      _ ≤ (10 : ℝ) ^ (40 : ℕ) * (5 * divisorConstant ^ (2 : ℕ) * (K : ℝ) ^ (6 * v)) *
          ((K : ℝ) ^ (2 * v) / v ^ (2 : ℕ)) := by
        have hm := mul_le_mul hp hlogsq (sq_nonneg (1 + Real.log (K : ℝ))) (by positivity)
        have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10 ^ (40 : ℕ))
        nlinarith only [hh]
      _ = (5 * (10 : ℝ) ^ (40 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) *
          (K : ℝ) ^ (8 * v) := by
        rw [show (10 : ℝ) ^ (40 : ℕ) * (5 * divisorConstant ^ (2 : ℕ) * (K : ℝ) ^ (6 * v)) *
            ((K : ℝ) ^ (2 * v) / v ^ (2 : ℕ)) =
          (5 * (10 : ℝ) ^ (40 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) *
            ((K : ℝ) ^ (6 * v) * (K : ℝ) ^ (2 * v)) by ring]
        rw [← Real.rpow_add hK0, show 6 * v + 2 * v = 8 * v by ring]
      _ ≤ (5 * (10 : ℝ) ^ (40 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) *
          (2000000 * Z ^ epsilon) :=
        mul_le_mul_of_nonneg_left (small_power_of_box_scale hZ hK hKZ) (by positivity)
      _ = _ := by ring
  have hcoef : (10 : ℝ) ^ (50 : ℕ) / v ^ (2 : ℕ) ≤ (10 ^ 8 / v) ^ (20 : ℕ) := by norm_num [v]
  have he : 1 ≤ Real.exp (10 ^ 9 : ℝ) := Real.one_le_exp (by positivity)
  have hpaid : 1000 * (((10 : ℝ) ^ (47 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ)) ≤
      initialConstant := by
    calc
      _ = ((10 : ℝ) ^ (50 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) := by ring
      _ ≤ (10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ ≤ Real.exp (10 ^ 9) * (10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) he) (sq_nonneg _)
      _ ≤ initialConstant := initialConstant_covers_divisors
  have hc : ((10 : ℝ) ^ (47 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) ≤ initialConstant / 1000 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr (by nlinarith only [hpaid])
  exact hrough.trans (mul_le_mul_of_nonneg_right hc hZpow)

set_option maxHeartbeats 2600000 in
theorem exp_initial_le_initialConstant : Real.exp (10 ^ 9 : ℝ) ≤ initialConstant := by
  have hB : 1 ≤ (10 ^ 8 / v) ^ (20 : ℕ) := one_le_pow₀ (by norm_num [v])
  have hC : 1 ≤ divisorConstant ^ (2 : ℕ) := one_le_pow₀ one_le_divisorConstant
  calc
    _ ≤ Real.exp (10 ^ 9 : ℝ) * ((10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ)) :=
      le_mul_of_one_le_right (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hB hC)
    _ = _ := by ring
    _ ≤ initialConstant := initialConstant_covers_divisors

set_option maxHeartbeats 2600000 in
theorem regular_initial_absorption :
    64 * (10 : ℝ) ^ (15 : ℕ) * Real.exp 301200 / epsilon ≤ initialConstant / 2 := by
  have heps := epsilon_pos
  have hp : 0 < 128 * (10 : ℝ) ^ (15 : ℕ) / epsilon := by positivity
  have hnum : 128 * (10 : ℝ) ^ (15 : ℕ) / epsilon ≤ (10 : ℝ) ^ (34 : ℕ) := by
    norm_num [epsilon, d]
  have hsmall : 128 * (10 : ℝ) ^ (15 : ℕ) / epsilon ≤ Real.exp 1000 := by
    apply (Real.log_le_log_iff hp (Real.exp_pos 1000)).mp
    rw [Real.log_exp]
    calc
      _ ≤ Real.log ((10 : ℝ) ^ (34 : ℕ)) := Real.log_le_log hp hnum
      _ = 34 * Real.log 10 := by rw [Real.log_pow]; norm_num
      _ ≤ 1000 := by linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 10)]
  have hpaid : 2 * (64 * (10 : ℝ) ^ (15 : ℕ) * Real.exp 301200 / epsilon) ≤ initialConstant := by
    calc
      _ = (128 * (10 : ℝ) ^ (15 : ℕ) / epsilon) * Real.exp 301200 := by ring
      _ ≤ Real.exp 1000 * Real.exp 301200 := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
      _ = Real.exp 302200 := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (10 ^ 9) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ initialConstant := exp_initial_le_initialConstant
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by nlinarith only [hpaid])

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InitialArithmetic
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
def initialModulus (P Y : ℝ) : ℕ := ⌈1000000*(P*Y)⌉₊

set_option maxHeartbeats 2600000 in
lemma initialModulus_pos {P Y : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) : 0 < initialModulus P Y := by
  apply Nat.ceil_pos.mpr
  positivity

set_option maxHeartbeats 2600000 in
lemma initialModulus_bound {P Y : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    (initialModulus P Y : ℝ)≤2000000*(P*Y) := by
  have hPY : 1≤P*Y := one_le_mul_of_one_le_of_one_le hP hY
  have hh := Nat.ceil_lt_add_one (by positivity : (0 : ℝ)≤1000000*(P*Y))
  dsimp [initialModulus]
  linarith

set_option maxHeartbeats 2600000 in
lemma initial_rectangle_size_bound {P Y : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) {M : ℕ}
    (hM : (M : ℝ)≤2*P) :
    (M : ℝ)*M+initialModulus P Y≤2000000*P*(P+Y) := by
  have hh := initialModulus_bound hP hY
  have hs := mul_self_le_mul_self (Nat.cast_nonneg M) hM
  nlinarith [sq_nonneg P]

set_option maxHeartbeats 2600000 in
lemma initial_power_compare {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    (P*Y)^epsilon≤(2*L*P*Y)^epsilon := by
  apply Real.rpow_le_rpow (by positivity) _ epsilon_pos.le
  have hLP : 1≤L*P := one_le_mul_of_one_le_of_one_le hL hP
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (by positivity : 0≤P*Y)]

set_option maxHeartbeats 2600000 in
lemma initial_logarithm_le_power {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    1+Real.log (2*Y)≤(2*L*P*Y)^epsilon/epsilon := by
  have he := epsilon_pos
  have he1 : epsilon≤1 := by norm_num [epsilon,d]
  have hY0 : 0<2*Y := by positivity
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY0 epsilon)
  rw [Real.log_rpow hY0] at hh
  have hfirst : 1+Real.log (2*Y)≤(2*Y)^epsilon/epsilon := by
    apply (le_div_iff₀ he).mpr
    nlinarith
  apply hfirst.trans
  apply div_le_div_of_nonneg_right _ he.le
  apply Real.rpow_le_rpow (by positivity) _ he.le
  have hLP : 1≤L*P := one_le_mul_of_one_le_of_one_le hL hP
  nlinarith

set_option maxHeartbeats 2600000 in
theorem initial_rectangle_budget_absorption {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {M : ℕ} (hM : (M : ℝ)≤2*P) :
    (10 : ℝ)^15*(4*(divisorMaximum (initialModulus P Y) : ℝ)*
      (divisorMaximum (5*(initialModulus P Y)^2) : ℝ)*
      ((M : ℝ)*M+initialModulus P Y)*(1+Real.log (initialModulus P Y))^2) ≤
      (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
  let K := initialModulus P Y
  let Q := (divisorMaximum K : ℝ)*(divisorMaximum (5*K^2) : ℝ)*(1+Real.log K)^2
  have hK : 0<K := initialModulus_pos hP hY
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hPY : 1≤P*Y := one_le_mul_of_one_le_of_one_le hP hY
  have hC := initialConstant_pos
  have hshape := initial_rectangle_size_bound hP hY hM
  have hpaid : (10 : ℝ)^40*Q≤(initialConstant/1000)*(P*Y)^epsilon := by
    convert divisor_logarithmic_initial_absorption hPY hK (initialModulus_bound hP hY) using 1 <;>
      dsimp [Q,K] <;> ring
  calc
    _ = (4*(10 : ℝ)^15)*Q*((M : ℝ)*M+K) := by dsimp [Q,K]; ring
    _ ≤ (4*(10 : ℝ)^15)*Q*(2000000*P*(P+Y)) := by gcongr
    _ ≤ ((10 : ℝ)^40*Q)*P*(P+Y) := by
      have he : 4*(10 : ℝ)^15*2000000≤10^40 := by norm_num
      have hh := mul_le_mul_of_nonneg_right he (by positivity : 0≤Q*P*(P+Y))
      convert hh using 1 <;> ring
    _ ≤ ((initialConstant/1000)*(P*Y)^epsilon)*P*(P+Y) := by gcongr
    _ ≤ (initialConstant/32)*(2*L*P*Y)^epsilon*P*(P+Y) := by
      have hc : initialConstant/1000 ≤ initialConstant/32 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hc (initial_power_compare hL hP hY)
          (Real.rpow_nonneg (by positivity) _) (by positivity)) (by positivity)) (by positivity)

set_option maxHeartbeats 2600000 in
theorem initial_ordinary_budget_absorption {L P Y A : ℝ}
    (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y) (hA : 0≤A) (hAm : A≤2*P) :
    16*(1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*A) ≤
      (initialConstant/2)*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  have he := epsilon_pos
  have hC := initialConstant_pos
  have hR : 0≤(2*L*P*Y)^epsilon := by positivity
  have hcoe : 32*(10 : ℝ)^15*Real.exp 301200/epsilon ≤ initialConstant/2 := by
    apply le_trans _ regular_initial_absorption
    apply div_le_div_of_nonneg_right _ he.le
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*((2*L*P*Y)^epsilon/epsilon)*(L+P)*(2*P)) := by
      gcongr
      exact initial_logarithm_le_power hL hP hY
    _ = (32*(10 : ℝ)^15*Real.exp 301200/epsilon)*(2*L*P*Y)^epsilon*P*(L+P) := by ring
    _ ≤ (initialConstant/2)*(2*L*P*Y)^epsilon*P*(L+P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoe hR) (by positivity)) (by positivity)
    _ ≤ (initialConstant/2)*(2*L*P*Y)^epsilon*P*(L+P+Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RectangleFourier
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset Kloosterman

set_option maxHeartbeats 2600000 in
def twistedIntervalFourier {q : ℕ} [NeZero q] (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod q) : ℂ :=
  ∑ j ∈ range M, logPhase t ((A : ℝ) + j) *
    ZMod.stdAddChar (u * ((A : ZMod q) + (j : ZMod q)))

set_option maxHeartbeats 2600000 in
theorem twistedIntervalFourier_length {q : ℕ} [NeZero q] (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod q) :
    ‖twistedIntervalFourier A M t u‖ ≤ M := by
  unfold twistedIntervalFourier
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, logPhase_norm, stdAddChar_norm, one_mul, sum_const,
    card_range, nsmul_eq_mul, mul_one]
  exact le_rfl

set_option maxHeartbeats 2600000 in
theorem twistedIntervalFourier_signed {q : ℕ} [NeZero q] {A : ℤ} (hA : 0 < A)
    (M : ℕ) (t : ℝ) (u : ZMod q) (hu : u ≠ 0)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ)) :
    ‖twistedIntervalFourier A M t u‖ ≤
      (1 + |t| * Real.log 2) * min (M : ℝ) ((q : ℝ) / (u.valMinAbs.natAbs : ℝ)) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  let C := min (M : ℝ) ((q : ℝ) / (u.valMinAbs.natAbs : ℝ))
  have hC : 0 ≤ C := le_min (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hp (k : ℕ) (hk : k ≤ M) :
      ‖∑ j ∈ range k, ZMod.stdAddChar (u * ((A : ZMod q) + (j : ZMod q)))‖ ≤ C := by
    exact (signedRepresentative_fourier_min A k u hu).trans
      (min_le_min (by exact_mod_cast hk) le_rfl)
  have h := norm_sum_range_logPhase_smul_le
    (fun j => ZMod.stdAddChar (u * ((A : ZMod q) + (j : ZMod q)))) t hA0 M hM hC hp
  simpa only [twistedIntervalFourier, smul_eq_mul, C] using h

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RectangleMean
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

open scoped Classical

set_option maxHeartbeats 2600000 in
def positiveTwistedColumn (q : ℕ+) (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod (q : ℕ)) : ℂ := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  exact twistedIntervalFourier A M t u

set_option maxHeartbeats 2600000 in
def positiveTwistedRectangle (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) : ℂ :=
  ∑ u ∈ modulusUnits q,
    positiveTwistedColumn q A M t (u : ZMod (q : ℕ)) *
      positiveTwistedColumn q B N t (↑u⁻¹ : ZMod (q : ℕ))

set_option maxHeartbeats 2600000 in
def twistFactor (t : ℝ) : ℝ := 1 + |t| * Real.log 2

set_option maxHeartbeats 2600000 in
theorem twistFactor_ge_one (t : ℝ) : 1 ≤ twistFactor t := by
  have h : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold twistFactor
  linarith [mul_nonneg (abs_nonneg t) h]

set_option maxHeartbeats 2600000 in
theorem positive_column_length (q : ℕ+) (A : ℤ) (M : ℕ) (t : ℝ) (u : ZMod (q : ℕ)) :
    ‖positiveTwistedColumn q A M t u‖ ≤ M := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  exact twistedIntervalFourier_length A M t u

set_option maxHeartbeats 2600000 in
theorem positive_column_signed {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {A : ℤ} (hA : 0 < A)
    (M : ℕ) (t : ℝ) (u : (ZMod (q : ℕ))ˣ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ)) :
    ‖positiveTwistedColumn q A M t (u : ZMod (q : ℕ))‖ ≤
      twistFactor t * ((q : ℕ) : ℝ) / (((u : ZMod (q : ℕ)).valMinAbs.natAbs) : ℝ) := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  letI : Fact (1 < (q : ℕ)) := ⟨by omega⟩
  have ht : 0 ≤ twistFactor t := zero_le_one.trans (twistFactor_ge_one t)
  have h := twistedIntervalFourier_signed hA M t (u : ZMod (q : ℕ)) (Units.ne_zero u) hM
  exact h.trans (by
    change twistFactor t * min _ _ ≤ _
    have hm := mul_le_mul_of_nonneg_left (min_le_right (M : ℝ)
      (((q : ℕ) : ℝ) / (((u : ZMod (q : ℕ)).valMinAbs.natAbs) : ℝ))) ht
    simpa only [mul_div_assoc] using hm)

set_option maxHeartbeats 2600000 in
theorem twisted_rectangle_modulus_mean {K : ℕ} (hK : 0 < K) (S : Finset ℕ+)
    (hlo : ∀ q ∈ S, 2 ≤ (q : ℕ)) (hhi : ∀ q ∈ S, (q : ℕ) ≤ K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ S, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖positiveTwistedRectangle q A B M N t‖) ≤
      (twistFactor t) ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let F := fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ => ‖positiveTwistedColumn x.1 A M t x.2‖
  let G := fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ => ‖positiveTwistedColumn x.1 B N t (↑x.2⁻¹ : ZMod (x.1 : ℕ))‖
  have hgain := zero_le_one.trans (twistFactor_ge_one t)
  have hlength (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ inverseIndices S) :
      F x ≤ twistFactor t * M ∧ G x ≤ twistFactor t * N := by
    constructor
    · exact (positive_column_length x.1 A M t x.2).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (twistFactor_ge_one t))
    · exact (positive_column_length x.1 B N t _).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (twistFactor_ge_one t))
  have hrep (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ inverseIndices S) :
      F x ≤ twistFactor t * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).1.natAbs : ℝ) ∧
      G x ≤ twistFactor t * ((x.1 : ℕ) : ℝ) / ((inversePair x.2).2.natAbs : ℝ) := by
    have hq := hlo x.1 (mem_sigma.mp hx).1
    exact ⟨positive_column_signed hq hA M t x.2 hM, positive_column_signed hq hB N t x.2⁻¹ hN⟩
  have h := weighted_inverse_mean hK S hlo hhi F G hgain (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (fun _ _ => ⟨norm_nonneg _, norm_nonneg _⟩) hlength hrep
  apply le_trans _ h
  unfold inverseIndices
  rw [sum_sigma]
  apply sum_le_sum
  intro q hq
  simp only [F, G, mul_assoc]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold positiveTwistedRectangle
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u hu
  simp only [norm_mul, F, G]
  exact le_rfl

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RectangleGlobal
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset SpectralProbe

open scoped Classical

set_option maxHeartbeats 2600000 in
theorem modulus_one_rectangle_bound (A B : ℤ) (M N : ℕ) (t : ℝ) :
    ‖positiveTwistedRectangle (1 : ℕ+) A B M N t‖ ≤ (M : ℝ) * N := by
  have hc : (modulusUnits (1 : ℕ+)).card = 1 := by
    unfold modulusUnits
    simp only [card_univ, PNat.one_coe]
    exact @Fintype.card_unique ((ZMod 1)ˣ) (uniqueOfSubsingleton (1 : (ZMod 1)ˣ)) _
  unfold positiveTwistedRectangle
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _u ∈ modulusUnits (1 : ℕ+), (M : ℝ) * N := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul]
      exact mul_le_mul (positive_column_length _ A M t _) (positive_column_length _ B N t _)
        (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hc, Nat.cast_one, one_mul]

set_option maxHeartbeats 2600000 in
theorem complete_twisted_rectangle_mean {K : ℕ} (hK : 0 < K)
    {A B : ℤ} (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ positiveLevelRange K, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖positiveTwistedRectangle q A B M N t‖) ≤
      (M : ℝ) * N + (twistFactor t) ^ 2 * (divisorMaximum K : ℝ) *
        (2 * M * N * (1 + Real.log K) +
          4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2) := by
  let S := (positiveLevelRange K).erase (1 : ℕ+)
  have h1 : (1 : ℕ+) ∈ positiveLevelRange K := (mem_positiveLevelRange _ _).mpr hK
  have hlo (q : ℕ+) (hq : q ∈ S) : 2 ≤ (q : ℕ) := by
    have hh := mem_erase.mp hq
    have hn := q.pos
    have hne : (q : ℕ) ≠ 1 := by
      intro he
      exact hh.1 (PNat.coe_injective he)
    omega
  have hhi (q : ℕ+) (hq : q ∈ S) : (q : ℕ) ≤ K :=
    (mem_positiveLevelRange _ _).mp (mem_erase.mp hq).2
  have h := twisted_rectangle_modulus_mean hK S hlo hhi hA hB M N t hM hN
  have he := sum_erase_add (positiveLevelRange K)
    (fun q => (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) * ‖positiveTwistedRectangle q A B M N t‖) h1
  rw [← he]
  have hfirst : ((((1 : ℕ+) : ℕ).divisors.card : ℝ) / (((1 : ℕ+) : ℕ) : ℝ)) = 1 := by simp
  rw [hfirst, one_mul]
  linarith [modulus_one_rectangle_bound A B M N t]

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RectangleBudget
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
def rectangleBudget (K M N : ℕ) : ℝ :=
  (M : ℝ) * N + (divisorMaximum K : ℝ) *
    (2 * M * N * (1 + Real.log K) +
      4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2)

set_option maxHeartbeats 2600000 in
theorem rectangleBudget_nonneg {K : ℕ} (hK : 0 < K) (M N : ℕ) :
    0 ≤ rectangleBudget K M N := by
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  unfold rectangleBudget
  positivity

set_option maxHeartbeats 2600000 in
theorem divisorMaximum_ge_one {K : ℕ} (hK : 0 < K) : 1 ≤ (divisorMaximum K : ℝ) := by
  have h := divisor_card_le_maximum (by norm_num : 0 < (1 : ℕ)) hK
  simpa using (Nat.cast_le.mpr h : ((Nat.divisors 1).card : ℝ) ≤ (divisorMaximum K : ℝ))

set_option maxHeartbeats 2600000 in
theorem rectangleBudget_bound {K : ℕ} (hK : 0 < K) (M N : ℕ) :
    rectangleBudget K M N ≤ 4 * (divisorMaximum K : ℝ) * (divisorMaximum (5 * K ^ 2) : ℝ) *
      ((M : ℝ) * N + K) * (1 + Real.log K) ^ 2 := by
  let T : ℝ := divisorMaximum K
  let U : ℝ := divisorMaximum (5 * K ^ 2)
  let H : ℝ := 1 + Real.log K
  let m : ℝ := (M : ℝ) * N
  let X : ℝ := T * U * H ^ 2
  have hT : 1 ≤ T := divisorMaximum_ge_one hK
  have hU : 1 ≤ U := divisorMaximum_ge_one (by positivity)
  have hH : 1 ≤ H := by
    have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
    dsimp only [H]
    linarith
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hX : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hT hU) hH2
  have hHU : H ≤ U * H ^ 2 := by
    have h1 : H ≤ H ^ 2 := by nlinarith [hH]
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) hU)
  have hfirst : m ≤ X * m := le_mul_of_one_le_left hm hX
  have hsecond : 2 * T * m * H ≤ 2 * X * m := by
    have h := mul_le_mul_of_nonneg_left hHU (by positivity : 0 ≤ 2 * T * m)
    convert h using 1 <;> dsimp only [X] <;> ring
  calc
    _ = m + 2 * T * m * H + 4 * X * K := by dsimp only [rectangleBudget, T, U, H, m, X]; ring
    _ ≤ X * m + 2 * X * m + 4 * X * K := by linarith
    _ ≤ 4 * X * (m + K) := by nlinarith [mul_nonneg (zero_le_one.trans hX) hm]
    _ = _ := by dsimp only [T, U, H, m, X]; ring

set_option maxHeartbeats 2600000 in
theorem twistFactor_half_le (t : ℝ) : twistFactor (-(t / 2)) ≤ 1 + |t| := by
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold twistFactor
  rw [abs_neg, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg t]

set_option maxHeartbeats 2600000 in
theorem complete_rectangle_frequency_bound {K : ℕ} (hK : 0 < K) {A B : ℤ}
    (hA : 0 < A) (hB : 0 < B) (M N : ℕ) (t : ℝ)
    (hM : (A : ℝ) + ((M - 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ))
    (hN : (B : ℝ) + ((N - 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ)) :
    (∑ q ∈ SpectralProbe.positiveLevelRange K, (((q : ℕ).divisors.card : ℝ) / ((q : ℕ) : ℝ)) *
      ‖positiveTwistedRectangle q A B M N (-(t / 2))‖) ≤
      (1 + |t|) ^ 2 * rectangleBudget K M N := by
  have h := complete_twisted_rectangle_mean hK hA hB M N (-(t / 2)) hM hN
  have ht : 0 ≤ twistFactor (-(t / 2)) := zero_le_one.trans (twistFactor_ge_one _)
  have hp := pow_le_pow_left₀ ht (twistFactor_half_le t) 2
  have hpoly : 1 ≤ (1 + |t|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg t])
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  apply h.trans
  unfold rectangleBudget
  have hm := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (M : ℝ) * N)
  have hb := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (divisorMaximum K : ℝ) *
      (2 * M * N * (1 + Real.log K) + 4 * K * (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ 2))
  nlinarith

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.TestSeparation
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset

set_option maxHeartbeats 2600000 in
def testMellinCenter (Y : ℝ) (q : ℕ+) : ℝ :=
  Real.log (4 * Real.pi) - Real.log (q : ℝ) + Real.log (1000 * Y)

set_option maxHeartbeats 2600000 in
theorem test_log_identity {Y n m : ℝ} (hY : 0 < Y) (hn : 0 < n) (hm : 0 < m) (q : ℕ+) :
    Real.log (4 * Real.pi * Real.sqrt (n * m) / (q : ℝ)) + Real.log (1000 * Y) =
      testMellinCenter Y q + (Real.log n + Real.log m) / 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  rw [Real.log_div (by positivity) hq.ne', Real.log_mul (by positivity)
    (Real.sqrt_pos.mpr (mul_pos hn hm)).ne', Real.log_sqrt (mul_pos hn hm).le,
    Real.log_mul hn.ne' hm.ne']
  unfold testMellinCenter
  ring

set_option maxHeartbeats 2600000 in
theorem star_logPhase (t x : ℝ) : star (logPhase t x) = logPhase (-t) x := by
  unfold logPhase unitPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem phi_fourier_separation {Y n m : ℝ} (hY : 0 < Y) (hn : 0 < n) (hm : 0 < m) (q : ℕ+) :
    (Tests.phi Y (4 * Real.pi * Real.sqrt (n * m) / (q : ℝ)) : ℂ) =
      ∫ t : ℝ, Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
        logPhase (t / 2) n * logPhase (t / 2) m := by
  have hx : 0 < 4 * Real.pi * Real.sqrt (n * m) / (q : ℝ) := by
    have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
    positivity
  rw [Tests.phi, if_pos hx]
  change Tests.densityComplex _ = _
  rw [test_log_identity hY hn hm, ← Tests.densityFourierDensity_inversion]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have he : Complex.exp (Complex.I * (t : ℂ) *
      ((testMellinCenter Y q + (Real.log n + Real.log m) / 2 : ℝ) : ℂ)) =
      unitPhase (t * testMellinCenter Y q) * logPhase (t / 2) n * logPhase (t / 2) m := by
    unfold logPhase unitPhase
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change Tests.densityFourierDensity t * Complex.exp (Complex.I * (t : ℂ) *
      ((testMellinCenter Y q + (Real.log n + Real.log m) / 2 : ℝ) : ℂ)) =
    Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      logPhase (t / 2) n * logPhase (t / 2) m
  rw [he]
  ring

set_option maxHeartbeats 2600000 in
theorem phi_fourier_integrable (Y : ℝ) (q : ℕ+) (n m : ℝ) :
    Integrable (fun t : ℝ => Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      logPhase (t / 2) n * logPhase (t / 2) m) := by
  have hc : Continuous (fun t : ℝ => Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q) *
      logPhase (t / 2) n * logPhase (t / 2) m) := by
    have hd := Tests.densityFourierDensity_continuous
    unfold logPhase unitPhase
    fun_prop
  apply Tests.densityFourierDensity_integrable.norm.mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  simp only [norm_mul, unitPhase_norm, logPhase_norm, mul_one]
  exact le_refl _

set_option maxHeartbeats 2600000 in
theorem positiveTwistedRectangle_eq_sum (q : ℕ+) (A B : ℤ) (M N : ℕ) (t : ℝ) :
    positiveTwistedRectangle q A B M N t =
      ∑ j ∈ range M, ∑ k ∈ range N,
        logPhase t ((A : ℝ) + j) * logPhase t ((B : ℝ) + k) *
          (by
            letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
            exact Kloosterman.sum (q : ℕ)
              ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ)))
              ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ)))) := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  unfold positiveTwistedRectangle positiveTwistedColumn twistedIntervalFourier modulusUnits Kloosterman.sum
  simp only [sum_mul, mul_sum, AddChar.map_add_eq_mul]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro u hu
  rw [mul_comm (u : ZMod (q : ℕ)) ((A : ZMod (q : ℕ)) + (j : ZMod (q : ℕ))),
    mul_comm (↑u⁻¹ : ZMod (q : ℕ)) ((B : ZMod (q : ℕ)) + (k : ZMod (q : ℕ)))]
  ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.LevelMellinIdentity
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter BesselTransform

open SpectralProbe Tests

open scoped Topology ComplexConjugate

set_option maxHeartbeats 2600000 in
def levelMellinPhase (Y L c s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) * (Real.log (4 * Real.pi * Y / (c * L)) : ℂ))

set_option maxHeartbeats 2600000 in
theorem levelMellinPhase_norm (Y L c s : ℝ) : ‖levelMellinPhase Y L c s‖ = 1 := by
  simp [levelMellinPhase, Complex.norm_exp, Complex.mul_re]

set_option maxHeartbeats 2600000 in
lemma geometric_level_log_identity {Y L l c n m : ℝ} (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) :
    Real.log (l / L) = Real.log (4 * Real.pi * Y / (c * L)) +
      (Real.log n + Real.log m) / 2 -
        Real.log (Y * (4 * Real.pi * Real.sqrt (n * m) / (l * c))) := by
  rw [Real.log_div hl.ne' hL.ne', Real.log_div (by positivity : 4 * Real.pi * Y ≠ 0) (mul_pos hc hL).ne',
    Real.log_mul (by positivity : 4 * Real.pi ≠ 0) hY.ne', Real.log_mul hc.ne' hL.ne',
    Real.log_mul hY.ne' (by positivity : 4 * Real.pi * Real.sqrt (n * m) / (l * c) ≠ 0),
    Real.log_div (by positivity : 4 * Real.pi * Real.sqrt (n * m) ≠ 0) (mul_pos hl hc).ne',
    Real.log_mul (by positivity : 4 * Real.pi ≠ 0) (Real.sqrt_pos.mpr (mul_pos hn hm)).ne',
    Real.log_mul hl.ne' hc.ne', Real.log_sqrt (mul_pos hn hm).le, Real.log_mul hn.ne' hm.ne']
  ring

set_option maxHeartbeats 2600000 in
theorem geometric_level_mellin_phase {Y L l c n m : ℝ} (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l)
    (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) (s : ℝ) :
    Complex.exp (Complex.I * (s : ℂ) * (Real.log (l / L) : ℂ)) =
      levelMellinPhase Y L c s *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log n : ℂ)) *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log m : ℂ)) *
        logMellinPhase s (Real.log Y) (Real.log (4 * Real.pi * Real.sqrt (n * m) / (l * c))) := by
  have hx : 0 < 4 * Real.pi * Real.sqrt (n * m) / (l * c) := by positivity
  rw [geometric_level_log_identity hY hL hl hc hn hm, Real.log_mul hY.ne' hx.ne']
  unfold levelMellinPhase logMellinPhase
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem geometric_level_mellin_test {Y L l c n m : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l) (hc : 0 < c) (hn : 0 < n) (hm : 0 < m) :
    Tests.levelWeight (Real.log (l / L)) * g.physical (4 * Real.pi * Real.sqrt (n * m) / (l * c)) =
      ∫ s : ℝ, Tests.levelFourierDensity s * levelMellinPhase Y L c s *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log n : ℂ)) *
        Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log m : ℂ)) *
        (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt (n * m) / (l * c)) := by
  have hx : 0 < 4 * Real.pi * Real.sqrt (n * m) / (l * c) := by positivity
  rw [← Tests.levelFourierDensity_inversion, ← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [geometric_level_mellin_phase hY hL hl hc hn hm s, LogTest.mellinTwist_physical g s hY hx]
  simp only [logMellinPhase, Real.log_mul hY.ne' hx.ne']
  ac_rfl

set_option maxHeartbeats 2600000 in
theorem geometric_level_mellin_coefficients {Y L l c : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l) (hc : 0 < c) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (a b : ℤ → ℂ) :
    star (a m) * b n * (Tests.levelWeight (Real.log (l / L)) *
      g.physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c))) =
      ∫ s : ℝ, Tests.levelFourierDensity s * levelMellinPhase Y L c s *
        star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
          (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [geometric_level_mellin_test g hY hL hl hc hnR hmR, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  have hnA : (n.natAbs : ℝ) = (n : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hn.le]
  have hmA : (m.natAbs : ℝ) = (m : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hm.le]
  have he : star (Complex.exp (Complex.I * ((-s / 2 : ℝ) : ℂ) * (Real.log (m.natAbs : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, hmA]
    congr 1
    push_cast
    ring
  simp only [spectralTwist, star_mul', he, hnA]
  ac_rfl

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Basic
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option maxHeartbeats 2600000 in
def exceptionalBand : Set ℝ := Ico (3 / 16) (1 / 4)

set_option maxHeartbeats 2600000 in
theorem measurableSet_exceptionalBand : MeasurableSet exceptionalBand := measurableSet_Ico

set_option maxHeartbeats 2600000 in
theorem exceptionalBand_subset : exceptionalBand ⊆ Icc (0 : ℝ) (1 / 4) := by
  intro x hx
  exact ⟨by have := hx.1; linarith, hx.2.le⟩

set_option maxHeartbeats 2600000 in
theorem exceptionalBand_parameter {x : ℝ} (hx : x ∈ exceptionalBand) :
    0 ≤ Real.sqrt (1 / 4 - x) ∧ Real.sqrt (1 / 4 - x) ≤ 1 / 4 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have h : 1 / 4 - x ≤ (1 / 4 : ℝ) ^ 2 := by have := hx.1; linarith
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by norm_num))

set_option maxHeartbeats 2600000 in
def surfaceMass {N : ℕ} (hN : 0 < N) (Y : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∫ x in exceptionalBand, Y ^ (2 * Real.sqrt (1 / 4 - x))
    ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)

set_option maxHeartbeats 2600000 in
def levelWindow (L : ℝ) : Finset ℕ :=
  ((Finset.Icc 1 ⌊2 * L⌋₊).filter (fun N => L ≤ (N : ℝ) ∧ (N : ℝ) < 2 * L))

set_option maxHeartbeats 2600000 in
theorem levelWindow_pos {L : ℝ} {N : ℕ} (hN : N ∈ levelWindow L) : 0 < N :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1

set_option maxHeartbeats 2600000 in
theorem levelWindow_lower {L : ℝ} {N : ℕ} (hN : N ∈ levelWindow L) : L ≤ (N : ℝ) :=
  (Finset.mem_filter.mp hN).2.1

set_option maxHeartbeats 2600000 in
theorem levelWindow_upper {L : ℝ} {N : ℕ} (hN : N ∈ levelWindow L) : (N : ℝ) < 2 * L :=
  (Finset.mem_filter.mp hN).2.2

set_option maxHeartbeats 2600000 in
def mean (L Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ N : levelWindow L, surfaceMass (levelWindow_pos N.property) Y I a hn0

set_option maxHeartbeats 2600000 in
def IsInterval (I : Finset ℤ) : Prop :=
  ∃ a b : ℤ, I = Finset.Icc a b

set_option maxHeartbeats 2600000 in
def InWindow (I : Finset ℤ) (P : ℝ) : Prop :=
  ∀ n ∈ I, P ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * P

set_option maxHeartbeats 2600000 in
theorem nonzero_of_inWindow {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : InWindow I P) : ∀ n ∈ I, n ≠ 0 := by
  intro n hn hz
  have h := (hI n hn).1
  rw [hz, Int.cast_zero] at h
  linarith

set_option maxHeartbeats 2600000 in
theorem surfaceMass_nonneg {N : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 0 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    0 ≤ surfaceMass hN Y I a hn0 :=
  integral_nonneg (fun _ => Real.rpow_nonneg hY _)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.LevelMellinSum
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter BesselTransform

open SpectralProbe Tests

open scoped Topology

set_option maxHeartbeats 2600000 in
theorem geometric_level_mellin_integrable {Y L l c : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hL : 0 < L) (hl : 0 < l) (hc : 0 < c) {n m : ℤ}
    (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    Integrable (fun s : ℝ ↦ Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
      (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c))) := by
  let x := 4 * Real.pi * Real.sqrt ((n : ℝ) * m) / (l * c)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 0 < x := by dsimp [x]; positivity
  have htw (s : ℝ) : ‖(g.mellinTwist s).physical x‖ = ‖g.physical x‖ := by
    rw [LogTest.mellinTwist_physical g s hY hx, norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hcont : Continuous (fun s : ℝ ↦ Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n * (g.mellinTwist s).physical x) := by
    simp_rw [LogTest.mellinTwist_physical g _ hY hx]
    unfold levelMellinPhase spectralTwist
    have hd := Tests.levelFourierDensity_continuous
    fun_prop
  apply (Tests.levelFourierDensity_integrable.norm.mul_const
    (‖a m‖ * ‖b n‖ * ‖g.physical x‖)).mono' hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  simp only [norm_mul, norm_star, spectralTwist_norm, levelMellinPhase_norm, mul_one, htw]
  exact le_of_eq (by ring)

set_option maxHeartbeats 2600000 in
abbrev positiveKloostermanCoefficient := SpectralProbe.positiveKloostermanCoefficient

set_option maxHeartbeats 2600000 in
abbrev levelKloostermanCoefficient := SpectralProbe.levelKloostermanCoefficient

set_option maxHeartbeats 2600000 in
theorem finite_level_mellin_exchange {Y L : ℝ} (g : LogTest Y) (hY : 0 < Y) (hL : 0 < L)
    (S T : Finset ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (a b : ℤ → ℂ) :
    (∑ l ∈ S, ∑ c ∈ T, levelKloostermanCoefficient l c n m *
      (star (a m) * b n * (Tests.levelWeight (Real.log ((l : ℝ) / L)) *
        g.physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))))) =
      ∫ s : ℝ, Tests.levelFourierDensity s *
        ∑ c ∈ T, levelMellinPhase Y L c s *
          ∑ l ∈ S, levelKloostermanCoefficient l c n m *
            star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
            (g.mellinTwist s).physical
              (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) := by
  classical
  let F : ℕ+ → ℕ+ → ℝ → ℂ := fun l c s ↦ levelKloostermanCoefficient l c n m *
    (Tests.levelFourierDensity s * levelMellinPhase Y L c s *
      star (spectralTwist a (-s / 2) m) * spectralTwist b (s / 2) n *
      (g.mellinTwist s).physical (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))))
  have hp (k : ℕ+) : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hF (l c : ℕ+) : Integrable (F l c) :=
    (geometric_level_mellin_integrable g hY hL (hp l) (hp c) hn hm a b).const_mul _
  calc
    _ = ∑ c ∈ T, ∑ l ∈ S, ∫ s : ℝ, F l c s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro l hl
      rw [geometric_level_mellin_coefficients g hY hL (hp l) (hp c) hn hm a b]
      exact (integral_const_mul _ _).symm
    _ = ∫ s : ℝ, ∑ c ∈ T, ∑ l ∈ S, F l c s := by
      rw [integral_finsetSum T (fun c hc ↦ integrable_finsetSum S (fun l hl ↦ hF l c))]
      apply Finset.sum_congr rfl
      intro c hc
      exact (integral_finsetSum S (fun l hl ↦ hF l c)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro l hl
      dsimp only [F]
      ring

end

end Erdos287.ClassicalDI.IntervalMean
end

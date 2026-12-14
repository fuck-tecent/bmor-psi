import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauFourier
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

/-!
Weighted interval estimates for the three box estimates in Heath-Brown,
Acta Arith. 47 (1986), §§4–6. We group nonzero frequencies by their
exact common divisor with the modulus before summing reciprocals.
-/

noncomputable section

open Finset Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

namespace Dwork.Tau

variable {q : ℕ} [NeZero q]

lemma coef_eq_interval (u U : ℕ) (t : ZMod q) :
    coef (Ioc u U) t = intervalFourier q ((u : ℤ) + 1) (U - u) (-t) := by
  unfold coef
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  unfold intervalFourier
  refine sum_congr rfl fun i _ => ?_
  unfold phase
  push_cast
  rw [neg_mul, neg_mul, mul_comm]

lemma norm_coef_le (u U : ℕ) {t : ZMod q} (ht : t ≠ 0) :
    ‖coef (Ioc u U) t‖ ≤ min (U : ℝ) ((q : ℝ) / ((min t.val (-t).val : ℕ) : ℝ)) := by
  refine le_min ((norm_coef_le_card _ _).trans ?_) ?_
  · rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le U u
  have ht' := neg_ne_zero.mpr ht
  have : NeZero t := ⟨ht⟩
  have : NeZero (-t) := ⟨ht'⟩
  have hm : (0 : ℝ) < ((min t.val (-t).val : ℕ) : ℝ) := by
    exact_mod_cast lt_min (ZMod.val_pos.mpr ht) (ZMod.val_pos.mpr ht')
  rw [coef_eq_interval, le_div_iff₀ hm]
  have hu := intervalFourier_norm_mul ((u : ℤ) + 1) (U - u) (-t)
  have hl := stdAddChar_sub_one_lower (q := q) (-t).val (ZMod.val_lt _).le
  rw [ZMod.natCast_zmod_val, ← Nat.cast_sub (ZMod.val_lt _).le,
      ← ZMod.val_neg_of_ne_zero, neg_neg, min_comm, ← Nat.cast_min] at hl
  have h1 := mul_le_mul_of_nonneg_left hl
    (norm_nonneg (intervalFourier q ((u : ℤ) + 1) (U - u) (-t)))
  have h2 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q)
  linarith [Nat.cast_nonneg (α := ℝ) q]

private lemma sum_gcd_recip (q : ℕ) [NeZero q] :
    (∑ t ∈ (univ : Finset (ZMod q)).erase 0,
      ((t.val.gcd q : ℕ) : ℝ) / t.val) ≤ (q.divisors.card : ℝ) * (1 + Real.log q) := by
  let S := (univ : Finset (ZMod q)).erase 0
  let g (t : ZMod q) := t.val.gcd q
  have hmem (t : ZMod q) (_ : t ∈ S) : g t ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne q⟩
  rw [← sum_fiberwise_of_maps_to hmem]
  calc
    _ ≤ ∑ _ ∈ q.divisors, (1 + Real.log q) := by
      refine sum_le_sum fun d hd => ?_
      let B := S.filter (fun t => g t = d)
      let f (t : ZMod q) := t.val / d
      have he (t : ZMod q) (ht : t ∈ B) : f t * d = t.val := by
        have h := (mem_filter.mp ht).2
        apply Nat.div_mul_cancel
        rw [← h]
        exact Nat.gcd_dvd_left _ _
      have hsub : B.image f ⊆ Icc 1 q := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
        have ht0 := ZMod.val_pos.mpr (mem_erase.mp (mem_filter.mp ht).1).1
        refine mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans t.val_lt.le⟩
        have h := he t ht
        by_contra! hc
        rw [show f t = 0 by omega, zero_mul] at h
        omega
      have hinj : Set.InjOn f (↑B : Set (ZMod q)) := by
        intro t ht s hs hts
        apply ZMod.val_injective q
        rw [← he t ht, ← he s hs, hts]
      calc
        _ = ∑ i ∈ B.image f, (i : ℝ)⁻¹ := by
          rw [sum_image hinj]
          refine sum_congr rfl fun t ht => ?_
          change (g t : ℝ) / t.val = (f t : ℝ)⁻¹
          have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
          rw [(mem_filter.mp ht).2, ← he t ht, Nat.cast_mul, div_mul_eq_div_div_swap,
            div_self hd0.ne', one_div]
        _ ≤ ∑ i ∈ Icc 1 q, (i : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 + Real.log q := by
          have h := harmonic_le_one_add_log q
          rw [harmonic_eq_sum_Icc] at h
          push_cast at h
          exact h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma sum_norm_coef_gcd_le (q : ℕ) [NeZero q] (u U : ℕ) :
    (∑ t ∈ (univ : Finset (ZMod q)).erase 0,
      ‖coef (Ioc u U) t‖ * (t.val.gcd q : ℝ)) ≤
      2 * (q.divisors.card : ℝ) * (1 + Real.log q) * q := by
  let S := (univ : Finset (ZMod q)).erase 0
  let f (t : ZMod q) := (t.val.gcd q : ℝ) / t.val
  have hneg : ∑ t ∈ S, f (-t) = ∑ t ∈ S, f t := by
    have hn (t : ZMod q) (ht : t ∈ S) : -t ∈ S :=
      mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ht).1, mem_univ _⟩
    exact sum_bij' (fun t _ => -t) (fun t _ => -t) hn hn
      (fun t _ => neg_neg _) (fun t _ => neg_neg _) (fun _ _ => rfl)
  calc
    _ ≤ ∑ t ∈ S, (f t + f (-t)) * q := by
      refine sum_le_sum fun t ht => ?_
      have ht0 := (mem_erase.mp ht).1
      have : NeZero t := ⟨ht0⟩
      have hge : (-t).val.gcd q = t.val.gcd q := by
        rw [ZMod.val_neg_of_ne_zero, Nat.gcd_self_sub_left t.val_lt.le]
      refine (mul_le_mul_of_nonneg_right (le_min_iff.mp (norm_coef_le u U ht0)).2
        (Nat.cast_nonneg _)).trans ?_
      dsimp only [f]
      rw [hge]
      rcases le_total t.val (-t).val with h | h
      · rw [min_eq_left h]
        exact le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))
      · rw [min_eq_right h]
        exact le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _))
    _ = (∑ t ∈ S, f t) * 2 * q := by rw [← sum_mul, sum_add_distrib, hneg, mul_two]
    _ ≤ (q.divisors.card : ℝ) * (1 + Real.log q) * 2 * q := by
      gcongr
      exact sum_gcd_recip q
    _ = _ := by ring

theorem sum_norm_coef_gcd (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (u U : ℕ),
      (∑ t ∈ (univ : Finset (ZMod q)).erase 0,
        ‖coef (Ioc u U) t‖ * (t.val.gcd q : ℝ)) ≤ C * (q : ℝ) ^ ε * q := by
  have he : 0 < ε / 2 := by positivity
  obtain ⟨D, hD, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow _ he
  refine ⟨2 * D * (1 + (ε / 2)⁻¹), one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hD)
    (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro q hq u U
  have hqp := NeZero.pos q
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hqp
  have hl : 1 + Real.log q ≤ (1 + (ε / 2)⁻¹) * (q : ℝ) ^ (ε / 2) := by
    have hs := add_le_add (Real.one_le_rpow hq' he.le) (Real.log_le_rpow_div
      (Nat.cast_nonneg (α := ℝ) q) he)
    exact hs.trans (le_of_eq (by ring))
  refine (sum_norm_coef_gcd_le q u U).trans ?_
  calc
    _ ≤ 2 * (D * (q : ℝ) ^ (ε / 2)) * ((1 + (ε / 2)⁻¹) * (q : ℝ) ^ (ε / 2)) * q := by
      have hd' := hdiv q hqp
      have hpos := Real.log_nonneg hq'
      gcongr
    _ = _ := by
      rw [show (q : ℝ) ^ ε = (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < q), add_halves]]
      ring

end Dwork.Tau

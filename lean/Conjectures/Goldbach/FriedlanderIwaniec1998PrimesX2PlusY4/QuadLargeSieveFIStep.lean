import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIStepCore

/-!
# Heath-Brown (1995) Quadratic Large Sieve: Full Dyadic Bootstrap Step

This module assembles the Heath-Brown (1995) recursive bootstrap step on dyadic intervals
`oddSqfDyad M` and `oddSqfDyad N₀` (`quadSieveBound_dyadic_bootstrap_step`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Real Complex Finset

/-- Helper: `jacobiSym a n ^ 2 = if Nat.Coprime a.natAbs n then 1 else 0` for odd `n`. -/
private lemma jacobiSym_sq_eq_ite {a : ℤ} {n : ℕ} (hn : Odd n) :
    jacobiSym a n ^ 2 = if Nat.Coprime a.natAbs n then 1 else 0 := by
  have : NeZero n := ⟨by rcases hn with ⟨t, rfl⟩; omega⟩
  split_ifs with hcop
  · exact jacobiSym.sq_one (by simpa [Int.gcd_def] using hcop)
  · have h0 : jacobiSym a n = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro hgcd; exact hcop (by simpa [Int.gcd_def] using hgcd)
    rw [h0]; norm_num

/-! ## Section 3: The main dyadic bootstrap step -/

/-- Helper: expand `M3_full` in `ℂ` into diagonal and off-diagonal sums. -/
private lemma m3_full_expand {M N₀ : ℕ} (hM : 1 ≤ M) (a : ℕ → ℂ)
    (hsum_w : Summable (fun m : ℕ => wSix ((m : ℝ) / (M : ℝ)))) :
    let f : ℕ → ℝ := fun m => ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2
    let M3_full : ℝ := ∑' m : ℕ, if Odd m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0
    (M3_full : ℂ) =
      (∑ n ∈ oddSqfDyad N₀, ((‖a n‖ ^ 2 : ℝ) : ℂ) *
        ∑' m : ℕ, if Odd m ∧ Nat.Coprime m n then (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0) +
      ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then
        a n₁ * star (a n₂) * ∑' m : ℕ, if Odd m ∧ Nat.Coprime m (Nat.gcd n₁ n₂) then
          (jacobiSym (m : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0
      else 0 := by
  intro f M3_full
  have hf_expand : ∀ m : ℕ, (f m : ℂ) =
      ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀,
        a n₁ * star (a n₂) * (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ) := fun m => by
    dsimp only [f]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₂ _
    rw [star_mul, Complex.star_def, map_intCast]; ring
  have hsum_pair_m : ∀ n₁ ∈ oddSqfDyad N₀, ∀ n₂ ∈ oddSqfDyad N₀, Summable (fun m : ℕ =>
      if Odd m then (wSix ((m : ℝ) / (M : ℝ)) : ℂ) *
        (a n₁ * star (a n₂) * (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ)) else 0) := by
    intro n₁ _ n₂ _
    refine Summable.of_norm_bounded (hsum_w.mul_right (‖a n₁‖ * ‖a n₂‖)) (fun m => ?_)
    split_ifs
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _), norm_star]
      have hj1 : ‖(jacobiSym (m : ℤ) n₁ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; have : |jacobiSym (m : ℤ) n₁| ≤ 1 := by rcases jacobiSym.trichotomy (m : ℤ) n₁ with h | h | h <;> simp [h]
        exact_mod_cast this
      have hj2 : ‖(jacobiSym (m : ℤ) n₂ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; have : |jacobiSym (m : ℤ) n₂| ≤ 1 := by rcases jacobiSym.trichotomy (m : ℤ) n₂ with h | h | h <;> simp [h]
        exact_mod_cast this
      have h12 : ‖(jacobiSym (m : ℤ) n₁ : ℂ)‖ * ‖(jacobiSym (m : ℤ) n₂ : ℂ)‖ ≤ 1 := by
        exact (mul_le_mul hj1 hj2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc wSix ((m : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖ * ‖(jacobiSym (m : ℤ) n₁ : ℂ)‖ * ‖(jacobiSym (m : ℤ) n₂ : ℂ)‖)
          = wSix ((m : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖ * (‖(jacobiSym (m : ℤ) n₁ : ℂ)‖ * ‖(jacobiSym (m : ℤ) n₂ : ℂ)‖)) := by ring
        _ ≤ wSix ((m : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (by positivity)) (wSix_nonneg _)
        _ = wSix ((m : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖) := by ring
    · rw [norm_zero]; exact mul_nonneg (wSix_nonneg _) (by positivity)
  have h1 : (M3_full : ℂ) = ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀,
      ∑' m : ℕ, if Odd m then (wSix ((m : ℝ) / (M : ℝ)) : ℂ) *
        (a n₁ * star (a n₂) * (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ)) else 0 := by
    dsimp only [M3_full]
    rw [Complex.ofReal_tsum]
    have hrew_m : (∑' m : ℕ, ((if Odd m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0 : ℝ) : ℂ)) =
        ∑' m : ℕ, ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀,
          if Odd m then (wSix ((m : ℝ) / (M : ℝ)) : ℂ) *
            (a n₁ * star (a n₂) * (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ)) else 0 := by
      refine tsum_congr (fun m => ?_)
      by_cases ho : Odd m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ho), Complex.ofReal_mul, hf_expand m, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n₁ _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n₂ _; rw [ite_eq_left_of_eq_true _ _ (eq_true ho)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ho), Complex.ofReal_zero]
        symm; apply Finset.sum_eq_zero; intro n₁ _; apply Finset.sum_eq_zero; intro n₂ _
        rw [ite_eq_right_of_eq_false _ _ (eq_false ho)]
    rw [hrew_m, Summable.tsum_finsetSum (fun n₁ hn1 => summable_sum (fun n₂ hn2 => hsum_pair_m n₁ hn1 n₂ hn2))]
    apply Finset.sum_congr rfl; intro n₁ hn1
    exact Summable.tsum_finsetSum (fun n₂ hn2 => hsum_pair_m n₁ hn1 n₂ hn2)
  rw [h1]
  -- Split `n₁ = n₂` vs `n₁ ≠ n₂`!
  have hsplit_eq : ∀ (F : ℕ → ℕ → ℂ),
      (∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, F n₁ n₂) =
      (∑ n ∈ oddSqfDyad N₀, F n n) + ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then F n₁ n₂ else 0 := fun F => by
    have hrow : ∀ n₁ ∈ oddSqfDyad N₀, (∑ n₂ ∈ oddSqfDyad N₀, F n₁ n₂) =
        F n₁ n₁ + ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then F n₁ n₂ else 0 := fun n₁ hn1 => by
      rw [← Finset.add_sum_erase _ _ hn1]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n₂; simp only [Finset.mem_erase, Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  rw [hsplit_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl; intro n hn
    have hn_odd : Odd n := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn; exact hn.1.2.1
    rw [← tsum_mul_left]; refine tsum_congr (fun m => ?_)
    have hsq_j : (jacobiSym (m : ℤ) n : ℂ) * (jacobiSym (m : ℤ) n : ℂ) = if Nat.Coprime m n then 1 else 0 := by
      rw [← Int.cast_mul, ← sq, jacobiSym_sq_eq_ite hn_odd]
      simp only [Int.natAbs_natCast]; split_ifs <;> simp
    have ha_sq : a n * star (a n) = ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    by_cases ho : Odd m <;> by_cases hc : Nat.Coprime m n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ho), ite_eq_left_of_eq_true _ _ (eq_true ⟨ho, hc⟩)]
      calc (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) * (jacobiSym (m : ℤ) n : ℂ) * (jacobiSym (m : ℤ) n : ℂ))
          = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) * ((jacobiSym (m : ℤ) n : ℂ) * (jacobiSym (m : ℤ) n : ℂ))) := by ring
        _ = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (((‖a n‖ ^ 2 : ℝ) : ℂ) * 1) := by rw [ha_sq, hsq_j, ite_eq_left_of_eq_true _ _ (eq_true hc)]
        _ = _ := by ring
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ho), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc h.2)), mul_zero]
      calc (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) * (jacobiSym (m : ℤ) n : ℂ) * (jacobiSym (m : ℤ) n : ℂ))
          = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) * ((jacobiSym (m : ℤ) n : ℂ) * (jacobiSym (m : ℤ) n : ℂ))) := by ring
        _ = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) * 0) := by rw [hsq_j, ite_eq_right_of_eq_false _ _ (eq_false hc)]
        _ = 0 := by ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ho), ite_eq_right_of_eq_false _ _ (eq_false (fun h => ho h.1)), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ho), ite_eq_right_of_eq_false _ _ (eq_false (fun h => ho h.1)), mul_zero]
  · apply Finset.sum_congr rfl; intro n₁ hn1; apply Finset.sum_congr rfl; intro n₂ hn2
    split_ifs
    · rw [← tsum_mul_left]; refine tsum_congr (fun m => ?_)
      set g := Nat.gcd n₁ n₂
      have hn1_odd : Odd n₁ := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn1; exact hn1.1.2.1
      have hn1_pos : 0 < n₁ := by rcases hn1_odd with ⟨t, rfl⟩; omega
      have hn2_odd : Odd n₂ := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn2; exact hn2.1.2.1
      have hn2_pos : 0 < n₂ := by rcases hn2_odd with ⟨t, rfl⟩; omega
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n₂ hn1_pos
      have h1_eq : g * (n₁ / g) = n₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)
      have h2_eq : g * (n₂ / g) = n₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)
      have hg_odd : Odd g := by rw [← h1_eq, Nat.odd_mul] at hn1_odd; exact hn1_odd.1
      have hu1_pos : 0 < n₁ / g := Nat.div_pos (Nat.le_of_dvd hn1_pos (Nat.gcd_dvd_left n₁ n₂)) hg_pos
      have hu2_pos : 0 < n₂ / g := Nat.div_pos (Nat.le_of_dvd hn2_pos (Nat.gcd_dvd_right n₁ n₂)) hg_pos
      have : NeZero g := ⟨hg_pos.ne'⟩
      have : NeZero (n₁ / g) := ⟨hu1_pos.ne'⟩
      have : NeZero (n₂ / g) := ⟨hu2_pos.ne'⟩
      have hjac_prod : (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ) =
          (if Nat.Coprime m g then 1 else 0) * (jacobiSym (m : ℤ) ((n₁ / g) * (n₂ / g)) : ℂ) := by
        conv_lhs => rw [← h1_eq, ← h2_eq]
        rw [jacobiSym.mul_right, jacobiSym.mul_right, jacobiSym.mul_right, Int.cast_mul, Int.cast_mul, Int.cast_mul]
        have hsq_g : (jacobiSym (m : ℤ) g : ℂ) * (jacobiSym (m : ℤ) g : ℂ) = if Nat.Coprime m g then 1 else 0 := by
          rw [← Int.cast_mul, ← sq, jacobiSym_sq_eq_ite hg_odd]
          simp only [Int.natAbs_natCast]; split_ifs <;> simp
        calc ((jacobiSym (m : ℤ) g : ℂ) * (jacobiSym (m : ℤ) (n₁ / g) : ℂ)) *
              ((jacobiSym (m : ℤ) g : ℂ) * (jacobiSym (m : ℤ) (n₂ / g) : ℂ))
            = ((jacobiSym (m : ℤ) g : ℂ) * (jacobiSym (m : ℤ) g : ℂ)) *
              ((jacobiSym (m : ℤ) (n₁ / g) : ℂ) * (jacobiSym (m : ℤ) (n₂ / g) : ℂ)) := by ring
          _ = _ := by rw [hsq_g]
      by_cases ho : Odd m <;> by_cases hc : Nat.Coprime m g
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ho), ite_eq_left_of_eq_true _ _ (eq_true ⟨ho, hc⟩)]
        calc (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ))
            = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * ((jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ))) := by ring
          _ = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * (1 * (jacobiSym (m : ℤ) ((n₁ / g) * (n₂ / g)) : ℂ))) := by
              rw [hjac_prod, ite_eq_left_of_eq_true _ _ (eq_true hc)]
          _ = _ := by ring
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ho), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc h.2)), mul_zero]
        calc (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ))
            = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * ((jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ))) := by ring
          _ = (wSix ((m : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * (0 * (jacobiSym (m : ℤ) ((n₁ / g) * (n₂ / g)) : ℂ))) := by
              rw [hjac_prod, ite_eq_right_of_eq_false _ _ (eq_false hc)]
          _ = 0 := by ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ho), ite_eq_right_of_eq_false _ _ (eq_false (fun h => ho h.1)), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ho), ite_eq_right_of_eq_false _ _ (eq_false (fun h => ho h.1)), mul_zero]
    · rfl

/-- Helper: expand `M4_full` in `ℂ` into diagonal and off-diagonal sums. -/
private lemma m4_full_expand {M N₀ K : ℕ} (hM : 1 ≤ M) (a : ℕ → ℂ)
    (hsum_w : Summable (fun m : ℕ => wSix ((m : ℝ) / (M : ℝ)))) :
    let f : ℕ → ℝ := fun m => ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2
    let M4_full : ℝ := ∑ m₀ ∈ oddSqf K, ∑' r : ℕ, if Odd r then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * f (m₀ * r ^ 2) else 0
    let M4_diag : ℝ := ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 *
      ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ n),
        ∑' r : ℕ, if Odd r ∧ Nat.Coprime r n then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0
    (M4_full : ℂ) = (M4_diag : ℂ) +
      ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then
        a n₁ * star (a n₂) *
          ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ (Nat.gcd n₁ n₂)),
            (jacobiSym (m₀ : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) *
              ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (Nat.gcd n₁ n₂ * ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂))) then
                wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0 : ℝ) : ℂ)
      else 0 := by
  intro f M4_full M4_diag
  have hf_expand : ∀ m : ℕ, (f m : ℂ) =
      ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀,
        a n₁ * star (a n₂) * (jacobiSym (m : ℤ) n₁ : ℂ) * (jacobiSym (m : ℤ) n₂ : ℂ) := fun m => by
    dsimp only [f]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₂ _
    rw [star_mul, Complex.star_def, map_intCast]; ring
  have hsum_pair_r : ∀ m₀ ∈ oddSqf K, ∀ n₁ ∈ oddSqfDyad N₀, ∀ n₂ ∈ oddSqfDyad N₀, Summable (fun r : ℕ =>
      if Odd r then (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) *
        (a n₁ * star (a n₂) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)) else 0) := by
    intro m₀ hm₀ n₁ _ n₂ _
    have hm₀_pos : 0 < m₀ := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm₀; omega
    have hinj : Function.Injective (fun r : ℕ => m₀ * r ^ 2) := fun r₁ r₂ h => by
      have hsq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀ hm₀_pos.ne' h; nlinarith
    refine Summable.of_norm_bounded ((hsum_w.comp_injective hinj).mul_right (‖a n₁‖ * ‖a n₂‖)) (fun r => ?_)
    split_ifs
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wSix_nonneg _), norm_star]
      have hj1 : ‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; have : |jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁| ≤ 1 := by
          rcases jacobiSym.trichotomy ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ with h | h | h <;> (rw [h]; norm_num)
        exact_mod_cast this
      have hj2 : ‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; have : |jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂| ≤ 1 := by
          rcases jacobiSym.trichotomy ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ with h | h | h <;> (rw [h]; norm_num)
        exact_mod_cast this
      dsimp only [Function.comp_apply]
      have h12 : ‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ)‖ * ‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)‖ ≤ 1 :=
        (mul_le_mul hj1 hj2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖ * ‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ)‖ *
            ‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)‖)
          = wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖ *
              (‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ)‖ * ‖(jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)‖)) := by ring
        _ ≤ wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (by positivity)) (wSix_nonneg _)
        _ = wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * (‖a n₁‖ * ‖a n₂‖) := by ring
    · rw [norm_zero]; dsimp only [Function.comp_apply]; exact mul_nonneg (wSix_nonneg _) (by positivity)
  have h1 : (M4_full : ℂ) = ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀,
      ∑ m₀ ∈ oddSqf K, ∑' r : ℕ, if Odd r then (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) *
        (a n₁ * star (a n₂) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)) else 0 := by
    dsimp only [M4_full]; rw [Complex.ofReal_sum]
    have hterm_m0 : ∀ m₀ ∈ oddSqf K,
        ((∑' r : ℕ, if Odd r then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * f (m₀ * r ^ 2) else 0 : ℝ) : ℂ) =
        ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀,
          ∑' r : ℕ, if Odd r then (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) *
            (a n₁ * star (a n₂) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)) else 0 := by
      intro m₀ hm₀
      rw [Complex.ofReal_tsum]
      have hrew_r : (∑' r : ℕ, ((if Odd r then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * f (m₀ * r ^ 2) else 0 : ℝ) : ℂ)) =
          ∑' r : ℕ, ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀,
            if Odd r then (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) *
              (a n₁ * star (a n₂) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ)) else 0 := by
        refine tsum_congr (fun r => ?_)
        by_cases hr : Odd r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), Complex.ofReal_mul, hf_expand (m₀ * r ^ 2), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n₁ _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n₂ _; rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), Complex.ofReal_zero]
          symm; apply Finset.sum_eq_zero; intro n₁ _; apply Finset.sum_eq_zero; intro n₂ _
          rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
      rw [hrew_r, Summable.tsum_finsetSum (fun n₁ hn1 => summable_sum (fun n₂ hn2 => hsum_pair_r m₀ hm₀ n₁ hn1 n₂ hn2))]
      apply Finset.sum_congr rfl; intro n₁ hn1
      exact Summable.tsum_finsetSum (fun n₂ hn2 => hsum_pair_r m₀ hm₀ n₁ hn1 n₂ hn2)
    rw [Finset.sum_congr rfl hterm_m0]
    calc _ = ∑ n₁ ∈ oddSqfDyad N₀, ∑ m₀ ∈ oddSqf K, ∑ n₂ ∈ oddSqfDyad N₀, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [h1]
  have hsplit_eq : ∀ (F : ℕ → ℕ → ℂ),
      (∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, F n₁ n₂) =
      (∑ n ∈ oddSqfDyad N₀, F n n) + ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then F n₁ n₂ else 0 := fun F => by
    have hrow : ∀ n₁ ∈ oddSqfDyad N₀, (∑ n₂ ∈ oddSqfDyad N₀, F n₁ n₂) =
        F n₁ n₁ + ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then F n₁ n₂ else 0 := fun n₁ hn1 => by
      rw [← Finset.add_sum_erase _ _ hn1]; congr 1; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n₂; simp only [Finset.mem_erase, Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  rw [hsplit_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · dsimp only [M4_diag]; rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro n hn
    have hn_odd : Odd n := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn; exact hn.1.2.1
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro m₀ _
    rw [Complex.ofReal_tsum]
    have ha_sq : a n * star (a n) = ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    by_cases hcm : Nat.Coprime m₀ n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcm), ← tsum_mul_left]
      refine tsum_congr (fun r => ?_)
      have hj_sq : (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ) =
          if Nat.Coprime r n then 1 else 0 := by
        rw [← Int.cast_mul, ← sq, jacobiSym_sq_eq_ite hn_odd]
        have hcop_iff : Nat.Coprime (m₀ * r ^ 2) n ↔ Nat.Coprime r n := by
          rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by norm_num : 0 < 2)]; exact and_iff_right hcm
        simp only [Int.natAbs_natCast, hcop_iff]; split_ifs <;> simp
      by_cases hr : Odd r <;> by_cases hcr : Nat.Coprime r n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true ⟨hr, hcr⟩)]
        calc (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) *
              (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ))
            = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) *
              ((jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ))) := by ring
          _ = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (((‖a n‖ ^ 2 : ℝ) : ℂ) * 1) := by
              rw [ha_sq, hj_sq, ite_eq_left_of_eq_true _ _ (eq_true hcr)]
          _ = _ := by ring
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcr h.2)),
          Complex.ofReal_zero, mul_zero]
        calc (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) *
              (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ))
            = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) *
              ((jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n : ℂ))) := by ring
          _ = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n * star (a n) * 0) := by
              rw [hj_sq, ite_eq_right_of_eq_false _ _ (eq_false hcr)]
          _ = 0 := by ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hr h.1)),
          Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hr h.1)),
          Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcm)]
      have : NeZero n := ⟨by rcases hn_odd with ⟨t, rfl⟩; omega⟩
      refine (tsum_congr (fun r => ?_)).trans tsum_zero
      by_cases hr : Odd r
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
        have hj0 : jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n = 0 := by
          rw [jacobiSym.eq_zero_iff_not_coprime]
          intro hcop; apply hcm
          rw [Int.gcd_natCast_natCast] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).1
        rw [hj0, Int.cast_zero]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
  · apply Finset.sum_congr rfl; intro n₁ hn1; apply Finset.sum_congr rfl; intro n₂ hn2
    split_ifs
    · set g := Nat.gcd n₁ n₂
      have hn1_odd : Odd n₁ := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn1; exact hn1.1.2.1
      have hn1_pos : 0 < n₁ := by rcases hn1_odd with ⟨t, rfl⟩; omega
      have hn2_odd : Odd n₂ := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn2; exact hn2.1.2.1
      have hn2_pos : 0 < n₂ := by rcases hn2_odd with ⟨t, rfl⟩; omega
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n₂ hn1_pos
      have h1_eq : g * (n₁ / g) = n₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)
      have h2_eq : g * (n₂ / g) = n₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)
      have hg_odd : Odd g := by rw [← h1_eq, Nat.odd_mul] at hn1_odd; exact hn1_odd.1
      have hu1_odd : Odd (n₁ / g) := by rw [← h1_eq, Nat.odd_mul] at hn1_odd; exact hn1_odd.2
      have hu2_odd : Odd (n₂ / g) := by rw [← h2_eq, Nat.odd_mul] at hn2_odd; exact hn2_odd.2
      have hu1_pos : 0 < n₁ / g := by rcases hu1_odd with ⟨t, ht⟩; omega
      have hu2_pos : 0 < n₂ / g := by rcases hu2_odd with ⟨t, ht⟩; omega
      have : NeZero g := ⟨hg_pos.ne'⟩
      have : NeZero (n₁ / g) := ⟨hu1_pos.ne'⟩
      have : NeZero (n₂ / g) := ⟨hu2_pos.ne'⟩
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro m₀ _
      by_cases hcm : Nat.Coprime m₀ g
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcm), Complex.ofReal_tsum, ← mul_assoc, ← tsum_mul_left]
        refine tsum_congr (fun r => ?_)
        have hj_prod : (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ) =
            (if Nat.Coprime r (g * ((n₁ / g) * (n₂ / g))) then 1 else 0) *
              (jacobiSym (m₀ : ℤ) ((n₁ / g) * (n₂ / g)) : ℂ) := by
          rw [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.mul_left, Int.cast_mul, Int.cast_mul]
          have hr1 : (jacobiSym ((r : ℤ) ^ 2) n₁ : ℂ) = if Nat.Coprime r n₁ then 1 else 0 := by
            rw [sq, jacobiSym.mul_left, ← sq, jacobiSym_sq_eq_ite hn1_odd]
            simp only [Int.natAbs_natCast]; split_ifs <;> simp
          have hr2 : (jacobiSym ((r : ℤ) ^ 2) n₂ : ℂ) = if Nat.Coprime r n₂ then 1 else 0 := by
            rw [sq, jacobiSym.mul_left, ← sq, jacobiSym_sq_eq_ite hn2_odd]
            simp only [Int.natAbs_natCast]; split_ifs <;> simp
          have hcop_r : (Nat.Coprime r n₁ ∧ Nat.Coprime r n₂) ↔ Nat.Coprime r (g * ((n₁ / g) * (n₂ / g))) := by
            conv_lhs => rw [← h1_eq, ← h2_eq]
            simp only [Nat.coprime_mul_iff_right]; tauto
          have hm_prod : (jacobiSym (m₀ : ℤ) n₁ : ℂ) * (jacobiSym (m₀ : ℤ) n₂ : ℂ) =
              (jacobiSym (m₀ : ℤ) ((n₁ / g) * (n₂ / g)) : ℂ) := by
            conv_lhs => rw [← h1_eq, ← h2_eq]
            rw [jacobiSym.mul_right, jacobiSym.mul_right, jacobiSym.mul_right, Int.cast_mul, Int.cast_mul, Int.cast_mul]
            have hsq_g : (jacobiSym (m₀ : ℤ) g : ℂ) * (jacobiSym (m₀ : ℤ) g : ℂ) = 1 := by
              rw [← Int.cast_mul, ← sq, jacobiSym_sq_eq_ite hg_odd]
              simp only [Int.natAbs_natCast, if_pos hcm, Int.cast_one]
            calc ((jacobiSym (m₀ : ℤ) g : ℂ) * (jacobiSym (m₀ : ℤ) (n₁ / g) : ℂ)) *
                  ((jacobiSym (m₀ : ℤ) g : ℂ) * (jacobiSym (m₀ : ℤ) (n₂ / g) : ℂ))
                = ((jacobiSym (m₀ : ℤ) g : ℂ) * (jacobiSym (m₀ : ℤ) g : ℂ)) *
                  ((jacobiSym (m₀ : ℤ) (n₁ / g) : ℂ) * (jacobiSym (m₀ : ℤ) (n₂ / g) : ℂ)) := by ring
              _ = _ := by rw [hsq_g, one_mul]
          rw [hr1, hr2]
          calc ((jacobiSym (m₀ : ℤ) n₁ : ℂ) * (if Nat.Coprime r n₁ then 1 else 0)) *
                ((jacobiSym (m₀ : ℤ) n₂ : ℂ) * (if Nat.Coprime r n₂ then 1 else 0))
              = ((if Nat.Coprime r n₁ then (1 : ℂ) else 0) * (if Nat.Coprime r n₂ then 1 else 0)) *
                ((jacobiSym (m₀ : ℤ) n₁ : ℂ) * (jacobiSym (m₀ : ℤ) n₂ : ℂ)) := by ring
            _ = _ := by
                rw [hm_prod]
                refine congrArg (· * _) ?_
                split_ifs <;> first | (norm_num; done) | (exfalso; have := hcop_r; tauto)
        by_cases hr : Odd r <;> by_cases hcr : Nat.Coprime r (g * ((n₁ / g) * (n₂ / g)))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true ⟨hr, hcr⟩)]
          calc (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) *
                (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ))
              = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) *
                ((jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ))) := by ring
            _ = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * (1 * (jacobiSym (m₀ : ℤ) ((n₁ / g) * (n₂ / g)) : ℂ))) := by
                rw [hj_prod, ite_eq_left_of_eq_true _ _ (eq_true hcr)]
            _ = _ := by ring
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcr h.2)),
            Complex.ofReal_zero, mul_zero]
          calc (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) *
                (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ))
              = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) *
                ((jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ : ℂ) * (jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₂ : ℂ))) := by ring
            _ = (wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) * (a n₁ * star (a n₂) * (0 * (jacobiSym (m₀ : ℤ) ((n₁ / g) * (n₂ / g)) : ℂ))) := by
                rw [hj_prod, ite_eq_right_of_eq_false _ _ (eq_false hcr)]
            _ = 0 := by ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hr h.1)),
            Complex.ofReal_zero, mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hr h.1)),
            Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcm)]
        have : NeZero n₁ := ⟨hn1_pos.ne'⟩
        refine (tsum_congr (fun r => ?_)).trans tsum_zero
        by_cases hr : Odd r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
          have hj0 : jacobiSym ((m₀ * r ^ 2 : ℕ) : ℤ) n₁ = 0 := by
            rw [jacobiSym.eq_zero_iff_not_coprime]
            intro hcop; apply hcm
            rw [Int.gcd_natCast_natCast] at hcop
            exact (Nat.coprime_mul_iff_left.mp hcop).1.coprime_dvd_right (Nat.gcd_dvd_left n₁ n₂)
          rw [hj0, Int.cast_zero]; ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
    · rfl

private lemma quadSieveBound_dyadic_bootstrap_flipped {C_IH δ ξ : ℝ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    {η : ℝ} (hδ_lt : δ < η) :
    ∃ C₁ > 0, ∀ M N₀ : ℕ, 1 ≤ M → 1 ≤ N₀ → (2 : ℝ) * (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ) →
      ∀ a : ℕ → ℂ,
        (∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2) ≤
          C₁ * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
  have hdiff_pos : 0 < η - δ := by linarith
  obtain ⟨C_div, hC_div_pos, hdiv_bd⟩ := divisor_card_le_rpow (ε := (η - δ) / 8) (by positivity)
  obtain ⟨C_log, hC_log_pos, hlog_bd⟩ := nat_log2_add_one_le_rpow (ε := (η - δ) / 6) (by positivity)
  set C_off : ℝ := (4 * (10 : ℝ) ^ 13) * C_IH * (C_div ^ 4 * (2 : ℝ) ^ ((η - δ) / 2)) *
    (C_log ^ 3 * (2 : ℝ) ^ ((η - δ) / 3))
  refine ⟨Real.exp (4 * Real.pi) * (3 + C_off), by positivity, fun M N₀ hM hN₀ hM_ge2 a => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ) := by
    have : 0 ≤ (N₀ : ℝ) ^ (2 - 1 / ξ) := by positivity
    linarith
  set K : ℕ := Nat.floor ((N₀ : ℝ) ^ 2 / (M : ℝ))
  have hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ) := Nat.floor_le (by positivity)
  have hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ) := (Nat.lt_floor_add_one _).le
  have hK_lt_M : K < M := by
    have hξ_pos : 0 < ξ := by linarith
    have hexp_le : 1 / ξ ≤ 2 - 1 / ξ := by
      have : 1 / ξ ≤ 1 := (div_le_one hξ_pos).mpr hξ1.le; linarith
    have h1 : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (1 / 2) * (N₀ : ℝ) ^ (1 / ξ) := by
      rw [div_le_iff₀ hM_pos]
      calc (N₀ : ℝ) ^ 2 = (N₀ : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = (N₀ : ℝ) ^ (1 / ξ) * (N₀ : ℝ) ^ (2 - 1 / ξ) := by
            rw [← Real.rpow_add hN₀_pos, show 1 / ξ + (2 - 1 / ξ) = 2 by ring]
        _ = (1 / 2) * (N₀ : ℝ) ^ (1 / ξ) * (2 * (N₀ : ℝ) ^ (2 - 1 / ξ)) := by ring
        _ ≤ (1 / 2) * (N₀ : ℝ) ^ (1 / ξ) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge2 (by positivity)
    have h2 : (1 / 2) * (N₀ : ℝ) ^ (1 / ξ) < (M : ℝ) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le hN₀_ge1 hexp_le
      have hpos : 0 < (N₀ : ℝ) ^ (2 - 1 / ξ) := by positivity
      linarith
    have hK_lt : (K : ℝ) < (M : ℝ) := hK_le_real.trans_lt (h1.trans_lt h2)
    exact_mod_cast hK_lt
  have hK_le_M : K + 1 ≤ M := hK_lt_M
  -- Define `f m = ‖∑_{n ∈ oddSqfDyad N₀} a n * (m / n)‖² ≥ 0`.
  let f : ℕ → ℝ := fun m => ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun _ => sq_nonneg _
  have hf_bound : ∀ m : ℕ, f m ≤ (∑ n ∈ oddSqfDyad N₀, ‖a n‖) ^ 2 := fun m => by
    dsimp only [f]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
    rw [norm_mul, Complex.norm_intCast]
    have hj : (|jacobiSym (m : ℤ) n| : ℝ) ≤ 1 := by
      have : |jacobiSym (m : ℤ) n| ≤ 1 := by rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> simp [h]
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (norm_nonneg _)).trans (le_of_eq (mul_one _))
  -- Summability of `wSix (m / M)` and `wSix (m / M) * f m`.
  have hsum_w : Summable (fun m : ℕ => wSix ((m : ℝ) / (M : ℝ))) := by
    have h1 : Summable (fun m : ℕ => (M : ℝ) ^ 2 * ((m : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left ((M : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => wSix_nonneg _) (fun m => ?_) h1
    by_cases hm : m = 0
    · subst hm; rw [Nat.cast_zero, zero_div, wSix_of_nonpos le_rfl]; positivity
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      calc wSix ((m : ℝ) / (M : ℝ)) ≤ 1 / (1 + ((m : ℝ) / (M : ℝ)) ^ 2) := wSix_le_inv_one_add_sq _
        _ ≤ 1 / ((m : ℝ) / (M : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (le_add_of_nonneg_left zero_le_one)
        _ = (M : ℝ) ^ 2 * ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne', hM_pos.ne']
  have hsum_wf : Summable (fun m : ℕ => if Odd m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0) := by
    refine Summable.of_nonneg_of_le (fun m => by split_ifs; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl)
      (fun m => ?_) (hsum_w.mul_right ((∑ n ∈ oddSqfDyad N₀, ‖a n‖) ^ 2))
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hf_bound m) (wSix_nonneg _)
    · exact mul_nonneg (wSix_nonneg _) (sq_nonneg _)
  -- Define `M₃_full` and `M₄_full`, and prove `e^(-4π) * ∑_{m ∈ oddSqfDyad M} f m ≤ M₃_full - M₄_full`.
  let inK (m : ℕ) : Prop := ∃ m₀ ∈ oddSqf K, ∃ r : ℕ, Odd r ∧ m = m₀ * r ^ 2
  classical
  let M3_full : ℝ := ∑' m : ℕ, if Odd m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0
  let M4_full : ℝ := ∑ m₀ ∈ oddSqf K, ∑' r : ℕ, if Odd r then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * f (m₀ * r ^ 2) else 0
  have hM4_as_tsum : M4_full = ∑' m : ℕ, if Odd m ∧ inK m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0 := by
    have hm0_part : ∀ m₀ ∈ oddSqf K,
        (∑' r : ℕ, if Odd r then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * f (m₀ * r ^ 2) else 0) =
        ∑' m : ℕ, if Odd m ∧ (∃ r : ℕ, Odd r ∧ m = m₀ * r ^ 2) then wSix ((m : ℝ) / (M : ℝ)) * f m else 0 := by
      intro m₀ hm₀
      have hm₀_odd : Odd m₀ := by simp only [oddSqf, Finset.mem_filter] at hm₀; exact hm₀.2.1
      have hm₀_pos : 0 < m₀ := by rcases hm₀_odd with ⟨t, rfl⟩; omega
      have hsum_r : Summable (fun r : ℕ => if Odd r then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) * f (m₀ * r ^ 2) else 0) := by
        have hinj : Function.Injective (fun r : ℕ => m₀ * r ^ 2) := fun r₁ r₂ h => by
          have hsq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀ hm₀_pos.ne' h
          nlinarith
        refine Summable.of_nonneg_of_le (fun r => by split_ifs; exact mul_nonneg (wSix_nonneg _) (hf_nn _); exact le_rfl)
          (fun r => ?_) ((hsum_w.comp_injective hinj).mul_right ((∑ n ∈ oddSqfDyad N₀, ‖a n‖) ^ 2))
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hf_bound _) (wSix_nonneg _)
        · exact mul_nonneg (wSix_nonneg _) (sq_nonneg _)
      symm
      rw [← tsum_subtype_eq_of_support_subset (s := {m : ℕ | ∃ r : ℕ, Odd r ∧ m = m₀ * r ^ 2})
        (fun m hm => by
          simp only [Function.mem_support, ne_eq] at hm; by_contra h
          exact hm (ite_eq_right_of_eq_false _ _ (eq_false (fun hx => h hx.2))))]
      let eqv : ↑{r : ℕ | Odd r} ≃ ↑{m : ℕ | ∃ r : ℕ, Odd r ∧ m = m₀ * r ^ 2} :=
        { toFun := fun r => ⟨m₀ * r.1 ^ 2, ⟨r.1, r.2, rfl⟩⟩
          invFun := fun m => ⟨Classical.choose m.2, (Classical.choose_spec m.2).1⟩
          left_inv := fun r => Subtype.ext (by
            have hspec := (Classical.choose_spec (⟨r.1, r.2, rfl⟩ : ∃ t, Odd t ∧ m₀ * r.1 ^ 2 = m₀ * t ^ 2)).2
            have hsq : r.1 ^ 2 = (Classical.choose (⟨r.1, r.2, rfl⟩ : ∃ t, Odd t ∧ m₀ * r.1 ^ 2 = m₀ * t ^ 2)) ^ 2 :=
              mul_left_cancel₀ hm₀_pos.ne' hspec
            nlinarith)
          right_inv := fun m => Subtype.ext (Classical.choose_spec m.2).2.symm }
      rw [← eqv.tsum_eq (fun m : ↑{m : ℕ | ∃ r : ℕ, Odd r ∧ m = m₀ * r ^ 2} =>
        if Odd m.1 ∧ (∃ r : ℕ, Odd r ∧ m.1 = m₀ * r ^ 2) then wSix ((m.1 : ℝ) / (M : ℝ)) * f m.1 else 0)]
      rw [← tsum_subtype_eq_of_support_subset (s := {r : ℕ | Odd r})
        (fun r hr => by simp only [Function.mem_support, ne_eq] at hr; by_contra h; exact hr (ite_eq_right_of_eq_false _ _ (eq_false h)))]
      refine tsum_congr (fun r => ?_)
      have hodd_m : Odd (m₀ * r.1 ^ 2) := hm₀_odd.mul (r.2.pow)
      dsimp only [eqv, Equiv.coe_fn_mk]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hodd_m, ⟨r.1, r.2, rfl⟩⟩),
        ite_eq_left_of_eq_true _ _ (eq_true (show Odd r.1 from r.2))]
    dsimp only [M4_full]
    rw [Finset.sum_congr rfl hm0_part]
    have hsum_each : ∀ m₀ ∈ oddSqf K, Summable (fun m : ℕ =>
        if Odd m ∧ (∃ r : ℕ, Odd r ∧ m = m₀ * r ^ 2) then wSix ((m : ℝ) / (M : ℝ)) * f m else 0) := fun m₀ _ =>
      Summable.of_nonneg_of_le (fun m => by split_ifs; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl)
        (fun m => by split_ifs with h1 h2; exact le_rfl; exact (h2 h1.1).elim; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl) hsum_wf
    rw [← Summable.tsum_finsetSum hsum_each]
    refine tsum_congr (fun m => ?_)
    by_cases hm : Odd m ∧ inK m
    · rcases hm with ⟨hm_odd, m₀, hm₀, r, hr, hm_eq⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hm_odd, ⟨m₀, hm₀, r, hr, hm_eq⟩⟩)]
      rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hm_odd, ⟨r, hr, hm_eq⟩⟩)]
      · intro m₁ hm₁ hne
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, r₁, hr₁, hm_eq1⟩ => by
          have hm₀_os : Odd m₀ ∧ Squarefree m₀ := by simp only [oddSqf, Finset.mem_filter] at hm₀; exact hm₀.2
          have hm₁_os : Odd m₁ ∧ Squarefree m₁ := by simp only [oddSqf, Finset.mem_filter] at hm₁; exact hm₁.2
          have huniq := (nat_odd_unique_sqf_sq hm_odd).unique
            (y₁ := (m₀, r)) (y₂ := (m₁, r₁)) ⟨hm₀_os.1, hm₀_os.2, hr, hm_eq⟩ ⟨hm₁_os.1, hm₁_os.2, hr₁, hm_eq1⟩
          exact hne (congrArg Prod.fst huniq).symm))]
      · intro hnot; exact (hnot hm₀).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
      apply Finset.sum_eq_zero; intro m₀ hm₀
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨ho, r, hr, heq⟩ => hm ⟨ho, m₀, hm₀, r, hr, heq⟩))]
  have hsum_M4_tsum : Summable (fun m : ℕ => if Odd m ∧ inK m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl)
      (fun m => by split_ifs with h1 h2; exact le_rfl; exact (h2 h1.1).elim; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl) hsum_wf
  have hdiff_eq : M3_full - M4_full = ∑' m : ℕ, if Odd m ∧ ¬ inK m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0 := by
    dsimp only [M3_full]; rw [hM4_as_tsum, ← hsum_wf.tsum_sub hsum_M4_tsum]
    refine tsum_congr (fun m => ?_)
    by_cases ho : Odd m <;> by_cases hk : inK m <;> simp [ho, hk]
  have hpos_ge : Real.exp (-4 * Real.pi) * (∑ m ∈ oddSqfDyad M, f m) ≤ M3_full - M4_full := by
    rw [hdiff_eq]
    have hsum_diff : Summable (fun m : ℕ => if Odd m ∧ ¬ inK m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0) :=
      Summable.of_nonneg_of_le (fun m => by split_ifs; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl)
        (fun m => by split_ifs with h1 h2; exact le_rfl; exact (h2 h1.1).elim; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl) hsum_wf
    calc Real.exp (-4 * Real.pi) * (∑ m ∈ oddSqfDyad M, f m)
        = ∑ m ∈ oddSqfDyad M, Real.exp (-4 * Real.pi) * f m := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ oddSqfDyad M, if Odd m ∧ ¬ inK m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0 := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm
          have hnotK : ¬ inK m := by
            rintro ⟨m₀, hm₀, r, hr, heq⟩
            simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm₀
            have hr_sq_dvd : r * r ∣ m := ⟨m₀, by rw [heq]; ring⟩
            have hru : IsUnit r := hm.1.2.2 r hr_sq_dvd
            have hr1 : r = 1 := Nat.isUnit_iff.mp hru
            subst hr1; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hm.1.2.1, hnotK⟩)]
          have hm_lo : (1 : ℝ) ≤ (m : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (by exact_mod_cast hm.2)
          have hm_hi : (m : ℝ) / (M : ℝ) ≤ 2 := (div_le_iff₀ hM_pos).mpr (by exact_mod_cast (show m ≤ 2 * M by omega))
          exact mul_le_mul_of_nonneg_right (wSix_ge_on_Icc hm_lo hm_hi) (hf_nn m)
      _ ≤ ∑' m : ℕ, if Odd m ∧ ¬ inK m then wSix ((m : ℝ) / (M : ℝ)) * f m else 0 :=
          hsum_diff.sum_le_tsum (oddSqfDyad M) (fun m _ => by split_ifs; exact mul_nonneg (wSix_nonneg _) (hf_nn m); exact le_rfl)
  -- Expand `(M3_full - M4_full : ℂ)` into diagonal (≤ `3 * M * ∑ ‖a n‖²`) + off-diagonal (`M₃ - M₄`).
  have hM3_expand := m3_full_expand (N₀ := N₀) hM a hsum_w
  dsimp only at hM3_expand
  let M4_diag : ℝ := ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 *
    ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ n),
      ∑' r : ℕ, if Odd r ∧ Nat.Coprime r n then wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0
  have hM4_diag_nn : 0 ≤ M4_diag :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg (fun _ _ => tsum_nonneg (fun _ => by split_ifs; exact wSix_nonneg _; exact le_rfl))))
  have hM4_expand := m4_full_expand (N₀ := N₀) (K := K) hM a hsum_w
  dsimp only at hM4_expand
  let M3_diag : ℝ := ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 *
    ∑' m : ℕ, if Odd m ∧ Nat.Coprime m n then wSix ((m : ℝ) / (M : ℝ)) else 0
  have hM3_diag_le : M3_diag ≤ 3 * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
    dsimp only [M3_diag]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hts : (∑' m : ℕ, if Odd m ∧ Nat.Coprime m n then wSix ((m : ℝ) / (M : ℝ)) else 0) ≤ 3 * (M : ℝ) := by
      have hs : Summable (fun m : ℕ => if Odd m ∧ Nat.Coprime m n then wSix ((m : ℝ) / (M : ℝ)) else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs; exact wSix_nonneg _; exact le_rfl)
          (fun _ => by split_ifs; exact le_rfl; exact wSix_nonneg _) hsum_w
      exact (hs.tsum_le_tsum (fun _ => by split_ifs; exact le_rfl; exact wSix_nonneg _) hsum_w).trans (tsum_wSix_div_le hM)
    exact (mul_le_mul_of_nonneg_left hts (sq_nonneg _)).trans (le_of_eq (mul_comm _ _))
  let OffDiag : ℂ := ∑ g ∈ oddSqf (N₀ - 1),
    let S_g := (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u)
    ∑ u₁ ∈ S_g, ∑ u₂ ∈ S_g, if Nat.Coprime u₁ u₂ then
      a (g * u₁) * star (a (g * u₂)) * (M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ - M4ErrTerm g M K u₁ u₂)
    else 0
  have hsub_C : ((M3_full - M4_full : ℝ) : ℂ) = ((M3_diag - M4_diag : ℝ) : ℂ) + OffDiag := by
    have hdiag_C : (M3_diag : ℂ) = ∑ n ∈ oddSqfDyad N₀, ((‖a n‖ ^ 2 : ℝ) : ℂ) *
        ∑' m : ℕ, if Odd m ∧ Nat.Coprime m n then (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0 := by
      dsimp only [M3_diag]; rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro n _; rw [Complex.ofReal_mul, Complex.ofReal_tsum]
      refine congrArg _ (tsum_congr (fun m => by split_ifs <;> simp))
    rw [Complex.ofReal_sub, hM3_expand, hM4_expand, ← hdiag_C, Complex.ofReal_sub]
    have hoff_eq : (∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then
          a n₁ * star (a n₂) * ∑' m : ℕ, if Odd m ∧ Nat.Coprime m (Nat.gcd n₁ n₂) then
            (jacobiSym (m : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0 else 0) -
        (∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then
          a n₁ * star (a n₂) * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ (Nat.gcd n₁ n₂)),
            (jacobiSym (m₀ : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) *
              ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (Nat.gcd n₁ n₂ * ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂))) then
                wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0 : ℝ) : ℂ) else 0) = OffDiag := by
      rw [← Finset.sum_sub_distrib]
      have hsub_in : (∑ n₁ ∈ oddSqfDyad N₀, ((∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then
            a n₁ * star (a n₂) * ∑' m : ℕ, if Odd m ∧ Nat.Coprime m (Nat.gcd n₁ n₂) then
              (jacobiSym (m : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0 else 0) -
          (∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then
            a n₁ * star (a n₂) * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ (Nat.gcd n₁ n₂)),
              (jacobiSym (m₀ : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) *
                ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (Nat.gcd n₁ n₂ * ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂))) then
                  wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0 : ℝ) : ℂ) else 0))) =
          ∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then
            a n₁ * star (a n₂) *
              ((∑' m : ℕ, if Odd m ∧ Nat.Coprime m (Nat.gcd n₁ n₂) then
                  (jacobiSym (m : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) * (wSix ((m : ℝ) / (M : ℝ)) : ℂ) else 0) -
               (∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ (Nat.gcd n₁ n₂)),
                  (jacobiSym (m₀ : ℤ) ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) : ℂ) *
                    ((∑' r : ℕ, if Odd r ∧ Nat.Coprime r (Nat.gcd n₁ n₂ * ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂))) then
                      wSix (((m₀ * r ^ 2 : ℕ) : ℝ) / (M : ℝ)) else 0 : ℝ) : ℂ)))
          else 0 := by
        apply Finset.sum_congr rfl; intro n₁ _; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro n₂ _; split_ifs <;> ring
      rw [hsub_in, dyadic_offdiag_bijection hN₀]
      dsimp only [OffDiag]
      apply Finset.sum_congr rfl; intro g hg
      have hg_info : (1 ≤ g ∧ g ≤ N₀ - 1) ∧ Odd g ∧ Squarefree g := by
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hg; exact hg
      apply Finset.sum_congr rfl; intro u₁ hu1; apply Finset.sum_congr rfl; intro u₂ hu2
      by_cases hcop : Nat.Coprime u₁ u₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        have h1 := Finset.mem_filter.mp hu1
        have h2 := Finset.mem_filter.mp hu2
        have hu1_os : Odd u₁ ∧ Squarefree u₁ := by simp only [oddSqf, Finset.mem_filter] at h1; exact h1.1.2
        have hu2_os : Odd u₂ ∧ Squarefree u₂ := by simp only [oddSqf, Finset.mem_filter] at h2; exact h2.1.2
        have hgcd : Nat.gcd (g * u₁) (g * u₂) = g := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
        have hd1 : g * u₁ / g = u₁ := Nat.mul_div_cancel_left u₁ hg_info.1.1
        have hd2 : g * u₂ / g = u₂ := Nat.mul_div_cancel_left u₂ hg_info.1.1
        have hu1_ge2 : 2 ≤ u₁ := by
          by_contra h
          have hu1_le : u₁ ≤ 1 := by omega
          have hmul : g * u₁ ≤ g * 1 := Nat.mul_le_mul_left g hu1_le
          omega
        have hu2_ge2 : 2 ≤ u₂ := by
          by_contra h
          have hu2_le : u₂ ≤ 1 := by omega
          have hmul : g * u₂ ≤ g * 1 := Nat.mul_le_mul_left g hu2_le
          omega
        simp_rw [hgcd, hd1, hd2]
        refine congrArg (a (g * u₁) * star (a (g * u₂)) * ·) ?_
        have hpois := poisson_oddSqf_M3_sub_M4 (K := K) hg_info.2.1 hg_info.2.2 hM hu1_os.1 hu1_os.2 hu2_os.1 hu2_os.2
          hcop h1.2.2.2 h2.2.2.2 (show 2 ≤ u₁ * u₂ from le_trans hu1_ge2 (Nat.le_mul_of_pos_right u₁ (by omega)))
        refine Eq.trans ?_ hpois
        refine congrArg₂ (· - ·) (tsum_congr (fun m => by congr 1))
          (Finset.sum_congr rfl (fun m₀ _ => congrArg _ (by
            rw [Complex.ofReal_tsum]
            exact tsum_congr (fun r => by split_ifs <;> simp))))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop)]
    rw [← hoff_eq]; ring
  -- Take real part of `hsub_C` and bound `‖OffDiag‖`!
  have hreal_bd : M3_full - M4_full ≤ 3 * (M : ℝ) * (∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) + ‖OffDiag‖ := by
    have hre := congrArg Complex.re hsub_C
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre_le : OffDiag.re ≤ ‖OffDiag‖ := Complex.re_le_norm OffDiag
    linarith [hM3_diag_le, hM4_diag_nn]
  -- Bound `‖OffDiag‖` using `fixed_g_offdiag_bound` + `dyadic_Sg_l2_sum_le`!
  set D_max : ℝ := C_div * ((2 * N₀ : ℕ) : ℝ) ^ ((η - δ) / 8)
  have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
  have hD_all : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N₀ → (k.divisors.card : ℝ) ≤ D_max := fun k hk1 hkle =>
    (hdiv_bd k hk1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hkle) (by positivity)) hC_div_pos.le)
  have hOff_bd : ‖OffDiag‖ ≤ C_off * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
    dsimp only [OffDiag]
    refine (norm_sum_le _ _).trans ?_
    have hg_step : ∀ g ∈ oddSqf (N₀ - 1),
        ‖∑ u₁ ∈ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u),
          ∑ u₂ ∈ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u),
            if Nat.Coprime u₁ u₂ then
              a (g * u₁) * star (a (g * u₂)) * (M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ - M4ErrTerm g M K u₁ u₂)
            else 0‖ ≤
        ((4 * (10 : ℝ) ^ 13) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
          (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
        ∑ u ∈ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u), ‖a (g * u)‖ ^ 2 :=
      fun g hg => fixed_g_offdiag_bound hC hδ_pos hδ_le hξ1 hξ2 hD_nn hM hN₀ hM_ge hK_le_real hK_ge hK_le_M hg hD_all hIH a
    have hsum_Sg := dyadic_Sg_l2_sum_le (D_max := D_max) (fun n hn => by
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn; exact hD_all n hn.1.1.1 hn.1.1.2) a
    have hD4 : D_max ^ 4 ≤ (C_div ^ 4 * (2 : ℝ) ^ ((η - δ) / 2)) * (N₀ : ℝ) ^ ((η - δ) / 2) := by
      dsimp only [D_max]; rw [mul_pow, ← Real.rpow_natCast (((2 * N₀ : ℕ) : ℝ) ^ ((η - δ) / 8)) 4,
        ← Real.rpow_mul (by positivity), show ((η - δ) / 8) * (4 : ℕ) = (η - δ) / 2 by push_cast; ring,
        Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hN₀_pos.le]; ring_nf; exact le_rfl
    have hL3 : ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) * (Nat.log 2 M + 1 : ℝ) ≤
        (C_log ^ 3 * (2 : ℝ) ^ ((η - δ) / 3)) * ((N₀ : ℝ) ^ ((η - δ) / 3) * (M : ℝ) ^ ((η - δ) / 6)) := by
      have h1 := hlog_bd (2 * N₀) (by omega)
      have h2 := hlog_bd M hM
      have h1_sq : (Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2 ≤ (C_log * ((2 * N₀ : ℕ) : ℝ) ^ ((η - δ) / 6)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h1_eq : (C_log * ((2 * N₀ : ℕ) : ℝ) ^ ((η - δ) / 6)) ^ 2 =
          C_log ^ 2 * (2 : ℝ) ^ ((η - δ) / 3) * (N₀ : ℝ) ^ ((η - δ) / 3) := by
        rw [mul_pow, ← Real.rpow_natCast (((2 * N₀ : ℕ) : ℝ) ^ ((η - δ) / 6)) 2, ← Real.rpow_mul (by positivity),
          show ((η - δ) / 6) * (2 : ℕ) = (η - δ) / 3 by push_cast; ring,
          Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hN₀_pos.le]; ring
      rw [h1_eq] at h1_sq
      exact (mul_le_mul h1_sq h2 (by positivity) (by positivity)).trans (le_of_eq (by ring))
    have hpow_comb : (N₀ : ℝ) ^ ((η - δ) / 2) * ((N₀ : ℝ) ^ ((η - δ) / 3) * (M : ℝ) ^ ((η - δ) / 6)) *
        (((M * N₀ : ℕ) : ℝ) ^ δ) ≤ (((M * N₀ : ℕ) : ℝ) ^ η) := by
      have hN_pow : (N₀ : ℝ) ^ ((η - δ) / 2) * (N₀ : ℝ) ^ ((η - δ) / 3) ≤ (N₀ : ℝ) ^ (η - δ) := by
        rw [← Real.rpow_add hN₀_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN₀_ge1 (by linarith)
      have hM_pow : (M : ℝ) ^ ((η - δ) / 6) ≤ (M : ℝ) ^ (η - δ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
      have hMN_pow : (N₀ : ℝ) ^ (η - δ) * (M : ℝ) ^ (η - δ) = (((M * N₀ : ℕ) : ℝ) ^ (η - δ)) := by
        rw [Nat.cast_mul, mul_comm (M : ℝ) (N₀ : ℝ), Real.mul_rpow hN₀_pos.le hM_pos.le]
      calc (N₀ : ℝ) ^ ((η - δ) / 2) * ((N₀ : ℝ) ^ ((η - δ) / 3) * (M : ℝ) ^ ((η - δ) / 6)) * (((M * N₀ : ℕ) : ℝ) ^ δ)
          = ((N₀ : ℝ) ^ ((η - δ) / 2) * (N₀ : ℝ) ^ ((η - δ) / 3)) * (M : ℝ) ^ ((η - δ) / 6) * (((M * N₀ : ℕ) : ℝ) ^ δ) := by ring
        _ ≤ (N₀ : ℝ) ^ (η - δ) * (M : ℝ) ^ (η - δ) * (((M * N₀ : ℕ) : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hN_pow hM_pow (by positivity) (by positivity)) (by positivity)
        _ = (((M * N₀ : ℕ) : ℝ) ^ (η - δ)) * (((M * N₀ : ℕ) : ℝ) ^ δ) := by rw [hMN_pow]
        _ = (((M * N₀ : ℕ) : ℝ) ^ η) := by
            rw [← Real.rpow_add (by exact_mod_cast Nat.mul_pos hM hN₀), sub_add_cancel]
    calc ∑ g ∈ oddSqf (N₀ - 1), ‖_‖
        ≤ ∑ g ∈ oddSqf (N₀ - 1), (((4 * (10 : ℝ) ^ 13) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
          ∑ u ∈ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u), ‖a (g * u)‖ ^ 2) :=
          Finset.sum_le_sum hg_step
      _ = ((4 * (10 : ℝ) ^ 13) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
          ∑ g ∈ oddSqf (N₀ - 1), ∑ u ∈ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u), ‖a (g * u)‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((4 * (10 : ℝ) ^ 13) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) * (D_max * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_Sg (by positivity)
      _ = (4 * (10 : ℝ) ^ 13) * C_IH * (D_max ^ 4 * (((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) * (Nat.log 2 M + 1 : ℝ))) *
            (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by ring
      _ ≤ (4 * (10 : ℝ) ^ 13) * C_IH *
            (((C_div ^ 4 * (2 : ℝ) ^ ((η - δ) / 2)) * (N₀ : ℝ) ^ ((η - δ) / 2)) *
              ((C_log ^ 3 * (2 : ℝ) ^ ((η - δ) / 3)) * ((N₀ : ℝ) ^ ((η - δ) / 3) * (M : ℝ) ^ ((η - δ) / 6)))) *
            (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
          have h1 := mul_le_mul hD4 hL3 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)) hM_pos.le)
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ = C_off * ((N₀ : ℝ) ^ ((η - δ) / 2) * ((N₀ : ℝ) ^ ((η - δ) / 3) * (M : ℝ) ^ ((η - δ) / 6)) *
            (((M * N₀ : ℕ) : ℝ) ^ δ)) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by dsimp only [C_off]; ring
      _ ≤ C_off * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_comb (by positivity)) hM_pos.le)
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  -- Combine `hpos_ge`, `hreal_bd`, `hOff_bd`, and `1 ≤ (M * N₀)^η`!
  have hMN_eta_ge1 : (1 : ℝ) ≤ (((M * N₀ : ℕ) : ℝ) ^ η) :=
    Real.one_le_rpow (by exact_mod_cast Nat.mul_pos hM hN₀) (by linarith)
  have hdiag_lift : 3 * (M : ℝ) * (∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) ≤
      3 * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * (∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) := by
    have h1 : 3 * (M : ℝ) ≤ 3 * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) := by
      calc 3 * (M : ℝ) = 3 * 1 * (M : ℝ) := by ring
        _ ≤ 3 * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN_eta_ge1 (by norm_num)) hM_pos.le
    exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hfinal_pre : Real.exp (-4 * Real.pi) * (∑ m ∈ oddSqfDyad M, f m) ≤
      (3 + C_off) * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
    linarith [hpos_ge, hreal_bd, hOff_bd, hdiag_lift]
  have hexp_mul : Real.exp (4 * Real.pi) * Real.exp (-4 * Real.pi) = 1 := by
    rw [← Real.exp_add, show 4 * Real.pi + -4 * Real.pi = 0 by ring, Real.exp_zero]
  calc ∑ m ∈ oddSqfDyad M, f m
      = Real.exp (4 * Real.pi) * (Real.exp (-4 * Real.pi) * ∑ m ∈ oddSqfDyad M, f m) := by
        rw [← mul_assoc, hexp_mul, one_mul]
    _ ≤ Real.exp (4 * Real.pi) * ((3 + C_off) * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hfinal_pre (Real.exp_pos _).le
    _ = _ := by ring

/-- **Main Dyadic Bootstrap Step** (Heath-Brown 1995):
from `QuadSieveBound X Y (C_IH * (X Y)^δ * (X + Y^ξ))` (`1 < ξ ≤ 2`, `0 < δ ≤ 1/2`),
for any `η > δ`, proves the dyadic bound `C' * (M * N₀)^η * M * ‖a‖₂²` whenever `M ≥ 2 * N₀^(2 - 1 / ξ)`. -/
theorem quadSieveBound_dyadic_bootstrap_step {C_IH δ ξ : ℝ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    {η : ℝ} (hδ_lt : δ < η) :
    ∃ C' > 0, ∀ M N₀ : ℕ, 1 ≤ M → 1 ≤ N₀ → (2 : ℝ) * (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ) →
      ∀ a : ℕ → ℂ,
        (∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
          C' * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hflip⟩ := quadSieveBound_dyadic_bootstrap_flipped hC hδ_pos hδ_le hξ1 hξ2 hIH hδ_lt
  refine ⟨2 * C₁, by positivity, fun M N₀ hM hN₀ hM_ge2 a => ?_⟩
  let a1 : ℕ → ℂ := fun n => if n % 4 = 1 then a n else 0
  let a3 : ℕ → ℂ := fun n => if n % 4 = 3 then a n else 0
  have hsplit : ∀ m ∈ oddSqfDyad M,
      (∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)) =
      (∑ n ∈ oddSqfDyad N₀, a1 n * (jacobiSym (m : ℤ) n : ℂ)) +
      (if m % 4 = 1 then (1 : ℂ) else -1) * (∑ n ∈ oddSqfDyad N₀, a3 n * (jacobiSym (m : ℤ) n : ℂ)) := by
    intro m hm
    have hm_odd : Odd m := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hm; exact hm.1.2.1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    have hn_odd : Odd n := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn; exact hn.1.2.1
    have hrec := jacobiSym_reciprocity_mod4 hm_odd hn_odd
    have hmod_n : n % 4 = 1 ∨ n % 4 = 3 := by have := Nat.odd_iff.mp hn_odd; omega
    have hmod_m : m % 4 = 1 ∨ m % 4 = 3 := by have := Nat.odd_iff.mp hm_odd; omega
    dsimp only [a1, a3]
    rcases hmod_n with hn4 | hn4 <;> rcases hmod_m with hm4 | hm4 <;>
      (simp only [hn4, hm4] at hrec ⊢; norm_num at hrec ⊢; rw [hrec]; first | exact Or.inl rfl | (push_cast; ring))
  have hterm : ∀ m ∈ oddSqfDyad M,
      ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      2 * ‖∑ n ∈ oddSqfDyad N₀, a1 n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 +
      2 * ‖∑ n ∈ oddSqfDyad N₀, a3 n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 := by
    intro m hm
    rw [hsplit m hm]
    have h1 := norm_add_le (∑ n ∈ oddSqfDyad N₀, a1 n * (jacobiSym (m : ℤ) n : ℂ))
      ((if m % 4 = 1 then (1 : ℂ) else -1) * ∑ n ∈ oddSqfDyad N₀, a3 n * (jacobiSym (m : ℤ) n : ℂ))
    have hsgn : ‖if m % 4 = 1 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
    rw [norm_mul, hsgn, one_mul] at h1
    have h2 : ‖_‖ ^ 2 ≤ (‖∑ n ∈ oddSqfDyad N₀, a1 n * (jacobiSym (m : ℤ) n : ℂ)‖ +
        ‖∑ n ∈ oddSqfDyad N₀, a3 n * (jacobiSym (m : ℤ) n : ℂ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖∑ n ∈ oddSqfDyad N₀, a1 n * (jacobiSym (m : ℤ) n : ℂ)‖ -
      ‖∑ n ∈ oddSqfDyad N₀, a3 n * (jacobiSym (m : ℤ) n : ℂ)‖)]
  have hnorm_split : (∑ n ∈ oddSqfDyad N₀, ‖a1 n‖ ^ 2) + (∑ n ∈ oddSqfDyad N₀, ‖a3 n‖ ^ 2) =
      ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    have hn_odd : Odd n := by simp only [oddSqfDyad, oddSqf, Finset.mem_filter] at hn; exact hn.1.2.1
    have hmod_n : n % 4 = 1 ∨ n % 4 = 3 := by have := Nat.odd_iff.mp hn_odd; omega
    dsimp only [a1, a3]
    rcases hmod_n with hn4 | hn4 <;> simp [hn4]
  have hA1 := hflip M N₀ hM hN₀ hM_ge2 a1
  have hA3 := hflip M N₀ hM hN₀ hM_ge2 a3
  calc ∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2
      ≤ ∑ m ∈ oddSqfDyad M, (2 * ‖∑ n ∈ oddSqfDyad N₀, a1 n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2 +
          2 * ‖∑ n ∈ oddSqfDyad N₀, a3 n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2) := Finset.sum_le_sum hterm
    _ = 2 * (∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N₀, a1 n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2) +
        2 * (∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N₀, a3 n * (jacobiSym (m : ℤ) n : ℂ)‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (C₁ * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a1 n‖ ^ 2) +
        2 * (C₁ * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a3 n‖ ^ 2) := by linarith
    _ = 2 * C₁ * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) *
        ((∑ n ∈ oddSqfDyad N₀, ‖a1 n‖ ^ 2) + ∑ n ∈ oddSqfDyad N₀, ‖a3 n‖ ^ 2) := by ring
    _ = 2 * C₁ * (((M * N₀ : ℕ) : ℝ) ^ η) * (M : ℝ) * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by rw [hnorm_split]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

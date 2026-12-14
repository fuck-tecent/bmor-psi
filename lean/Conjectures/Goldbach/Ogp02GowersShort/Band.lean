import Conjectures.Goldbach.Ogp02GowersShort.Progressions

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

/- The range of primes has adjustable lower and upper cutoffs. -/
def initialPrimes (t : ℝ) : Finset ℕ := (Icc 2 ⌊Real.exp t⌋₊).filter Nat.Prime

def band (D : ℝ) := initialPrimes (D ^ 24) \ initialPrimes D

def mass (D : ℝ) := ∑ p ∈ band D, 1 / (p : ℝ)

theorem band_mem {D : ℝ} {p : ℕ} (hp : p ∈ band D) :
    p.Prime ∧ Real.exp D < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (D ^ 24) := by
  obtain ⟨ht, hb⟩ := mem_sdiff.mp hp
  obtain ⟨ht, hp'⟩ := mem_filter.mp ht
  obtain ⟨h₂, hu⟩ := mem_Icc.mp ht
  refine ⟨hp', ?_, (Nat.le_floor_iff (Real.exp_pos _).le).mp hu⟩
  by_contra! hn
  exact hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂, Nat.le_floor hn⟩, hp'⟩)

theorem band_size (D : ℝ) : ((band D).card : ℝ) ≤ Real.exp (D ^ 24) := by
  have h : band D ⊆ Ioc 0 ⌊Real.exp (D ^ 24)⌋₊ := by
    intro p hp
    obtain ⟨h, -, hu⟩ := band_mem hp
    exact mem_Ioc.mpr ⟨h.pos, Nat.le_floor hu⟩
  have hc := card_le_card h
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)

theorem mass_estimate : ∃ d : ℝ, 128 ≤ d ∧ ∀ D : ℝ, d ≤ D →
    12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2 := by
  obtain ⟨M, C, _, h⟩ := OAI.JointDickman.primeReciprocalMertensInput
  refine ⟨max 128 C, le_max_left _ _, ?_⟩
  intro D hD
  obtain ⟨hd, hc⟩ := max_le_iff.mp hD
  have h1 : 1 ≤ D := by linarith
  have hl : 1 ≤ Real.log D := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_three])
  have hm : ∀ t : ℝ, D ≤ t →
      |(∑ p ∈ initialPrimes t, 1 / (p : ℝ)) - Real.log t - M| ≤ 1 := by
    intro t ht
    have hh := h (Real.exp t) (by linarith [Real.add_one_le_exp t])
    rw [Real.log_exp] at hh
    exact hh.trans ((div_le_one (by linarith : 0 < t)).mpr (hc.trans ht))
  have h24 := le_self_pow₀ h1 (by decide : (24 : ℕ) ≠ 0)
  have hsub : initialPrimes D ⊆ initialPrimes (D ^ 24) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr h24)))
  have hL := abs_le.mp (hm D le_rfl)
  have hR := hm _ h24
  rw [Real.log_pow] at hR
  norm_num only at hR
  have hR' := abs_le.mp hR
  unfold mass band
  rw [sum_sdiff_eq_sub hsub]
  constructor
  · linarith
  · nlinarith [Real.log_le_self (by linarith : 0 ≤ D)]

theorem mass_nonneg (D : ℝ) : 0 ≤ mass D := by
  unfold mass
  exact sum_nonneg fun _ _ => by positivity

theorem sieve_product {D : ℝ} (hd : 128 ≤ D) (h : 12 * Real.log D ≤ mass D) :
    (∏ p ∈ band D, (1 - 1 / (p : ℝ))) ≤ 1 / D ^ 12 := by
  calc
    _ ≤ ∏ p ∈ band D, Real.exp (-(1 / (p : ℝ))) := by
      apply prod_le_prod₀
      · intro p hp
        have hf : (2 : ℝ) ≤ p := by exact_mod_cast (band_mem hp).1.two_le
        exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))
      · intro p _
        linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (-(mass D)) := by rw [← Real.exp_sum, sum_neg_distrib]; rfl
    _ ≤ Real.exp (-(Real.log (D ^ 12))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, Real.log_pow]
      norm_num
      exact h
    _ = _ := by
      have : 0 < D := by linarith
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem reserve {D : ℝ} (hd : 128 ≤ D) {i j : ℕ} (hij : i < j) :
    128 * D ^ i ≤ D ^ j := by
  have h : 1 ≤ D := by linarith
  calc
    _ ≤ D ^ i * D := by rw [mul_comm]; gcongr
    _ = D ^ (i + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h hij

theorem sieve_tail {D : ℝ} (hd : 128 ≤ D) {m : ℕ} (hm : D ^ 3 ≤ (m : ℝ))
    (hmass : mass D ≤ D ^ 2) :
    ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ) ≤ 1 / D ^ 12 := by
  have h0 : 0 < D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hs := mass_nonneg D
  have he : (2 : ℝ) ^ (2 * m) *
      ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ)
        ≤ Real.exp (2 * mass D) := by
    rw [mul_sum]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * mass D)
      ((band D).card + 1))
    refine le_trans (b := ∑ j ∈ Ioc (2 * m) (band D).card,
        (2 * mass D) ^ j / (j.factorial : ℝ)) (sum_le_sum fun j hj => ?_) ?_
    · rw [mul_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mem_Ioc.mp hj).1.le)
        (by positivity)) (by positivity)
    · refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr
        (Nat.lt_succ_of_le (mem_Ioc.mp hj).2)) (fun _ _ _ => by positivity)
  have ht : Real.exp (2 * mass D) * D ^ 12 ≤ (2 : ℝ) ^ (2 * m) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < D ^ 12), ← Real.exp_add,
      ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (2 * m)), Real.exp_le_exp,
      Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_self h0.le, le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0),
      reserve hd (by decide : (2 : ℕ) < 3),
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m)]
  exact (le_div_iff₀' (by positivity : 0 < (2 : ℝ) ^ (2 * m))).mpr he |>.trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rwa [one_mul]))

theorem sieve_rounding {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X) (hl : D ^ 50 ≤ Real.log X)
    {m : ℕ} (hm : (m : ℝ) ≤ D ^ 4) :
    ∑ j ∈ Icc 0 (2 * m), ((band D).card.choose j : ℝ) ≤ X / D ^ 12 := by
  have h0 : 0 < D := by linarith
  have hr : ∀ j ∈ Icc 0 (2 * m), ((band D).card.choose j : ℝ) ≤ Real.exp (D ^ 29) := by
    intro j hj
    have hjm : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (mem_Icc.mp hj).2
    calc
      _ ≤ ((band D).card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow _ _
      _ ≤ Real.exp (D ^ 24) ^ j := pow_le_pow_left₀ (by positivity) (band_size _) _
      _ = Real.exp (j * D ^ 24) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ 2 * D ^ 4 by linarith)
          (show (0 : ℝ) ≤ D ^ 24 by positivity), reserve hd (by decide : (28 : ℕ) < 29),
          (show 0 ≤ D ^ 28 by positivity)]
  calc
    _ ≤ ∑ _j ∈ Icc 0 (2 * m), Real.exp (D ^ 29) := sum_le_sum hr
    _ = (2 * (m : ℝ) + 1) * Real.exp (D ^ 29) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero]
      push_cast
      rfl
    _ ≤ Real.exp (D ^ 5) * Real.exp (D ^ 29) := by
      gcongr
      linarith [reserve hd (by decide : (4 : ℕ) < 5), Real.add_one_le_exp (D ^ 5)]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), ← Real.exp_add,
        ← Real.exp_log (by positivity : (0 : ℝ) < D ^ 12), ← Real.exp_add,
        ← Real.le_log_iff_exp_le hx, Real.log_pow]
      push_cast
      linarith [reserve hd (by decide : (29 : ℕ) < 50), reserve hd (by decide : (5 : ℕ) < 29),
        reserve hd (by decide : (1 : ℕ) < 5), Real.log_le_self h0.le]

end OGPWindow.High

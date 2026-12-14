import Conjectures.Goldbach.Anon03Single.AsIDefs

/-!
Small moduli. The rough factors of the scale affect neither the coprimality
condition nor divisibility by a small modulus. Their two signed sums are
therefore evaluated before taking absolute values.
-/

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

namespace ASingle.TI

private lemma cop_rough {z W h n d : ℕ} (hn : 1 ≤ n) (hnz : n ≤ z)
    (hd : d ∈ rough z W h) : n.Coprime d := by
  refine ChowlaCore.coprime_of_isSmooth_isRough ⟨hn, ?_⟩ (mem_filter.mp hd).2.2
  exact fun q hq => (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)).trans hnz

private lemma amp_factor {z S W h p r : ℕ} (hp : p.Prime) (hpz : p ≤ z)
    (hr : 1 ≤ r) (hrz : r ≤ z) :
    amp z S W h p r =
      (∑ s ∈ smooth z S h, ∑ e ∈ smooth z S h,
        if p.Coprime (s * e) ∧ r ∣ s * e then
          (liouville s : ℝ) * (moebius e : ℝ) / ((s : ℝ) * e) else 0) * roughD z W h ^ 2 := by
  simp only [amp, box, sum_product]
  rw [sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [sq, roughD, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hpa := cop_rough hp.pos hpz ha
  have hpb := cop_rough hp.pos hpz hb
  have hra := cop_rough hr hrz ha
  have hrb := cop_rough hr hrz hb
  have hcop : p.Coprime (s * e * a * b) ↔ p.Coprime (s * e) := by
    constructor
    · exact fun hc => hc.coprime_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)
    · exact fun hc => (hc.mul_right hpa).mul_right hpb
  simp only [scale, wt, Nat.cast_mul, hcop, hrb.dvd_mul_right, hra.dvd_mul_right]
  split_ifs <;> ring

private lemma harmonic_sub {X : ℕ} (hX : 1 ≤ X) {P : Finset ℕ} (hP : P ⊆ Icc 1 X) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ Lg X :=
  (sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => by positivity).trans
    (ChowlaCore.harmonic_sum_le X hX)

lemma amp_small {z S W h X p r : ℕ} (hX : 1 ≤ X) (hS : S ≤ X)
    (hp : p.Prime) (hpz : p ≤ z) (hr : 1 ≤ r) (hrz : r ≤ z) :
    |amp z S W h p r| ≤ Lg X ^ 2 * |roughD z W h| ^ 2 := by
  have hsub : smooth z S h ⊆ Icc 1 X := by
    intro s hs
    have hs' := mem_Icc.mp (mem_filter.mp hs).1
    exact mem_Icc.mpr ⟨hs'.1, hs'.2.trans hS⟩
  rw [amp_factor hp hpz hr hrz, abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
    (harmonic_sub hX hsub) 2)
  rw [sq, sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  split
  · rw [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (s : ℝ) * e by positivity),
      div_mul_div_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (ChowlaLiouvilleTypeI.abs_liouville_real_le_one s)
      (by exact_mod_cast abs_moebius_le_one (n := e)) (abs_nonneg _) zero_le_one
  · rw [abs_zero]
    positivity

private lemma small_rc {r R : ℕ} (hr : 1 ≤ r) (hrR : r ≤ R) (v : ℕ) :
    |rc r v| ≤ (R : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ r.divisors, (R : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      split
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        exact (mul_le_of_le_one_left (Nat.cast_nonneg d)
          (by exact_mod_cast abs_moebius_le_one (n := r / d))).trans
          (Nat.cast_le.mpr ((Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hrR))
      · rw [abs_zero]
        exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.card_divisors_le_self r).trans hrR)) (Nat.cast_nonneg _)

lemma bil_small {z S W h X R : ℕ} (hX : 1 ≤ X) (hS : S ≤ X) (hR : R ≤ z)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hpX : P ⊆ Icc 1 X)
    (σ G : ℕ → ℂ) (hσ : ∀ n, ‖σ n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ‖bil X h P σ G (big 0 R (amp z S W h) h)‖ ≤
      (X : ℝ) * Lg X ^ 3 * (R : ℝ) ^ 3 * |roughD z W h| ^ 2 := by
  let B := Lg X ^ 2 * |roughD z W h| ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hbig (p : ℕ) (hp : p ∈ P) (t : ℕ) :
      |big 0 R (amp z S W h) h p t| ≤ B * (R : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ Ioc 0 R, B * (R : ℝ) ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
        obtain ⟨hr0, hrR⟩ := mem_Ioc.mp hr
        rw [abs_mul]
        exact mul_le_mul (amp_small hX hS (hP p hp).1 (hP p hp).2 hr0 (hrR.trans hR))
          (small_rc hr0 hrR _) (abs_nonneg _) hB
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]; ring
  calc
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ)) * ((X : ℝ) * (B * (R : ℝ) ^ 3)) := by
      refine norm_sum_le_of_le P fun p hp => ?_
      have hend : (endpt X h p : ℝ) ≤ X / (p : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (hP p hp).1.pos)]
        exact_mod_cast (Nat.div_mul_le_self (X - 1 - h) p).trans (by omega : X - 1 - h ≤ X)
      calc
        _ ≤ ∑ _ ∈ Icc 1 (endpt X h p), B * (R : ℝ) ^ 3 := by
          refine norm_sum_le_of_le _ fun t _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsg : ‖σ p‖ * ‖G t‖ ≤ 1 := by
            simpa using mul_le_mul (hσ p) (hG t) (norm_nonneg _) zero_le_one
          exact (mul_le_of_le_one_left (abs_nonneg _) hsg).trans (hbig p hp t)
        _ = (endpt X h p : ℝ) * (B * (R : ℝ) ^ 3) := by
          simp [Nat.card_Icc]
        _ ≤ X / (p : ℝ) * (B * (R : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hend (by positivity)
        _ = _ := by ring
    _ ≤ Lg X * ((X : ℝ) * (B * (R : ℝ) ^ 3)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (harmonic_sub hX hpX) (by positivity)
    _ = _ := by unfold B; ring

end ASingle.TI

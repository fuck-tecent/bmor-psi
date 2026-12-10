import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIb

/-! Block (c) (owner KTc): the terms of `T₃(F)` with `(d r, N) > 1` are negligible:
then the prime `q = (N - d r)/a` divides `N` and exceeds `√N`, so it is unique, `d r` takes
at most `|S|` values, each with at most `2√N` factorisations. -/

namespace KcSec10.TypeI

open Finset
open Classical

/-- The divisor function is at most twice the square root.  Copied from the verified
main-branch module `Conjectures.Goldbach.BlueType2B2B3RootStep` (`card_divisors_le_two_sqrt`). -/
theorem card_divisors_le_two_sqrt' (g : ℕ) : (g.divisors.card : ℝ) ≤ 2 * Real.sqrt g := by
  let small := g.divisors.filter (fun d => d * d ≤ g)
  have cover : g.divisors ⊆ small ∪ small.image (fun d => g / d) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have gne : g ≠ 0 := Nat.ne_zero_of_mem_divisors hd
    by_cases hsmall : d * d ≤ g
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hsmall⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨g / d, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdg, gne⟩
      · have hprod : d * (g / d) = g := Nat.mul_div_cancel' hdg
        have hlt : g / d < d := by
          by_contra hcon
          have : d * d ≤ d * (g / d) := Nat.mul_le_mul_left d (not_lt.mp hcon)
          omega
        calc g / d * (g / d) ≤ d * (g / d) := Nat.mul_le_mul_right _ hlt.le
          _ = g := hprod
      · exact Nat.div_div_self hdg gne
  have smallCard : small.card ≤ Nat.sqrt g := by
    have sub : small ⊆ Icc 1 (Nat.sqrt g) := by
      intro d hd
      obtain ⟨hdiv, hsq⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, Nat.le_sqrt.mpr hsq⟩
    simpa using card_le_card sub
  have total : g.divisors.card ≤ 2 * Nat.sqrt g := by
    calc g.divisors.card ≤ (small ∪ small.image (fun d => g / d)).card := card_le_card cover
      _ ≤ small.card + (small.image (fun d => g / d)).card := card_union_le _ _
      _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
      _ ≤ 2 * Nat.sqrt g := by omega
  calc (g.divisors.card : ℝ) ≤ ((2 * Nat.sqrt g : ℕ) : ℝ) := by exact_mod_cast total
    _ = 2 * (Nat.sqrt g : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt g := mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

/-- At most one prime factor of `N` exceeds `√N`. -/
theorem card_big_primeFactors (N : ℕ) :
    (N.primeFactors.filter (fun q : ℕ => Real.sqrt N < (q : ℝ))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hne
  obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
  obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
  have hN : N ≠ 0 := (Nat.mem_primeFactors.mp hp1).2.2
  have hcop : Nat.Coprime p q :=
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp1) (Nat.prime_of_mem_primeFactors hq1)).mpr hne
  have hdvd : p * q ∣ N := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp1)
    (Nat.dvd_of_mem_primeFactors hq1)
  have hle : ((p * q : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h0 := Real.sqrt_nonneg (N : ℝ)
  push_cast at hle
  nlinarith

theorem cV_norm_le (V₀ : ℝ) (r : ℕ) : ‖cV V₀ r‖ ≤ Real.log (r : ℝ) := by
  unfold cV
  rw [← ArithmeticFunction.vonMangoldt_sum]
  calc ‖∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V₀ < (ℓ : ℝ)),
        ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)‖
      ≤ ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V₀ < (ℓ : ℝ)),
        ‖((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V₀ < (ℓ : ℝ)), ArithmeticFunction.vonMangoldt ℓ := by
        refine sum_congr rfl fun ℓ _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ∑ ℓ ∈ r.divisors, ArithmeticFunction.vonMangoldt ℓ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem rz_norm_le (z : ℝ) (n : ℕ) : ‖Rz z n‖ ≤ 1 := by
  unfold Rz; split_ifs <;> simp

theorem fcells_norm_le (N : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ) (v : ℕ) :
    ‖Fcells N S J v‖ ≤ S.card * Real.log (N : ℝ) := by
  unfold Fcells
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ S.filter _, ‖((Real.log (((N - v) / a : ℕ) : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ a ∈ S.filter (fun a => v ≤ N ∧ a ∣ N - v ∧ Nat.Prime ((N - v) / a) ∧
          (J a).1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (J a).2), Real.log (N : ℝ) := by
        refine sum_le_sum fun a ha => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
        have hq := (mem_filter.mp ha).2.2.2.1
        exact Real.log_le_log (by exact_mod_cast hq.pos)
          (by exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    _ ≤ ∑ a ∈ S, Real.log (N : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => Real.log_natCast_nonneg N)
    _ = S.card * Real.log (N : ℝ) := by rw [sum_const, nsmul_eq_mul]

/-- The terms of `T₃` with `(d r, N) > 1`. -/
theorem t3_sub_t3cop_le (z : ℝ) (N U V : ℕ) (V₀ : ℝ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ)
    (hS0 : ∀ a ∈ S, 0 < a) (hcopA : ∀ a ∈ S, Nat.Coprime a N)
    (hq : ∀ a ∈ S, Real.sqrt N * a < (N : ℝ) - (J a).2) :
    ‖T3 z N U V V₀ (Fcells N S J) - T3cop z N U V V₀ (Fcells N S J)‖ ≤
      (S.card : ℝ) * (2 * Real.sqrt N) * (Real.log (N : ℝ) * (S.card * Real.log (N : ℝ))) := by
  set L := Real.log (N : ℝ)
  set Q := N.primeFactors.filter (fun q : ℕ => Real.sqrt N < (q : ℝ))
  set W := (S ×ˢ Q).image (fun x => N - x.1 * x.2)
  set D := W.biUnion (fun v => v.divisorsAntidiagonal)
  set f : ℕ → ℕ → ℂ := fun d r =>
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * Rz z d * cV V₀ r * Rz z r * Fcells N S J (d * r)
  have hdiff : T3 z N U V V₀ (Fcells N S J) - T3cop z N U V V₀ (Fcells N S J) =
      ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (V + 1) N,
        (if Nat.Coprime d N ∧ Nat.Coprime r N then 0 else f d r) := by
    unfold T3 T3cop
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp [f]
  -- a bad pair lies in `D`
  have hbad : ∀ d r, 1 ≤ d → 1 ≤ r → ¬ (Nat.Coprime d N ∧ Nat.Coprime r N) → f d r ≠ 0 →
      (d, r) ∈ D := by
    intro d r hd hr hc hf
    have hF : Fcells N S J (d * r) ≠ 0 := by
      intro h; apply hf; simp [f, h]
    obtain ⟨a, ha, haP⟩ : ∃ a ∈ S, d * r ≤ N ∧ a ∣ N - d * r ∧ Nat.Prime ((N - d * r) / a) ∧
        (J a).1 ≤ ((d * r : ℕ) : ℝ) ∧ ((d * r : ℕ) : ℝ) ≤ (J a).2 := by
      by_contra hno
      push Not at hno
      apply hF
      unfold Fcells
      refine sum_eq_zero fun a ha => ?_
      obtain ⟨haS, h1, h2, h3, h4, h5⟩ := mem_filter.mp ha
      exact absurd h5 (not_le.mpr (hno a haS h1 h2 h3 h4))
    obtain ⟨hle, hdvd, hprime, _, hy⟩ := haP
    set q := (N - d * r) / a
    have hNq : N - d * r = a * q := (Nat.mul_div_cancel' hdvd).symm
    -- a prime common to `d r` and `N`
    have hcop' : ¬ Nat.Coprime (d * r) N := by
      intro h; exact hc ⟨Nat.Coprime.coprime_mul_right h, Nat.Coprime.coprime_mul_left h⟩
    obtain ⟨ℓ, hℓ, hℓ1, hℓ2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop'
    have hℓaq : ℓ ∣ a * q := by
      rw [← hNq]; exact Nat.dvd_sub hℓ2 hℓ1
    have hℓq : ℓ ∣ q := by
      rcases (Nat.Prime.dvd_mul hℓ).mp hℓaq with h | h
      · have hc1 : Nat.Coprime ℓ N := Nat.Coprime.coprime_dvd_left h (hcopA a ha)
        have h1 : ℓ ∣ Nat.gcd ℓ N := Nat.dvd_gcd dvd_rfl hℓ2
        rw [Nat.Coprime.gcd_eq_one hc1] at h1
        exact absurd (Nat.eq_one_of_dvd_one h1) hℓ.ne_one
      · exact h
    have hℓeq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hprime).mp hℓq
    have hqN : q ∣ N := hℓeq ▸ hℓ2
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hle; omega
      · exact h
    have hqbig : Real.sqrt N < (q : ℝ) := by
      have ha0 : (0 : ℝ) < a := by exact_mod_cast hS0 a ha
      have h1 : ((N - d * r : ℕ) : ℝ) = (N : ℝ) - ((d * r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]
      have h2 : ((N - d * r : ℕ) : ℝ) = (a : ℝ) * q := by rw [hNq]; push_cast; ring
      have h3 := hq a ha
      by_contra hcon
      push Not at hcon
      have : (a : ℝ) * q ≤ Real.sqrt N * a := by nlinarith
      linarith
    have hqQ : q ∈ Q := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hqN, hNpos.ne'⟩, hqbig⟩
    have hvW : d * r ∈ W := mem_image.mpr ⟨(a, q), mem_product.mpr ⟨ha, hqQ⟩, by simp only; omega⟩
    refine mem_biUnion.mpr ⟨d * r, hvW, ?_⟩
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨rfl, by positivity⟩
  -- the bound
  have hB : ∀ d ∈ Icc (U + 1) N, ∀ r ∈ Icc (V + 1) N,
      ‖(if Nat.Coprime d N ∧ Nat.Coprime r N then 0 else f d r)‖ ≤
        if (d, r) ∈ D then L * (S.card * L) else 0 := by
    intro d hd r hr
    have hd1 : 1 ≤ d := by have := (mem_Icc.mp hd).1; omega
    have hr1 : 1 ≤ r := by have := (mem_Icc.mp hr).1; omega
    by_cases hc : Nat.Coprime d N ∧ Nat.Coprime r N
    · rw [if_pos hc, norm_zero]; split_ifs <;> positivity
    · rw [if_neg hc]
      by_cases hD : (d, r) ∈ D
      · rw [if_pos hD]
        have hcv : ‖cV V₀ r‖ ≤ L := (cV_norm_le V₀ r).trans
          (Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast (mem_Icc.mp hr).2))
        calc ‖f d r‖ = ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ‖Rz z d‖ * ‖cV V₀ r‖ *
              ‖Rz z r‖ * ‖Fcells N S J (d * r)‖ := by simp only [f, norm_mul]
          _ ≤ 1 * 1 * L * 1 * (S.card * L) := by
              gcongr
              · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
              · exact rz_norm_le z d
              · exact rz_norm_le z r
              · exact fcells_norm_le N S J _
          _ = L * (S.card * L) := by ring
      · rw [if_neg hD]
        by_contra hne
        apply hD
        refine hbad d r hd1 hr1 hc ?_
        intro h0; apply hne; simp [h0]
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg N
  have hcardD : (D.card : ℝ) ≤ (S.card : ℝ) * (2 * Real.sqrt N) := by
    have h1 : D.card ≤ ∑ v ∈ W, v.divisorsAntidiagonal.card := card_biUnion_le
    have h2 : ∀ v ∈ W, (v.divisorsAntidiagonal.card : ℝ) ≤ 2 * Real.sqrt N := by
      intro v hv
      rw [← Nat.map_div_right_divisors, card_map]
      refine (card_divisors_le_two_sqrt' v).trans ?_
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      gcongr
      exact_mod_cast Nat.sub_le _ _
    have h3 : (W.card : ℝ) ≤ S.card := by
      have : W.card ≤ S.card * Q.card := card_image_le.trans (by rw [card_product])
      have hQ := card_big_primeFactors N
      have : W.card ≤ S.card := le_trans this (by nlinarith)
      exact_mod_cast this
    calc (D.card : ℝ) ≤ ((∑ v ∈ W, v.divisorsAntidiagonal.card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ∑ v ∈ W, (v.divisorsAntidiagonal.card : ℝ) := by push_cast; rfl
      _ ≤ ∑ v ∈ W, 2 * Real.sqrt N := sum_le_sum h2
      _ = W.card * (2 * Real.sqrt N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S.card * (2 * Real.sqrt N) := by gcongr
  rw [hdiff]
  calc ‖∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (V + 1) N,
        (if Nat.Coprime d N ∧ Nat.Coprime r N then 0 else f d r)‖
      ≤ ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (V + 1) N,
        ‖(if Nat.Coprime d N ∧ Nat.Coprime r N then 0 else f d r)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun d _ => norm_sum_le _ _)
    _ ≤ ∑ d ∈ Icc (U + 1) N, ∑ r ∈ Icc (V + 1) N,
        (if (d, r) ∈ D then L * (S.card * L) else 0) :=
        sum_le_sum fun d hd => sum_le_sum fun r hr => hB d hd r hr
    _ = ∑ x ∈ Icc (U + 1) N ×ˢ Icc (V + 1) N, (if x ∈ D then L * (S.card * L) else 0) := by
        rw [sum_product]
    _ = ((Icc (U + 1) N ×ˢ Icc (V + 1) N) ∩ D).card * (L * (S.card * L)) := by
        rw [sum_ite_mem, sum_const, nsmul_eq_mul]
    _ ≤ D.card * (L * (S.card * L)) := by
        gcongr
        exact inter_subset_right
    _ ≤ (S.card : ℝ) * (2 * Real.sqrt N) * (L * (S.card * L)) := by gcongr

end KcSec10.TypeI

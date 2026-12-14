import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamTailsFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamFourierFI

/-!
# Friedlander–Iwaniec 1998 Type II Dispersion: Good-`t₀` Gaussian Swap & Bad-Pair Tails

Provides the exact algebraic swap and bad-pair tail bounds for good congruence classes
`t₀ ∈ range (p^2)` in the single-prime enlarging-moduli seam proof:

1. `seam_sign_d_cancel`: when `a₁ % 4 = a₂ % 4` (both odd), the `d % 4`-dependent sign in
   `jacobiSym_seam_pair_flip` cancels identically to `+1` for every odd `d`.
2. `seam_good_t0_gaussian_upper`: replaces `1_{d ∈ [D, 2D)}` by `2 exp(-(log(d/D))^2)` on
   `oddSqf (2 L^2)` (`p ∤ d`) and separates the `z2Det = 0` diagonal.
3. `IsGoodSeamPair` & `seam_good_t0_bad_pairs_bound`: bounds all bad pairs summed over all
   `t₀ ∈ range (p^2)` (times `2 p^2`), including `p^3 ∣ z2Det`, using
   `sum_pairs_dvd_divisors_pow_le`, `card_pairs_z2Det_eq_le`, and Cauchy–Schwarz.
4. `seam_good_pair_swap_bound`: exact swap `d ↦ r = q_odd / d` on each good pair using
   `jacobiSym_seam_pair_flip`, `seam_sign_d_cancel`, `sum_moebius_sq_divisors_eq_ite_seam`,
   and Möbius detection of `Coprime g (q_odd / r)`, restricting `r = m'^2 * r_sf` to
   `[R_small, R_hi]` up to `≤ τ(|Δ|) * exp(-(log W)^2)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

/-! ### Section 1: Exact Cancellation of `d % 4` Sign When `a₁ % 4 = a₂ % 4` -/

lemma seam_sign_single_eq {a : ℤ} (ha : Odd a.natAbs) {d : ℕ} (hd : Odd d) :
    jacobiSym (intSign a) d * (if a.natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1) =
      if a % 4 = 3 ∧ d % 4 = 3 then -1 else 1 := by
  have ha_ne : a ≠ 0 := by intro h0; rw [h0] at ha; simp at ha
  have ha2 : a.natAbs % 2 = 1 := Nat.odd_iff.mp ha
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp hd
  have hm1 : jacobiSym (-1 : ℤ) d = if d % 4 = 3 then -1 else 1 := by
    rw [jacobiSym.at_neg_one hd]
    rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with h1 | h3
    · rw [if_neg (by omega)]; exact ZMod.χ₄_nat_one_mod_four h1
    · rw [if_pos h3]; exact ZMod.χ₄_nat_three_mod_four h3
  by_cases hd3 : d % 4 = 3
  · simp only [hd3, and_true]
    by_cases hpos : 0 < a
    · have hsgn : intSign a = 1 := by unfold intSign; rw [if_pos (by omega)]
      have hna : (a.natAbs : ℤ) = a := by omega
      rw [hsgn, jacobiSym.one_left, one_mul]
      by_cases h3 : a.natAbs % 4 = 3
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
    · have hneg : a < 0 := by omega
      have hsgn : intSign a = -1 := by unfold intSign; rw [if_neg (by omega)]
      have hna : (a.natAbs : ℤ) = -a := by omega
      rw [hsgn, hm1, if_pos hd3]
      rcases (by omega : a.natAbs % 4 = 1 ∨ a.natAbs % 4 = 3) with h1 | h3
      · have ham : a % 4 = 3 := by omega
        rw [if_neg (by omega), if_pos ham]; norm_num
      · have ham : a % 4 = 1 := by omega
        rw [if_pos h3, if_neg (by omega)]; norm_num
  · simp only [hd3, and_false, ↓reduceIte, mul_one]
    by_cases hneg : a < 0
    · have hsgn : intSign a = -1 := by unfold intSign; rw [if_neg (by omega)]
      rw [hsgn, hm1, if_neg hd3]
    · have hsgn : intSign a = 1 := by unfold intSign; rw [if_pos (by omega)]
      rw [hsgn, jacobiSym.one_left]

/-- When `a₁ % 4 = a₂ % 4` (both odd), the `d % 4`-dependent sign in `jacobiSym_seam_pair_flip`
equals `+1` for every odd `d`. -/
theorem seam_sign_d_cancel {a₁ a₂ : ℤ} (ha₁ : Odd a₁.natAbs) (ha₂ : Odd a₂.natAbs)
    (hmod4 : a₁ % 4 = a₂ % 4) {d : ℕ} (hd : Odd d) :
    (jacobiSym (intSign a₁) d * (if a₁.natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1)) *
    (jacobiSym (intSign a₂) d * (if a₂.natAbs % 4 = 3 ∧ d % 4 = 3 then (-1 : ℤ) else 1)) = 1 := by
  rw [seam_sign_single_eq ha₁ hd, seam_sign_single_eq ha₂ hd, hmod4]
  split_ifs <;> norm_num

/-! ### Section 2: Good-`t₀` Gaussian Upper Weight & Diagonal Separation -/

lemma exp_neg_sq_log_div_ge_half {D d : ℕ} (hD : 1 ≤ D) (hd_lo : D ≤ d) (hd_hi : d ≤ 2 * D - 1) :
    (1 / 2 : ℝ) ≤ Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ (d : ℝ) / (D : ℝ) := (one_le_div hDpos).mpr (by exact_mod_cast hd_lo)
  have h2 : (d : ℝ) / (D : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hDpos]
    have : d ≤ 2 * D := by omega
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log ((d : ℝ) / (D : ℝ)) := Real.log_nonneg h1
  have hlog_le : Real.log ((d : ℝ) / (D : ℝ)) ≤ Real.log 2 := Real.log_le_log (by linarith) h2
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hsq_le : Real.log ((d : ℝ) / (D : ℝ)) ^ 2 ≤ Real.log 2 := by
    have h1' : Real.log ((d : ℝ) / (D : ℝ)) ^ 2 ≤ Real.log 2 ^ 2 := by nlinarith
    have h2' : Real.log 2 ^ 2 ≤ Real.log 2 := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    linarith
  have hneg : -Real.log 2 ≤ -(Real.log ((d : ℝ) / (D : ℝ)) ^ 2) := by linarith
  calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    _ ≤ Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) := Real.exp_le_exp.mpr hneg

/-- Gaussian upper bound + diagonal separation for a single `t₀`:
replaces `d ∈ oddSqfDyadicDiv D T_τ, p ∤ d` by `2 exp(-(log(d/D))^2)` on `oddSqf (2 L^2)` (`p ∤ d`)
and bounds the `z2Det = 0` diagonal using a cutoff `W ≥ 1`. -/
theorem seam_good_t0_gaussian_upper {L D T_τ p : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D) (hD2L : 2 * D ≤ 2 * L ^ 2)
    {W : ℝ} (hW : 1 ≤ W) {S : Finset (ℤ × ℤ)} (hS : S ⊆ boxPrimOdd L)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      4 * (S.card : ℝ) * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
      2 * ‖∑ z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0),
        α z.1 * starRingEnd ℂ (α z.2) *
          ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
            ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
              (jacobiSym (z.1.1 * z.2.1) d : ℂ)‖ := by
  set Dsub := (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d)
  set Dall := (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d)
  have hsub : Dsub ⊆ Dall := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hnp⟩
    simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hd_mem
    refine Finset.mem_filter.mpr ⟨?_, hnp⟩
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd_mem.1.1.1, by omega⟩, hd_mem.1.2.1, hd_mem.1.2.2⟩
  let A : ℕ → ℝ := fun d => ∑ t ∈ Finset.range d,
    ‖∑ ab ∈ S, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2
  have hAnn : ∀ d, 0 ≤ A d := fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgauss_le : (∑ d ∈ Dsub, A d) ≤
      2 * ∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) * A d := by
    rw [Finset.mul_sum]
    have h1 : (∑ d ∈ Dsub, A d) ≤ ∑ d ∈ Dsub, 2 * (Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) * A d) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hd_mem := (Finset.mem_filter.mp hd).1
      simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hd_mem
      have hge := exp_neg_sq_log_div_ge_half hD hd_mem.2.1 hd_mem.1.1.2
      nlinarith [hAnn d]
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by
      have := hAnn d; positivity))
  have hexp : ((∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) * A d : ℝ) : ℂ) =
      ∑ z ∈ S ×ˢ S, α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (z.1.1 * z.2.1) d : ℂ) := by
    rw [Complex.ofReal_sum]
    have h1 : ∀ d ∈ Dall,
        ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) * A d : ℝ) : ℂ) =
        ∑ z ∈ S ×ˢ S, if (d : ℤ) ∣ z2Det z.1 z.2 then
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
            (α z.1 * starRingEnd ℂ (α z.2) * (jacobiSym (z.1.1 * z.2.1) d : ℂ))
        else 0 := fun d hd => by
      have hd1 : 1 ≤ d := by
        have h := (Finset.mem_filter.mp hd).1
        simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1.1
      rw [Complex.ofReal_mul, jacobi_line_l2_eq_pair_sum hd1 S α, ← Finset.sum_product' (s := S) (t := S), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => by split_ifs <;> simp)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_filter (p := fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2)]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  have hsplit : (∑ z ∈ S ×ˢ S, α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (z.1.1 * z.2.1) d : ℂ)) =
      (∑ z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 = 0), α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (z.1.1 * z.2.1) d : ℂ)) +
      (∑ z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0), α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (z.1.1 * z.2.1) d : ℂ)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsum_exp : (∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2))) ≤
      (D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) := by
    let Dlo := Dall.filter (fun d : ℕ => (d : ℝ) ≤ (D : ℝ) * W)
    let Dhi := Dall.filter (fun d : ℕ => ¬ (d : ℝ) ≤ (D : ℝ) * W)
    have hsplit_d : (∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2))) =
        (∑ d ∈ Dlo, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2))) +
        (∑ d ∈ Dhi, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2))) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1; ext d; simp only [Dlo, Dhi, Finset.mem_union, Finset.mem_filter]; tauto
    have h1 : (∑ d ∈ Dlo, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2))) ≤ (D : ℝ) * W := by
      have hcard_le : (Dlo.card : ℝ) ≤ (D : ℝ) * W := by
        have hsub1 : Dlo ⊆ Finset.Icc 1 (Nat.floor ((D : ℝ) * W)) := by
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdA, hdW⟩
          have h1' : 1 ≤ d := by
            have := (Finset.mem_filter.mp hdA).1
            simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1
          exact Finset.mem_Icc.mpr ⟨h1', Nat.le_floor hdW⟩
        have hc : Dlo.card ≤ Nat.floor ((D : ℝ) * W) :=
          (Finset.card_le_card hsub1).trans (by rw [Nat.card_Icc]; omega)
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
      calc _ ≤ ∑ _d ∈ Dlo, (1 : ℝ) :=
            Finset.sum_le_sum (fun d _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.log ((d : ℝ) / (D : ℝ)))]))
        _ = (Dlo.card : ℝ) := by simp
        _ ≤ (D : ℝ) * W := hcard_le
    have h2 : (∑ d ∈ Dhi, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2))) ≤
        2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) := by
      have hcard_all : (Dhi.card : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
        have hsub2 : Dhi ⊆ Finset.Icc 1 (2 * L ^ 2) := by
          intro d hd
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
          simp only [oddSqf, Finset.mem_filter] at this; exact this.1
        have hc : Dhi.card ≤ 2 * L ^ 2 :=
          (Finset.card_le_card hsub2).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast hc
      calc _ ≤ ∑ _d ∈ Dhi, Real.exp (-(Real.log W ^ 2)) :=
            Finset.sum_le_sum (fun d hd => by
              have hgt : (D : ℝ) * W < (d : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hd).2
              have hdiv : W < (d : ℝ) / (D : ℝ) := (lt_div_iff₀ (by positivity : (0 : ℝ) < (D : ℝ))).mpr (by linarith)
              have hlog_ge : Real.log W ≤ Real.log ((d : ℝ) / (D : ℝ)) :=
                Real.log_le_log (by linarith) hdiv.le
              have hsq : Real.log W ^ 2 ≤ Real.log ((d : ℝ) / (D : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Real.log_nonneg hW) hlog_ge 2
              exact Real.exp_le_exp.mpr (by linarith))
        _ = (Dhi.card : ℝ) * Real.exp (-(Real.log W ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_all (Real.exp_nonneg _)
    linarith
  have hdiag_card : ((S ×ˢ S).filter (fun z => z2Det z.1 z.2 = 0)).card ≤ 2 * S.card := by
    have hsub0 : (S ×ˢ S).filter (fun z => z2Det z.1 z.2 = 0) ⊆
        S.image (fun z => (z, z)) ∪ S.image (fun z => (z, (-z.1, -z.2))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpr, hdet0⟩
      rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
      have hp1 := (Finset.mem_filter.mp (hS hz1)).2
      have hp2 := (Finset.mem_filter.mp (hS hz2)).2
      have hcop1 : IsCoprime p.1.1 p.1.2 := Int.isCoprime_iff_gcd_eq_one.mpr hp1.1
      have hcop2 : IsCoprime p.2.1 p.2.2 := Int.isCoprime_iff_gcd_eq_one.mpr hp2.1
      have hdet_eq : p.1.1 * p.2.2 = p.1.2 * p.2.1 := by unfold z2Det at hdet0; linarith
      have hd12 : p.1.1 ∣ p.2.1 := hcop1.dvd_of_dvd_mul_left ⟨p.2.2, by linarith⟩
      have hd21 : p.2.1 ∣ p.1.1 := hcop2.dvd_of_dvd_mul_left ⟨p.1.2, by linarith⟩
      have ha1_ne : p.1.1 ≠ 0 := by intro h0; rw [h0] at hp1; simp at hp1
      rcases Int.associated_iff.mp (associated_of_dvd_dvd hd21 hd12) with heq | hneg
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨p.1, hz1, ?_⟩
        have hb : p.2.2 = p.1.2 := mul_left_cancel₀ ha1_ne (by rw [hdet_eq, heq]; ring)
        exact Prod.ext rfl (Prod.ext heq.symm hb.symm)
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨p.1, hz1, ?_⟩
        have hb : p.2.2 = -p.1.2 := mul_left_cancel₀ ha1_ne (by rw [hdet_eq, hneg]; ring)
        exact Prod.ext rfl (Prod.ext (by linarith) (by linarith))
    calc _ ≤ _ := Finset.card_le_card hsub0
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * S.card := by ring
  have hdiag_norm : ‖∑ z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 = 0), α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (z.1.1 * z.2.1) d : ℂ)‖ ≤
      2 * (S.card : ℝ) * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 = 0),
        ‖α z.1 * starRingEnd ℂ (α z.2) *
          ∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
            ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
              (jacobiSym (z.1.1 * z.2.1) d : ℂ)‖ ≤
          (D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) := by
      intro z _
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have hα12 : ‖α z.1‖ * ‖α z.2‖ ≤ 1 := by
        have h1 := hα z.1; have h2 := hα z.2; nlinarith [norm_nonneg (α z.1), norm_nonneg (α z.2)]
      have hinner : ‖∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
            ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
              (jacobiSym (z.1.1 * z.2.1) d : ℂ)‖ ≤
          ∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ d ∈ Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2),
                Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) :=
              Finset.sum_le_sum (fun d _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_intCast]
                have hj : |(jacobiSym (z.1.1 * z.2.1) d : ℝ)| ≤ 1 := by
                  rcases jacobiSym.trichotomy (z.1.1 * z.2.1) d with h | h | h <;> (rw [h]; norm_num)
                nlinarith [Real.exp_nonneg (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2))])
          _ ≤ ∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Real.exp_nonneg _)
      calc ‖α z.1‖ * ‖α z.2‖ * ‖∑ d ∈ Dall.filter _, _‖
          ≤ 1 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) :=
            mul_le_mul hα12 (hinner.trans hsum_exp) (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    calc _ ≤ ∑ _z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 = 0),
              ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) := Finset.sum_le_sum hterm
      _ = (((S ×ˢ S).filter (fun z => z2Det z.1 z.2 = 0)).card : ℝ) *
            ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (S.card : ℝ)) * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_card) (by positivity)
  have hall_nn : 0 ≤ ∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) * A d :=
    Finset.sum_nonneg (fun d _ => mul_nonneg (Real.exp_nonneg _) (hAnn d))
  have hall_le : (∑ d ∈ Dall, Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) * A d) ≤
      2 * (S.card : ℝ) * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
      ‖∑ z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0), α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (z.1.1 * z.2.1) d : ℂ)‖ := by
    rw [← Real.norm_of_nonneg hall_nn, ← Complex.norm_real, hexp, hsplit]
    have hfilt_eq : ∀ z : (ℤ × ℤ) × (ℤ × ℤ),
        Dall.filter (fun d : ℕ => (d : ℤ) ∣ z2Det z.1 z.2) =
        (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2) := fun z => by
      dsimp only [Dall]; ext d; simp [Finset.mem_filter, and_assoc]
    simp_rw [hfilt_eq]
    exact (norm_add_le _ _).trans (add_le_add (by simpa only [← hfilt_eq] using hdiag_norm) le_rfl)
  linarith [hgauss_le, hall_le]

/-! ### Section 3: Good-Pair Predicate & Bad-Pair Tail Bounds Across All `t₀` -/

/-- A pair `(z₁, z₂) ∈ B_t t₀ × B_t t₀` is good for the seam swap when `z2Det z₁ z₂ ≠ 0`,
`¬ (p^3 ∣ z2Det z₁ z₂)`, `g = gcd(|z₁.1|, |z₂.1|) ≤ G_bad`, `2^e ≤ E_bad`, `τ(|z2Det|) ≤ T_bad`,
`Δ_cut ≤ |z2Det| / g`, and `q_odd = (|z2Det| / g) / (2^e * p^2)` has no square divisor `s^2` with `s > B_sq`. -/
def IsGoodSeamPair (p G_bad E_bad B_sq T_bad Δ_cut : ℕ) (z₁ z₂ : ℤ × ℤ) : Prop :=
  let Δ := (z2Det z₁ z₂).natAbs
  let g := Nat.gcd z₁.1.natAbs z₂.1.natAbs
  let q_nat := Δ / g
  let e := q_nat.factorization 2
  let q_odd := q_nat / (2 ^ e * p ^ 2)
  z2Det z₁ z₂ ≠ 0 ∧ ¬ (p ^ 3 ∣ Δ) ∧ g ≤ G_bad ∧ 2 ^ e ≤ E_bad ∧ Δ.divisors.card ≤ T_bad ∧
    Δ_cut ≤ q_nat ∧ (∀ s : ℕ, B_sq < s → ¬ (s ^ 2 ∣ q_odd))

/-- Counting points `z ∈ [-L, L]^2 ∩ Λ(p^2, t₀)` with `g ∣ z.1` (`1 ≤ g ≤ L`, `p^2 ≤ L`):
at most `9 * L^2 / (g * p^2)`. -/
lemma card_congLattice_re_dvd_le {L p g : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p) (hp2L : p ^ 2 ≤ L)
    (hg : 1 ≤ g) (hgL : g ≤ L) (t₀ : ℕ) :
    (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z => InCongLattice (p ^ 2) t₀ z ∧ (g : ℤ) ∣ z.1)).card : ℝ) ≤
      9 * (L : ℝ) ^ 2 / ((g : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by
  set S := (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    (fun z => InCongLattice (p ^ 2) t₀ z ∧ (g : ℤ) ∣ z.1)
  set A_g := (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun a => (g : ℤ) ∣ a)
  have hfib : S.card = ∑ a ∈ A_g,
      ((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun b => ((p ^ 2 : ℕ) : ℤ) ∣ (b - (t₀ : ℤ) * a))).card := by
    have h1 : S = A_g.biUnion (fun a => ((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun b => ((p ^ 2 : ℕ) : ℤ) ∣ (b - (t₀ : ℤ) * a))).image (fun b => (a, b))) := by
      refine Finset.ext (fun z => ?_)
      rcases z with ⟨a, b⟩
      constructor
      · intro hz
        rcases Finset.mem_filter.mp hz with ⟨hpr, hL0, hga⟩
        rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hga⟩,
          Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hL0⟩, rfl⟩⟩
      · intro hz
        rcases Finset.mem_biUnion.mp hz with ⟨a', ha', hb'⟩
        rcases Finset.mem_filter.mp ha' with ⟨haI, hga⟩
        rcases Finset.mem_image.mp hb' with ⟨b', hb'f, heq⟩
        rcases Finset.mem_filter.mp hb'f with ⟨hbI, hL0⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haI, hbI⟩, hL0, hga⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2))
    · intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hcard_A : (A_g.card : ℝ) ≤ 3 * (L : ℝ) / (g : ℝ) := by
    set K := L / g
    have hsub : A_g ⊆ (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k => k * (g : ℤ)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haI, ⟨k, hk⟩⟩
      have ha_abs := Finset.mem_Icc.mp haI
      have h1 : g * k.natAbs = a.natAbs := by
        have := congr_arg Int.natAbs hk; simpa [Int.natAbs_mul] using this.symm
      have hk_le : k.natAbs ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by linarith⟩
    have hc : A_g.card ≤ 2 * K + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Int.card_Icc]; omega))
    have hR : (A_g.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast hc
    have hKg : (K : ℝ) ≤ (L : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self L g
    have h1g : (1 : ℝ) ≤ (L : ℝ) / (g : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hgL)
    have h3g : 3 * ((L : ℝ) / (g : ℝ)) = 3 * (L : ℝ) / (g : ℝ) := by ring
    linarith
  have hcard_b : ∀ a : ℤ,
      (((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun b => ((p ^ 2 : ℕ) : ℤ) ∣ (b - (t₀ : ℤ) * a))).card : ℝ) ≤
        3 * (L : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
    intro a
    set Q := p ^ 2
    have hQ1 : 1 ≤ Q := one_le_pow₀ hp
    set T := (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun b => (Q : ℤ) ∣ (b - (t₀ : ℤ) * a))
    by_cases hne : T.Nonempty
    · set bmin := T.min' hne
      have hbmin_mem := Finset.mem_filter.mp (Finset.min'_mem T hne)
      have hbminI := Finset.mem_Icc.mp hbmin_mem.1
      set K := 2 * L / Q
      have hsub' : T ⊆ (Finset.Icc 0 K).image (fun k : ℕ => bmin + (k : ℤ) * (Q : ℤ)) := by
        intro b hb
        have hge : bmin ≤ b := Finset.min'_le T b hb
        rcases Finset.mem_filter.mp hb with ⟨hbI, hbd⟩
        have hbI' := Finset.mem_Icc.mp hbI
        have hdiff : (Q : ℤ) ∣ (b - bmin) := by
          have hid : b - bmin = (b - (t₀ : ℤ) * a) - (bmin - (t₀ : ℤ) * a) := by ring
          rw [hid]; exact dvd_sub hbd hbmin_mem.2
        rcases hdiff with ⟨k, hk⟩
        have hk_nn : 0 ≤ k := by nlinarith [Nat.cast_pos (α := ℤ).mpr (by omega : 0 < Q)]
        have hk_nat : k.toNat * Q = (b - bmin).natAbs := by
          have h1 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
          have h2 := congr_arg Int.natAbs hk
          rw [← h1, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, mul_comm] at h2
          exact h2.symm
        have hk_le : k.toNat ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        refine Finset.mem_image.mpr ⟨k.toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk_le⟩, ?_⟩
        have h1 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
        rw [h1]; linarith
      have hc' : T.card ≤ K + 1 :=
        (Finset.card_le_card hsub').trans (Finset.card_image_le.trans (by rw [Nat.card_Icc]; simp))
      have hR' : (T.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hc'
      have hKQ : (K : ℝ) ≤ 2 * (L : ℝ) / (Q : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (2 * L) Q
      have h1Q : (1 : ℝ) ≤ (L : ℝ) / (Q : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hp2L)
      have h3Q : 2 * (L : ℝ) / (Q : ℝ) + (L : ℝ) / (Q : ℝ) = 3 * (L : ℝ) / (Q : ℝ) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  rw [hfib, Nat.cast_sum]
  calc (∑ a ∈ A_g, (((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun b => ((p ^ 2 : ℕ) : ℤ) ∣ (b - (t₀ : ℤ) * a))).card : ℝ))
      ≤ ∑ _a ∈ A_g, (3 * (L : ℝ) / ((p ^ 2 : ℕ) : ℝ)) := Finset.sum_le_sum (fun a _ => hcard_b a)
    _ = (A_g.card : ℝ) * (3 * (L : ℝ) / ((p ^ 2 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (L : ℝ) / (g : ℝ)) * (3 * (L : ℝ) / ((p ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_A (by positivity)
    _ = 9 * (L : ℝ) ^ 2 / ((g : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by ring

set_option maxHeartbeats 400000 in
/-- Tail bound over ALL bad pairs `(z₁, z₂)` failing `IsGoodSeamPair` across ALL `t₀ ∈ range (p^2)`
(multiplied by `2 * p^2`), saving a power of `L` in every single bad condition! -/
theorem seam_good_t0_bad_pairs_bound {L p G_bad E_bad B_sq T_bad Δ_cut : ℕ}
    (hL : 1 ≤ L) (hp : p.Prime) (hp_odd : Odd p) (hp2L : p ^ 2 ≤ L)
    (hG : 1 ≤ G_bad) (hE : 1 ≤ E_bad) (hBsq : 1 ≤ B_sq) (hT : 1 ≤ T_bad)
    (hΔ_ge : p ^ 2 ≤ G_bad * Δ_cut) (hΔ_le : G_bad * Δ_cut ≤ 2 * L ^ 2) :
    let B_t : ℕ → Finset (ℤ × ℤ) := fun t₀ =>
      ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)
    2 * ((p ^ 2 : ℕ) : ℝ) *
      (∑ t₀ ∈ Finset.range (p ^ 2),
        ∑ z ∈ ((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2)),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      2400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (G_bad : ℝ) +
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (T_bad : ℝ) +
      720 * (L : ℝ) ^ 2 * ((G_bad : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 +
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (E_bad : ℝ) +
      4000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B_sq : ℝ) +
      2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ) := by
  dsimp only
  let B_t : ℕ → Finset (ℤ × ℤ) := fun t₀ =>
    ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2_pos : 0 < p ^ 2 := by have := hp.pos; positivity
  have hp2_le : p ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have hlog_nn : 0 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h12 : (1 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
    linarith [Real.log_nonneg h12]
  have hdisj : Set.PairwiseDisjoint (Finset.range (p ^ 2) : Set ℕ)
      (fun t₀ => (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hz1).1).1
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hz2).1).1
    have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hu := existsUnique_t0_mod_prime_sq hp (b := z.1.2) hnd
    exact hne (hu.unique ⟨Finset.mem_coe.mp ht₁, (Finset.mem_filter.mp h1).2⟩
      ⟨Finset.mem_coe.mp ht₂, (Finset.mem_filter.mp h2).2⟩)
  set U_all := (Finset.range (p ^ 2)).biUnion (fun t₀ => (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0))
  have hU_sub : U_all ⊆ ((boxPrimOdd L) ×ˢ (boxPrimOdd L)).filter
      (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧ (z2Det z.1 z.2).natAbs ≤ 2 * L ^ 2) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨t₀, _, hz_t⟩
    rcases Finset.mem_filter.mp hz_t with ⟨hpr, hne⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have hB1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1
    have hB2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1
    have hL1 := (Finset.mem_filter.mp hz1).2
    have hL2 := (Finset.mem_filter.mp hz2).2
    have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 := by
      have hid : z2Det z.1 z.2 = z.1.1 * (z.2.2 - (t₀ : ℤ) * z.2.1) - z.2.1 * (z.1.2 - (t₀ : ℤ) * z.1.1) := by
        unfold z2Det; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hL2 _) (dvd_mul_of_dvd_right hL1 _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB1, hB2⟩, hne, hdvd,
      z2Det_natAbs_le_of_mem_boxPrimOdd hB1 hB2⟩
  have hU_mom2 : (∑ z ∈ U_all, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) ≤
      2160 * ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hU_sub
      (f := fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) (fun _ _ _ => sq_nonneg _)
    have h2 := sum_pairs_dvd_divisors_pow_le (L := L) (q := p ^ 2) (M_cap := 2 * L ^ 2) 2 hL (by omega) hp2_le Finset.Subset.rfl
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h2
    have htau_p2 : ((p ^ 2).divisors.card : ℝ) ≤ 3 := by
      have hcard : (p ^ 2).divisors.card = 3 := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      exact_mod_cast hcard.le
    have hdiv_le : ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (2 * L ^ 2) (p ^ 2)
    have hlog_le : Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
      have hpos1 : (0 : ℝ) < ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hp2_le hp2_pos
      have hle2 : ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by exact_mod_cast Nat.div_le_self (2 * L ^ 2) (p ^ 2)
      linarith [Real.log_le_log hpos1 hle2]
    have hlog_nn1 : 0 ≤ Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1 := by
      have h1' : (1 : ℝ) ≤ ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hp2_le hp2_pos
      linarith [Real.log_nonneg h1']
    calc _ ≤ _ := h1.trans h2
      _ ≤ 120 * (L : ℝ) ^ 2 * (3 : ℝ) ^ 2 *
            ((2 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4) := by gcongr
      _ = 2160 * ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by ring
  have hCS_sub : ∀ (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (M : ℝ), S ⊆ U_all → (S.card : ℝ) ≤ M → 0 ≤ M →
      2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ S, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
        94 * (p : ℝ) * Real.sqrt M * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
    intro S M hSU hSc hMnn
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hle_sqrt : (∑ z ∈ S, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
        Real.sqrt (S.card : ℝ) * Real.sqrt (∑ z ∈ U_all, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) := by
      have hsub_s := Finset.sum_le_sum_of_subset_of_nonneg hSU
        (f := fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) (fun _ _ _ => sq_nonneg _)
      have h1 : (∑ z ∈ S, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
          Real.sqrt ((S.card : ℝ) * ∑ z ∈ S, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) :=
        Real.le_sqrt_of_sq_le hcs
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact h1.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsub_s (Nat.cast_nonneg _)))
    have hs2 : Real.sqrt (∑ z ∈ U_all, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2) ≤
        47 * ((L : ℝ) ^ 2 / (p : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
      refine (Real.sqrt_le_sqrt hU_mom2).trans ?_
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hsq : (47 * ((L : ℝ) ^ 2 / (p : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2) ^ 2 =
          2209 * ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by ring
      rw [hsq]
      have : 0 ≤ ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 := by positivity
      linarith
    have hs1 : Real.sqrt (S.card : ℝ) ≤ Real.sqrt M := Real.sqrt_le_sqrt hSc
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ S, _)
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * (Real.sqrt M * (47 * ((L : ℝ) ^ 2 / (p : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hle_sqrt.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
      _ = 94 * (p : ℝ) * Real.sqrt M * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
          push_cast; field_simp [hp_pos.ne']; ring
  -- Helper: count pairs in `boxPrimOdd L × boxPrimOdd L` with `q ∣ Δ ≠ 0`: `≤ 240 * L^4 / q`
  have hcard_dvd : ∀ q : ℕ, 1 ≤ q →
      ((((boxPrimOdd L ×ˢ boxPrimOdd L).filter
        (fun z => z2Det z.1 z.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det z.1 z.2)).card : ℝ)) ≤ 240 * (L : ℝ) ^ 4 / (q : ℝ) := by
    intro q hq1
    set S0 := (boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det z.1 z.2)
    have hsub_u : S0 ⊆ (Finset.Icc 1 (2 * L ^ 2 / q)).biUnion
        (fun m => (boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z => (z2Det z.1 z.2).natAbs = q * m)) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hpr, hne, hdvd⟩
      rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
      have hdn : q ∣ (z2Det z.1 z.2).natAbs := Int.natCast_dvd.mp hdvd
      have hpos := Int.natAbs_pos.mpr hne
      have hle := z2Det_natAbs_le_of_mem_boxPrimOdd hz1 hz2
      refine Finset.mem_biUnion.mpr ⟨(z2Det z.1 z.2).natAbs / q,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hdn) (by omega), Nat.div_le_div_right hle⟩,
        Finset.mem_filter.mpr ⟨hpr, (Nat.mul_div_cancel' hdn).symm⟩⟩
    have hcN : S0.card ≤ (2 * L ^ 2 / q) * (120 * L ^ 2) := by
      calc S0.card ≤ _ := Finset.card_le_card hsub_u
        _ ≤ ∑ m ∈ Finset.Icc 1 (2 * L ^ 2 / q),
              ((boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z => (z2Det z.1 z.2).natAbs = q * m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 (2 * L ^ 2 / q), (120 * L ^ 2) :=
            Finset.sum_le_sum (fun m _ => card_pairs_z2Det_eq_le hL Finset.Subset.rfl)
        _ = _ := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    have hcR : (S0.card : ℝ) ≤ ((2 * L ^ 2 / q : ℕ) : ℝ) * (120 * (L : ℝ) ^ 2) := by exact_mod_cast hcN
    have hdiv : ((2 * L ^ 2 / q : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (q : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (2 * L ^ 2) q
    calc (S0.card : ℝ) ≤ (2 * (L : ℝ) ^ 2 / (q : ℝ)) * (120 * (L : ℝ) ^ 2) :=
          hcR.trans (mul_le_mul_of_nonneg_right hdiv (by positivity))
      _ = 240 * (L : ℝ) ^ 4 / (q : ℝ) := by ring
  let U_g := U_all.filter (fun z => G_bad < Nat.gcd z.1.1.natAbs z.2.1.natAbs)
  let U_T := U_all.filter (fun z => T_bad < (z2Det z.1 z.2).natAbs.divisors.card)
  let U_Δ := U_all.filter (fun z => Nat.gcd z.1.1.natAbs z.2.1.natAbs ≤ G_bad ∧
      (z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs < Δ_cut)
  let U_e := U_all.filter (fun z => E_bad < 2 ^ (((z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs).factorization 2))
  let U_s := U_all.filter (fun z => ∃ s : ℕ, B_sq < s ∧
      s ^ 2 ∣ (((z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs) /
        (2 ^ (((z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs).factorization 2) * p ^ 2)))
  let U_p3 := U_all.filter (fun z => p ^ 3 ∣ (z2Det z.1 z.2).natAbs)
  have hbad_union :
      (∑ t₀ ∈ Finset.range (p ^ 2),
        ∑ z ∈ ((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2)),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      (∑ z ∈ U_g, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) +
      (∑ z ∈ U_T, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) +
      (∑ z ∈ U_Δ, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) +
      (∑ z ∈ U_e, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) +
      (∑ z ∈ U_s, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) +
      (∑ z ∈ U_p3, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) := by
    have hrew : (∑ t₀ ∈ Finset.range (p ^ 2),
        ∑ z ∈ ((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2)),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) =
        ∑ z ∈ U_all.filter (fun z => ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := by
      have hbi : U_all.filter (fun z => ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2) =
          (Finset.range (p ^ 2)).biUnion (fun t₀ =>
            (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2)) := by
        ext z; simp only [U_all, Finset.mem_filter, Finset.mem_biUnion]; constructor
        · rintro ⟨⟨t₀, ht₀, hzt, hne⟩, hng⟩; exact ⟨t₀, ht₀, hzt, hne, hng⟩
        · rintro ⟨t₀, ht₀, hzt, hne, hng⟩; exact ⟨⟨t₀, ht₀, hzt, hne⟩, hng⟩
      rw [hbi, Finset.sum_biUnion]
      intro t₁ ht₁ t₂ ht₂ hne
      have hd := hdisj ht₁ ht₂ hne
      rw [Function.onFun, Finset.disjoint_left] at hd ⊢
      intro z hz1 hz2
      exact hd (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz1).1, (Finset.mem_filter.mp hz1).2.1⟩)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz2).1, (Finset.mem_filter.mp hz2).2.1⟩)
    rw [hrew]
    have hsub6 : U_all.filter (fun z => ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2) ⊆
        U_g ∪ U_T ∪ U_Δ ∪ U_e ∪ U_s ∪ U_p3 := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzU, hng⟩
      have hne : z2Det z.1 z.2 ≠ 0 := (Finset.mem_filter.mp (hU_sub hzU)).2.1
      unfold IsGoodSeamPair at hng; dsimp only at hng
      by_cases hp3 : p ^ 3 ∣ (z2Det z.1 z.2).natAbs
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzU, hp3⟩)
      apply Finset.mem_union_left
      by_cases hg : G_bad < Nat.gcd z.1.1.natAbs z.2.1.natAbs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hzU, hg⟩))))
      by_cases hT' : T_bad < (z2Det z.1 z.2).natAbs.divisors.card
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hzU, hT'⟩))))
      by_cases hΔ' : (z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs < Δ_cut
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hzU, by omega, hΔ'⟩)))
      by_cases he' : E_bad < 2 ^ (((z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs).factorization 2)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzU, he'⟩))
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hzU, ?_⟩
      by_contra hns; push_neg at hns
      exact hng ⟨hne, hp3, by omega, by omega, by omega, by omega, hns⟩
    have hunion_le : ∀ (A B : Finset ((ℤ × ℤ) × (ℤ × ℤ))),
        (∑ z ∈ A ∪ B, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
        (∑ z ∈ A, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) + (∑ z ∈ B, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) := by
      intro A B
      have hiu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ))
      have hnn : 0 ≤ ∑ z ∈ A ∩ B, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    calc _ ≤ ∑ z ∈ U_g ∪ U_T ∪ U_Δ ∪ U_e ∪ U_s ∪ U_p3, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub6 (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := by
          have h0 := hunion_le (U_g ∪ U_T ∪ U_Δ ∪ U_e ∪ U_s) U_p3
          have h1 := hunion_le (U_g ∪ U_T ∪ U_Δ ∪ U_e) U_s
          have h2 := hunion_le (U_g ∪ U_T ∪ U_Δ) U_e
          have h3 := hunion_le (U_g ∪ U_T) U_Δ
          have h4 := hunion_le U_g U_T
          linarith
  -- 1. `U_g`
  have hUg_bound : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_g, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      2400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (G_bad : ℝ) := by
    have hcard : (U_g.card : ℝ) ≤ 162 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (G_bad : ℝ)) := by
      have hsub : U_g ⊆ (Finset.range (p ^ 2)).biUnion (fun t₀ =>
          (Finset.Icc (G_bad + 1) L).biUnion (fun g =>
            let Sg := (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
              (fun z => InCongLattice (p ^ 2) t₀ z ∧ (g : ℤ) ∣ z.1)
            Sg ×ˢ Sg)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzU, hgt⟩
        rcases Finset.mem_biUnion.mp hzU with ⟨t₀, ht₀, hz_t⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hz_t).1 with ⟨hz1, hz2⟩
        set g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
        have hg_leL : g ≤ L := by
          have hbox := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1).1
          have ha1 := Finset.mem_Icc.mp hbox.1
          have ha1_pos : 0 < z.1.1.natAbs := by
            have hodd := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1).2.2
            rcases hodd with ⟨k, hk⟩; omega
          exact (Nat.gcd_le_left _ ha1_pos).trans (by omega)
        refine Finset.mem_biUnion.mpr ⟨t₀, ht₀, Finset.mem_biUnion.mpr ⟨g, Finset.mem_Icc.mpr ⟨by omega, hg_leL⟩, ?_⟩⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1).1,
            (Finset.mem_filter.mp hz1).2, Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1).1,
            (Finset.mem_filter.mp hz2).2, Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)⟩⟩
      have hcardN : U_g.card ≤ ∑ t₀ ∈ Finset.range (p ^ 2), ∑ g ∈ Finset.Icc (G_bad + 1) L,
          (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun z => InCongLattice (p ^ 2) t₀ z ∧ (g : ℤ) ∣ z.1)).card) ^ 2 := by
        calc U_g.card ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ t₀ ∈ Finset.range (p ^ 2), _ := Finset.card_biUnion_le
          _ ≤ ∑ t₀ ∈ Finset.range (p ^ 2), ∑ g ∈ Finset.Icc (G_bad + 1) L, _ :=
              Finset.sum_le_sum (fun t₀ _ => Finset.card_biUnion_le.trans
                (Finset.sum_le_sum (fun g _ => le_of_eq ((Finset.card_product _ _).trans (sq _).symm))))
      have hcardR : (U_g.card : ℝ) ≤ ∑ t₀ ∈ Finset.range (p ^ 2), ∑ g ∈ Finset.Icc (G_bad + 1) L,
          (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun z => InCongLattice (p ^ 2) t₀ z ∧ (g : ℤ) ∣ z.1)).card : ℝ) ^ 2 := by exact_mod_cast hcardN
      have hinv2 : (∑ g ∈ Finset.Icc (G_bad + 1) L, (1 : ℝ) / (g : ℝ) ^ 2) ≤ 2 / (G_bad : ℝ) := by
        have h1 : (∑ g ∈ Finset.Icc (G_bad + 1) L, (1 : ℝ) / (g : ℝ) ^ 2) ≤
            ∑ g ∈ Finset.Ioc G_bad (max G_bad L), (1 : ℝ) / (g : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by
            rcases Finset.mem_Icc.mp hg with ⟨h1, h2⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, h2.trans (le_max_right _ _)⟩) (fun _ _ _ => by positivity)
        exact h1.trans (sum_inv_sq_Ioc_le hG)
      have hper_t0 : ∀ t₀ ∈ Finset.range (p ^ 2),
          (∑ g ∈ Finset.Icc (G_bad + 1) L,
            (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
              (fun z => InCongLattice (p ^ 2) t₀ z ∧ (g : ℤ) ∣ z.1)).card : ℝ) ^ 2) ≤
          162 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ)) := by
        intro t₀ _
        calc _ ≤ ∑ g ∈ Finset.Icc (G_bad + 1) L, (9 * (L : ℝ) ^ 2 / ((g : ℝ) * ((p ^ 2 : ℕ) : ℝ))) ^ 2 :=
              Finset.sum_le_sum (fun g hg => by
                rcases Finset.mem_Icc.mp hg with ⟨hg1, hg2⟩
                exact pow_le_pow_left₀ (Nat.cast_nonneg _)
                  (card_congLattice_re_dvd_le hL hp.one_lt.le hp2L (by omega) hg2 t₀) 2)
          _ = (81 * (L : ℝ) ^ 4 / ((p ^ 2 : ℕ) : ℝ) ^ 2) * ∑ g ∈ Finset.Icc (G_bad + 1) L, (1 : ℝ) / (g : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun g _ => by ring)
          _ ≤ (81 * (L : ℝ) ^ 4 / ((p ^ 2 : ℕ) : ℝ) ^ 2) * (2 / (G_bad : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = 162 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ)) := by ring
      calc (U_g.card : ℝ)
          ≤ ∑ _t₀ ∈ Finset.range (p ^ 2), 162 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ)) :=
            hcardR.trans (Finset.sum_le_sum hper_t0)
        _ = ((p ^ 2 : ℕ) : ℝ) * (162 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 162 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (G_bad : ℝ)) := by
            push_cast; field_simp [hp_pos.ne']
    have hcs := hCS_sub U_g (162 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (G_bad : ℝ))) (Finset.filter_subset _ _) hcard (by positivity)
    have hsq : Real.sqrt (162 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (G_bad : ℝ))) ≤
        13 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (G_bad : ℝ)) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hGpos : (0 : ℝ) < (G_bad : ℝ) := by positivity
      have hsqG : Real.sqrt (G_bad : ℝ) ^ 2 = (G_bad : ℝ) := Real.sq_sqrt hGpos.le
      calc 162 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (G_bad : ℝ))
          ≤ 169 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (G_bad : ℝ)) := by gcongr; norm_num
        _ = (13 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (G_bad : ℝ))) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, hsqG]; ring
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_g, _)
        ≤ 94 * (p : ℝ) * (13 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (G_bad : ℝ))) *
            (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by refine hcs.trans ?_; gcongr
      _ = 1222 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (G_bad : ℝ) := by
          field_simp [hp_pos.ne']; ring
      _ ≤ 2400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (G_bad : ℝ) := by
          gcongr; norm_num
  -- 2. `U_T`
  have hUT_bound : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_T, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (T_bad : ℝ) := by
    have hTpos : (0 : ℝ) < (T_bad : ℝ) := by positivity
    have h1 : (∑ z ∈ U_T, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
        (1 / (T_bad : ℝ)) * ∑ z ∈ U_all, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ z ∈ U_T, (1 / (T_bad : ℝ)) * ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun z hz => by
              have hgt : (T_bad : ℝ) ≤ ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp hz).2.le
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hTpos, sq]
              nlinarith [Nat.cast_nonneg (α := ℝ) (z2Det z.1 z.2).natAbs.divisors.card])
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_T, _)
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * ((1 / (T_bad : ℝ)) * (2160 * ((L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hU_mom2 (by positivity))) (by positivity)
      _ = 4320 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (T_bad : ℝ) := by
          push_cast; field_simp [hp_pos.ne', hTpos.ne']; ring
      _ ≤ 4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (T_bad : ℝ) := by
          gcongr; norm_num
  -- 3. `U_Δ`
  have hUΔ_bound : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_Δ, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      720 * (L : ℝ) ^ 2 * ((G_bad : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
    have hsubΔ : U_Δ ⊆ ((boxPrimOdd L) ×ˢ (boxPrimOdd L)).filter
        (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧ (z2Det z.1 z.2).natAbs ≤ G_bad * Δ_cut) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzU, hg_le, hq_lt⟩
      have hmem := Finset.mem_filter.mp (hU_sub hzU)
      have hgdvd : Nat.gcd z.1.1.natAbs z.2.1.natAbs ∣ (z2Det z.1 z.2).natAbs := by
        have h1 : ((Nat.gcd z.1.1.natAbs z.2.1.natAbs : ℕ) : ℤ) ∣ z2Det z.1 z.2 := by
          unfold z2Det
          exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
            (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
        exact Int.natCast_dvd.mp h1
      have hmul : (z2Det z.1 z.2).natAbs = Nat.gcd z.1.1.natAbs z.2.1.natAbs *
          ((z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs) := (Nat.mul_div_cancel' hgdvd).symm
      have hle : (z2Det z.1 z.2).natAbs ≤ G_bad * Δ_cut := by rw [hmul]; exact Nat.mul_le_mul hg_le hq_lt.le
      exact Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, hmem.2.2.1, hle⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubΔ
      (f := fun z => ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    have h2 := sum_pairs_dvd_divisors_pow_le (L := L) (q := p ^ 2) (M_cap := G_bad * Δ_cut) 1 hL (by omega) hΔ_ge Finset.Subset.rfl
    simp only [pow_one, show (2 : ℕ) ^ 1 = 2 by norm_num] at h2
    have htau_p2 : ((p ^ 2).divisors.card : ℝ) ≤ 3 := by
      have hcard : (p ^ 2).divisors.card = 3 := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      exact_mod_cast hcard.le
    have hdiv_le : ((G_bad * Δ_cut / p ^ 2 : ℕ) : ℝ) ≤ ((G_bad : ℝ) * (Δ_cut : ℝ)) / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (G_bad * Δ_cut) (p ^ 2)
    have hlog_le : Real.log ((G_bad * Δ_cut / p ^ 2 : ℕ) : ℝ) + 1 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
      have hpos1 : (0 : ℝ) < ((G_bad * Δ_cut / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hΔ_ge hp2_pos
      have hle2 : ((G_bad * Δ_cut / p ^ 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
        exact_mod_cast (Nat.div_le_self (G_bad * Δ_cut) (p ^ 2)).trans hΔ_le
      linarith [Real.log_le_log hpos1 hle2]
    have hlog_nn1 : 0 ≤ Real.log ((G_bad * Δ_cut / p ^ 2 : ℕ) : ℝ) + 1 := by
      have h1' : (1 : ℝ) ≤ ((G_bad * Δ_cut / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hΔ_ge hp2_pos
      linarith [Real.log_nonneg h1']
    have hsum_le : (∑ z ∈ U_Δ, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
        360 * (L : ℝ) ^ 2 * (((G_bad : ℝ) * (Δ_cut : ℝ)) / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
      calc _ ≤ _ := h1.trans h2
        _ ≤ 120 * (L : ℝ) ^ 2 * 3 * ((((G_bad : ℝ) * (Δ_cut : ℝ)) / (p : ℝ) ^ 2) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2) := by gcongr
        _ = _ := by ring
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_Δ, _)
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * (360 * (L : ℝ) ^ 2 * (((G_bad : ℝ) * (Δ_cut : ℝ)) / (p : ℝ) ^ 2) *
            (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 720 * (L : ℝ) ^ 2 * ((G_bad : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by
          push_cast; field_simp [hp_pos.ne']; ring
  -- 4. `U_e`
  have hUe_bound : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_e, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (E_bad : ℝ) := by
    set e₀ := Nat.log 2 E_bad + 1
    have h2e₀_gt : E_bad < 2 ^ e₀ := Nat.lt_pow_succ_log_self (by norm_num) E_bad
    have hsub_e : U_e ⊆ (boxPrimOdd L ×ˢ boxPrimOdd L).filter
        (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((2 ^ e₀ * p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzU, he_gt⟩
      have hmem := Finset.mem_filter.mp (hU_sub hzU)
      set qn := (z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs
      have he_ge : e₀ ≤ qn.factorization 2 := by
        by_contra hlt
        have hle1 : qn.factorization 2 ≤ Nat.log 2 E_bad := by omega
        have hpow_le : 2 ^ qn.factorization 2 ≤ E_bad :=
          (Nat.pow_le_pow_right (by norm_num) hle1).trans (Nat.pow_log_le_self 2 (by omega))
        omega
      have h2_dvd : 2 ^ e₀ ∣ (z2Det z.1 z.2).natAbs :=
        dvd_trans (dvd_trans (Nat.pow_dvd_pow 2 he_ge) (Nat.ordProj_dvd qn 2)) (Nat.div_dvd_of_dvd (by
          have h1 : ((Nat.gcd z.1.1.natAbs z.2.1.natAbs : ℕ) : ℤ) ∣ z2Det z.1 z.2 := by
            unfold z2Det
            exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
              (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
          exact Int.natCast_dvd.mp h1))
      have hp2_dvd : p ^ 2 ∣ (z2Det z.1 z.2).natAbs := Int.natCast_dvd.mp hmem.2.2.1
      have hcop2p : Nat.Coprime (2 ^ e₀) (p ^ 2) :=
        ((Nat.coprime_two_left.mpr hp_odd).pow_left e₀).pow_right 2
      exact Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, Int.natCast_dvd.mpr (hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp2_dvd)⟩
    have hcard_e : (U_e.card : ℝ) ≤ 240 * (L : ℝ) ^ 4 / ((E_bad : ℝ) * (p : ℝ) ^ 2) := by
      have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub_e)).trans
        (hcard_dvd (2 ^ e₀ * p ^ 2) (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) hp2_pos))
      have hE_le : (E_bad : ℝ) * (p : ℝ) ^ 2 ≤ ((2 ^ e₀ * p ^ 2 : ℕ) : ℝ) := by
        push_cast; have : (E_bad : ℝ) ≤ (2 ^ e₀ : ℝ) := by exact_mod_cast h2e₀_gt.le
        nlinarith [sq_nonneg (p : ℝ)]
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hE_le)
    have hcs := hCS_sub U_e (240 * (L : ℝ) ^ 4 / ((E_bad : ℝ) * (p : ℝ) ^ 2)) (Finset.filter_subset _ _) hcard_e (by positivity)
    have hsq : Real.sqrt (240 * (L : ℝ) ^ 4 / ((E_bad : ℝ) * (p : ℝ) ^ 2)) ≤
        16 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (E_bad : ℝ)) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hEpos : (0 : ℝ) < (E_bad : ℝ) := by positivity
      have hsqE : Real.sqrt (E_bad : ℝ) ^ 2 = (E_bad : ℝ) := Real.sq_sqrt hEpos.le
      calc 240 * (L : ℝ) ^ 4 / ((E_bad : ℝ) * (p : ℝ) ^ 2)
          ≤ 256 * (L : ℝ) ^ 4 / ((E_bad : ℝ) * (p : ℝ) ^ 2) := by gcongr; norm_num
        _ = (16 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (E_bad : ℝ))) ^ 2 := by rw [div_pow, mul_pow, mul_pow, hsqE]; ring
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_e, _)
        ≤ 94 * (p : ℝ) * (16 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (E_bad : ℝ))) *
            (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by refine hcs.trans ?_; gcongr
      _ = 1504 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (E_bad : ℝ) := by field_simp [hp_pos.ne']; ring
      _ ≤ 4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (E_bad : ℝ) := by
          gcongr; norm_num
  -- 5. `U_s`
  have hUs_bound : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_s, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      4000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B_sq : ℝ) := by
    have hcard_s : (U_s.card : ℝ) ≤ 480 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (B_sq : ℝ)) := by
      have hsub_s : U_s ⊆ (Finset.Icc (B_sq + 1) (2 * L)).biUnion (fun s =>
          (boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 * s ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzU, s, hs_gt, hs_dvd⟩
        have hmem := Finset.mem_filter.mp (hU_sub hzU)
        set qn := (z2Det z.1 z.2).natAbs / Nat.gcd z.1.1.natAbs z.2.1.natAbs
        set e := qn.factorization 2
        have hgdvd : Nat.gcd z.1.1.natAbs z.2.1.natAbs ∣ (z2Det z.1 z.2).natAbs := by
          have h1 : ((Nat.gcd z.1.1.natAbs z.2.1.natAbs : ℕ) : ℤ) ∣ z2Det z.1 z.2 := by
            unfold z2Det
            exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
              (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
          exact Int.natCast_dvd.mp h1
        have h2p_dvd : 2 ^ e * p ^ 2 ∣ qn := by
          have h2d : 2 ^ e ∣ qn := Nat.ordProj_dvd qn 2
          have hp2_d : p ^ 2 ∣ qn := by
            have hp_ng : Nat.Coprime (p ^ 2) (Nat.gcd z.1.1.natAbs z.2.1.natAbs) := by
              rcases Finset.mem_biUnion.mp hzU with ⟨t₀, _, hzt⟩
              have hz1 := (Finset.mem_product.mp (Finset.mem_filter.mp hzt).1).1
              have hnd : ¬ (p : ℤ) ∣ z.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).2
              have hcp : Nat.Coprime p z.1.1.natAbs :=
                hp.coprime_iff_not_dvd.mpr (fun h => hnd (Int.natCast_dvd.mpr h))
              exact (hcp.coprime_dvd_right (Nat.gcd_dvd_left _ _)).pow_left 2
            have hp2_all : p ^ 2 ∣ Nat.gcd z.1.1.natAbs z.2.1.natAbs * qn := by
              rw [Nat.mul_div_cancel' hgdvd]; exact Int.natCast_dvd.mp hmem.2.2.1
            exact hp_ng.dvd_of_dvd_mul_left hp2_all
          exact (((Nat.coprime_two_left.mpr hp_odd).pow_left e).pow_right 2).mul_dvd_of_dvd_of_dvd h2d hp2_d
        have hps2_dvd : p ^ 2 * s ^ 2 ∣ (z2Det z.1 z.2).natAbs := by
          have h1 : (2 ^ e * p ^ 2) * s ^ 2 ∣ qn := by
            rcases hs_dvd with ⟨c, hc⟩; refine ⟨c, ?_⟩
            calc qn = (2 ^ e * p ^ 2) * (qn / (2 ^ e * p ^ 2)) := (Nat.mul_div_cancel' h2p_dvd).symm
              _ = (2 ^ e * p ^ 2) * (s ^ 2 * c) := by rw [hc]
              _ = _ := by ring
          exact dvd_trans ⟨2 ^ e, by ring⟩ (dvd_trans h1 (Nat.div_dvd_of_dvd hgdvd))
        have hpos := Int.natAbs_pos.mpr hmem.2.1
        have hps2_le : p ^ 2 * s ^ 2 ≤ 2 * L ^ 2 := (Nat.le_of_dvd hpos hps2_dvd).trans hmem.2.2.2
        have hs_le : s ≤ 2 * L := by nlinarith [hp.one_lt]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, hs_le⟩,
          Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, Int.natCast_dvd.mpr hps2_dvd⟩⟩
      have hcR : (U_s.card : ℝ) ≤ ∑ s ∈ Finset.Icc (B_sq + 1) (2 * L),
          (((boxPrimOdd L ×ˢ boxPrimOdd L).filter
            (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 * s ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_s).trans Finset.card_biUnion_le
      have hinv2 : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * L), (1 : ℝ) / (s : ℝ) ^ 2) ≤ 2 / (B_sq : ℝ) := by
        have h1 : (∑ s ∈ Finset.Icc (B_sq + 1) (2 * L), (1 : ℝ) / (s : ℝ) ^ 2) ≤
            ∑ s ∈ Finset.Ioc B_sq (max B_sq (2 * L)), (1 : ℝ) / (s : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => by
            rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, h2.trans (le_max_right _ _)⟩) (fun _ _ _ => by positivity)
        exact h1.trans (sum_inv_sq_Ioc_le hBsq)
      calc (U_s.card : ℝ)
          ≤ ∑ s ∈ Finset.Icc (B_sq + 1) (2 * L), 240 * (L : ℝ) ^ 4 / ((p ^ 2 * s ^ 2 : ℕ) : ℝ) :=
            hcR.trans (Finset.sum_le_sum (fun s hs => hcard_dvd (p ^ 2 * s ^ 2) (by
              have : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
              have := hp.one_lt; nlinarith)))
        _ = (240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 2) * ∑ s ∈ Finset.Icc (B_sq + 1) (2 * L), (1 : ℝ) / (s : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s _ => by push_cast; ring)
        _ ≤ (240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (2 / (B_sq : ℝ)) := mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = 480 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (B_sq : ℝ)) := by ring
    have hcs := hCS_sub U_s (480 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (B_sq : ℝ))) (Finset.filter_subset _ _) hcard_s (by positivity)
    have hsq : Real.sqrt (480 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (B_sq : ℝ))) ≤
        22 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (B_sq : ℝ)) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hBpos : (0 : ℝ) < (B_sq : ℝ) := by positivity
      have hsqB : Real.sqrt (B_sq : ℝ) ^ 2 = (B_sq : ℝ) := Real.sq_sqrt hBpos.le
      calc 480 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (B_sq : ℝ))
          ≤ 484 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (B_sq : ℝ)) := by gcongr; norm_num
        _ = (22 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (B_sq : ℝ))) ^ 2 := by rw [div_pow, mul_pow, mul_pow, hsqB]; ring
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_s, _)
        ≤ 94 * (p : ℝ) * (22 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (B_sq : ℝ))) *
            (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by refine hcs.trans ?_; gcongr
      _ = 2068 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B_sq : ℝ) := by field_simp [hp_pos.ne']; ring
      _ ≤ 4000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B_sq : ℝ) := by
          gcongr; norm_num
  -- 6. `U_p3`: `p^3 ∣ Δ` -> `U_p3.card ≤ 240 * L^4 / p^3`, CS gives `≤ 2000 * L^4 (log + 1)^2 / √p`
  have hUp3_bound : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_p3, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
      2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ) := by
    have hsub_p3 : U_p3 ⊆ (boxPrimOdd L ×ˢ boxPrimOdd L).filter
        (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 3 : ℕ) : ℤ) ∣ z2Det z.1 z.2) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzU, hp3⟩
      have hmem := Finset.mem_filter.mp (hU_sub hzU)
      exact Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, Int.natCast_dvd.mpr hp3⟩
    have hcard_p3 : (U_p3.card : ℝ) ≤ 240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3 := by
      have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub_p3)).trans
        (hcard_dvd (p ^ 3) (one_le_pow₀ hp.one_lt.le))
      simpa [Nat.cast_pow] using h1
    have hcs := hCS_sub U_p3 (240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3) (Finset.filter_subset _ _) hcard_p3 (by positivity)
    have hsq : Real.sqrt (240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3) ≤ 16 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hsqp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
      calc 240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3
          ≤ 256 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3 := by gcongr; norm_num
        _ = (16 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by rw [div_pow, mul_pow, mul_pow, hsqp]; ring
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ z ∈ U_p3, _)
        ≤ 94 * (p : ℝ) * (16 * (L : ℝ) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ))) *
            (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 := by refine hcs.trans ?_; gcongr
      _ = 1504 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ) := by
          have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
          field_simp [hp_ne]; ring
      _ ≤ 2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ) := by
          gcongr; norm_num
  have hmul := mul_le_mul_of_nonneg_left hbad_union (by positivity : (0 : ℝ) ≤ 2 * ((p ^ 2 : ℕ) : ℝ))
  simp only [mul_add] at hmul
  exact hmul.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hUg_bound hUT_bound) hUΔ_bound) hUe_bound) hUs_bound) hUp3_bound)

/-! ### Section 4: Exact Per-Pair Swap (`d ↦ r = q_odd / d`) on a Good Pair -/

/-- Uniqueness of squarefree core decomposition `r = s^2 * c` (`1 ≤ s`, `Squarefree c`). -/
lemma sqf_decomp_seam_unique {s₁ c₁ s₂ c₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hc₁ : Squarefree c₁) (hc₂ : Squarefree c₂) (heq : s₁ ^ 2 * c₁ = s₂ ^ 2 * c₂) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  have hc1_ne : c₁ ≠ 0 := hc₁.ne_zero
  have hc2_ne : c₂ ≠ 0 := hc₂.ne_zero
  have hfac : ∀ p : ℕ, (s₁ ^ 2 * c₁).factorization p = (s₂ ^ 2 * c₂).factorization p := fun p => by rw [heq]
  have hs_fac : ∀ p : ℕ, s₁.factorization p = s₂.factorization p := by
    intro p
    have h1 := hfac p
    rw [Nat.factorization_mul (by positivity) hc1_ne, Nat.factorization_mul (by positivity) hc2_ne,
      Nat.factorization_pow, Nat.factorization_pow] at h1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    have hle1 : c₁.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hc1_ne).mp hc₁ p
    have hle2 : c₂.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hc2_ne).mp hc₂ p
    omega
  have hs_eq : s₁ = s₂ := Nat.eq_of_factorization_eq (by omega) (by omega) hs_fac
  subst hs_eq
  have hc_eq : c₁ = c₂ := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < s₁ ^ 2) heq
  exact ⟨rfl, hc_eq⟩

/-- Exact Möbius detection of `Nat.Coprime g d` for `1 ≤ g, 1 ≤ d`:
`∑_{h ∈ g.divisors, h ∣ d} μ(h) = if Nat.Coprime g d then 1 else 0` over `ℝ`. -/
lemma sum_moebius_divisors_coprime_eq_ite {g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) :
    (∑ h ∈ g.divisors.filter (fun h => h ∣ d), (ArithmeticFunction.moebius h : ℝ)) =
      if Nat.Coprime g d then 1 else 0 := by
  have hset : g.divisors.filter (fun h => h ∣ d) = (Nat.gcd g d).divisors := by
    ext h; simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgcd_ne : Nat.gcd g d ≠ 0 := Nat.gcd_ne_zero_left (by omega)
    constructor
    · rintro ⟨⟨hg_d, _⟩, hd_d⟩; exact ⟨Nat.dvd_gcd hg_d hd_d, hgcd_ne⟩
    · rintro ⟨hgd, _⟩; exact ⟨⟨dvd_trans hgd (Nat.gcd_dvd_left g d), by omega⟩, dvd_trans hgd (Nat.gcd_dvd_right g d)⟩
  rw [hset]
  have hZ : (∑ h ∈ (Nat.gcd g d).divisors, ArithmeticFunction.moebius h) =
      if Nat.gcd g d = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f (Nat.gcd g d)) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum_eq : (∑ x ∈ (Nat.gcd g d).divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
        ∑ k ∈ (Nat.gcd g d).divisors, ArithmeticFunction.moebius k := by
      have h1 : (∑ x ∈ (Nat.gcd g d).divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
          ∑ x ∈ (Nat.gcd g d).divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hx2 : x.2 ≠ 0 := by
          have := (Nat.mem_divisorsAntidiagonal.mp hx).1
          have hne : Nat.gcd g d ≠ 0 := Nat.gcd_ne_zero_left (by omega)
          intro h0; rw [h0, mul_zero] at this; omega
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
      rw [h1]; exact Nat.sum_divisorsAntidiagonal (f := fun x _ => ArithmeticFunction.moebius x)
    rw [← hsum_eq]; exact h
  have hR : (∑ h ∈ (Nat.gcd g d).divisors, (ArithmeticFunction.moebius h : ℝ)) =
      if Nat.gcd g d = 1 then 1 else 0 := by exact_mod_cast hZ
  exact hR

private lemma odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a := by
  rcases h with ⟨c, rfl⟩; exact (Nat.odd_mul.mp hb).1

set_option maxHeartbeats 600000 in
/-- Exact swap bound on a single good pair `(z₁, z₂)` with `z₁.1 % 4 = z₂.1 % 4`:
replaces `∑_{d ∈ oddSqf (2 L^2), p ∤ d, d ∣ z2Det} exp(-log(d/D)^2) (z₁.1 z₂.1 / d)`
by the swapped sum over `(m', k, h, r_sf)` with `R_small ≤ m'^2 * r_sf ≤ R_hi`,
up to error `≤ τ(|Δ|) * exp(-(log W)^2)`. -/
theorem seam_good_pair_swap_bound {L D p G_bad E_bad B_sq T_bad Δ_cut R_small R_hi : ℕ}
    {W : ℝ} (hL : 1 ≤ L) (hD : 1 ≤ D) (hp : p.Prime) (hp_odd : Odd p)
    (hBsq : 1 ≤ B_sq) (hW : 1 ≤ W) (hRsmall_pos : 1 ≤ R_small)
    (hΔ_cond : ((E_bad : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ)) ≤ (Δ_cut : ℝ))
    (hRhi_cond : 2 * (L : ℝ) ^ 2 * W ≤ (p : ℝ) ^ 2 * (D : ℝ) * (R_hi : ℝ))
    {t₀ : ℕ} {z₁ z₂ : ℤ × ℤ}
    (hz₁B : z₁ ∈ boxPrimOdd L) (hz₂B : z₂ ∈ boxPrimOdd L)
    (hnd₁ : ¬ (p : ℤ) ∣ z₁.1) (hnd₂ : ¬ (p : ℤ) ∣ z₂.1)
    (hL₁ : InCongLattice (p ^ 2) t₀ z₁) (hL₂ : InCongLattice (p ^ 2) t₀ z₂)
    (hmod4 : z₁.1 % 4 = z₂.1 % 4)
    (hgood : IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z₁ z₂) :
    let Δ := (z2Det z₁ z₂).natAbs
    let g := Nat.gcd z₁.1.natAbs z₂.1.natAbs
    let z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
    let z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
    let Δ' := gImDet z₁' z₂'
    let e := Δ'.natAbs.factorization 2
    let q_odd := Δ'.natAbs / (2 ^ e * p ^ 2)
    let spinFac : ℤ :=
      jacobiSym (intSign Δ') z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
      jacobiSym (intSign Δ') z₂'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
      jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
      (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1) *
      gSpin z₁' * gSpin z₂'
    ‖(∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂),
        ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
          (jacobiSym (z₁.1 * z₂.1) d : ℂ)) -
      (spinFac : ℂ) *
        ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
          ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                else 0‖ ≤
      (Δ.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2)) := by
  dsimp only
  rcases hgood with ⟨hdet_ne, hnp3, _, he_le, htau_le, hΔ_ge, hno_sq⟩
  set Δ := (z2Det z₁ z₂).natAbs
  set g := Nat.gcd z₁.1.natAbs z₂.1.natAbs
  set z₁' : GaussianInt := ⟨z₁.1 / (g : ℤ), z₁.2⟩
  set z₂' : GaussianInt := ⟨z₂.1 / (g : ℤ), z₂.2⟩
  set Δ' := gImDet z₁' z₂'
  have h1B := (Finset.mem_filter.mp hz₁B).2
  have h2B := (Finset.mem_filter.mp hz₂B).2
  have hg_dvd1 : (g : ℤ) ∣ z₁.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd2 : (g : ℤ) ∣ z₂.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hz1_re : z₁.1 = (g : ℤ) * z₁'.re := (Int.mul_ediv_cancel' hg_dvd1).symm
  have hz2_re : z₂.1 = (g : ℤ) * z₂'.re := (Int.mul_ediv_cancel' hg_dvd2).symm
  have hg_odd : Odd g := odd_of_dvd_odd h1B.2 (Nat.gcd_dvd_left _ _)
  have hg_pos : 1 ≤ g := by rcases hg_odd with ⟨k, hk⟩; omega
  have hmul_a1 : g * z₁'.re.natAbs = z₁.1.natAbs := by
    have := congr_arg Int.natAbs hz1_re; simpa [Int.natAbs_mul] using this.symm
  have hmul_a2 : g * z₂'.re.natAbs = z₂.1.natAbs := by
    have := congr_arg Int.natAbs hz2_re; simpa [Int.natAbs_mul] using this.symm
  have ha₁'_odd : Odd z₁'.re.natAbs := (Nat.odd_mul.mp (hmul_a1.symm ▸ h1B.2)).2
  have ha₂'_odd : Odd z₂'.re.natAbs := (Nat.odd_mul.mp (hmul_a2.symm ▸ h2B.2)).2
  have hz₁'_prim : IsPrimitive z₁' := by
    unfold IsPrimitive; dsimp only [z₁']
    have h1 : Nat.Coprime z₁.1.natAbs z₁.2.natAbs := h1B.1
    rw [← hmul_a1] at h1; exact h1.coprime_mul_left
  have hz₂'_prim : IsPrimitive z₂' := by
    unfold IsPrimitive; dsimp only [z₂']
    have h2 : Nat.Coprime z₂.1.natAbs z₂.2.natAbs := h2B.1
    rw [← hmul_a2] at h2; exact h2.coprime_mul_left
  have hcop_a : Nat.Coprime z₁'.re.natAbs z₂'.re.natAbs := by
    have h1 : z₁'.re.natAbs = z₁.1.natAbs / g := by
      dsimp only [z₁']; rw [Int.natAbs_ediv_of_dvd hg_dvd1, Int.natAbs_natCast]
    have h2 : z₂'.re.natAbs = z₂.1.natAbs / g := by
      dsimp only [z₂']; rw [Int.natAbs_ediv_of_dvd hg_dvd2, Int.natAbs_natCast]
    rw [h1, h2]; exact Nat.coprime_div_gcd_div_gcd (by omega)
  have hΔ'_def : Δ' = z₁'.re * z₂'.im - z₁'.im * z₂'.re := gImDet_eq z₁' z₂'
  have hΔ_eq : z2Det z₁ z₂ = (g : ℤ) * Δ' := by
    rw [hΔ'_def]; unfold z2Det
    change z₁.1 * z₂'.im - z₁'.im * z₂.1 = (g : ℤ) * (z₁'.re * z₂'.im - z₁'.im * z₂'.re)
    rw [hz1_re, hz2_re]; ring
  have hΔ_mul : g * Δ'.natAbs = Δ := by
    have h1 := congr_arg Int.natAbs hΔ_eq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1.symm
  have hΔ'_nat : Δ'.natAbs = Δ / g := (Nat.div_eq_of_eq_mul_right (by omega) hΔ_mul.symm).symm
  set e := Δ'.natAbs.factorization 2
  set q_odd := Δ'.natAbs / (2 ^ e * p ^ 2)
  have hno_sq' : ∀ s : ℕ, B_sq < s → ¬ s ^ 2 ∣ q_odd := by
    simpa [q_odd, e, hΔ'_nat] using hno_sq
  have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.mpr hdet_ne
  have hΔ'_pos : 1 ≤ Δ'.natAbs := by
    by_contra h0; have : Δ'.natAbs = 0 := by omega
    rw [this, mul_zero] at hΔ_mul; omega
  have hp2_dvd_Δ : p ^ 2 ∣ Δ := by
    have hid : z2Det z₁ z₂ = z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) - z₂.1 * (z₁.2 - (t₀ : ℤ) * z₁.1) := by
      unfold z2Det; ring
    exact Int.natCast_dvd.mp (by rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hL₂ _) (dvd_mul_of_dvd_right hL₁ _))
  have hcop_pg : Nat.Coprime (p ^ 2) g := by
    have hcp : Nat.Coprime p z₁.1.natAbs := hp.coprime_iff_not_dvd.mpr (fun h => hnd₁ (Int.natCast_dvd.mpr h))
    exact (hcp.coprime_dvd_right (Nat.gcd_dvd_left _ _)).pow_left 2
  have hp2_dvd_Δ' : p ^ 2 ∣ Δ'.natAbs := hcop_pg.dvd_of_dvd_mul_left (hΔ_mul.symm ▸ hp2_dvd_Δ)
  have h2p2_dvd : 2 ^ e * p ^ 2 ∣ Δ'.natAbs :=
    (((Nat.coprime_two_left.mpr hp_odd).pow_left e).pow_right 2).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd Δ'.natAbs 2) hp2_dvd_Δ'
  have hΔ'_fac : Δ'.natAbs = 2 ^ e * p ^ 2 * q_odd := (Nat.mul_div_cancel' h2p2_dvd).symm
  have hq_dvd_Δ' : q_odd ∣ Δ'.natAbs := ⟨2 ^ e * p ^ 2, by rw [hΔ'_fac]; ring⟩
  have hΔ'_dvd_Δ : Δ'.natAbs ∣ Δ := ⟨g, by rw [← hΔ_mul]; ring⟩
  have hq_odd_pos : 1 ≤ q_odd := Nat.div_pos (Nat.le_of_dvd hΔ'_pos h2p2_dvd) (by have := hp.pos; positivity)
  have hq_odd_odd : Odd q_odd := by
    have hnd2 : ¬ 2 ∣ (Δ'.natAbs / 2 ^ e) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hdiv : Δ'.natAbs / 2 ^ e = p ^ 2 * q_odd := Nat.div_eq_of_eq_mul_right (by positivity) (by linarith)
    by_contra hne
    rcases Nat.not_odd_iff_even.mp hne with ⟨t, ht⟩
    exact hnd2 ⟨p ^ 2 * t, by rw [hdiv, ht]; ring⟩
  have hnp_qodd : ¬ p ∣ q_odd := by
    intro hpq
    apply hnp3
    have h1 : p ^ 3 ∣ Δ'.natAbs := by
      rcases hpq with ⟨c, hc⟩
      exact ⟨2 ^ e * c, by rw [hΔ'_fac, hc]; ring⟩
    exact dvd_trans h1 hΔ'_dvd_Δ
  have hmod4' : z₁'.re % 4 = z₂'.re % 4 := by
    have hm : ((g : ℤ) * z₁'.re) % 4 = ((g : ℤ) * z₂'.re) % 4 := by rw [← hz1_re, ← hz2_re, hmod4]
    conv_lhs at hm => rw [Int.mul_emod]
    conv_rhs at hm => rw [Int.mul_emod]
    have hg4 : (g : ℤ) % 4 = 1 ∨ (g : ℤ) % 4 = 3 := by rcases hg_odd with ⟨k, hk⟩; omega
    have hr1 : 0 ≤ z₁'.re % 4 ∧ z₁'.re % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    have hr2 : 0 ≤ z₂'.re % 4 ∧ z₂'.re % 4 < 4 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    rcases hg4 with hg1 | hg3
    · rw [hg1] at hm; simp only [one_mul, Int.emod_emod] at hm; exact hm
    · rw [hg3] at hm; omega
  -- Automatic coprimality: `gcd(|z₁'.re|, Δ'.natAbs) = 1` and `gcd(|z₂'.re|, Δ'.natAbs) = 1`
  have hcop_z1_Δ' : Nat.Coprime Δ'.natAbs z₁'.re.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_Δ : (q : ℤ) ∣ Δ' := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
    have hq_a1 : (q : ℤ) ∣ z₁'.re := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
    have hq_b1a2 : (q : ℤ) ∣ z₁'.im * z₂'.re := by
      have hid : z₁'.im * z₂'.re = z₁'.re * z₂'.im - Δ' := by rw [hΔ'_def]; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hq_a1 _) hq_Δ
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq_b1a2 with hqb1 | hqa2
    · have h1 : q ∣ Int.gcd z₁'.re z₁'.im := Nat.dvd_gcd (Int.natCast_dvd.mp hq_a1) (Int.natCast_dvd.mp hqb1)
      rw [hz₁'_prim] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)
    · have h1 : q ∣ Nat.gcd z₁'.re.natAbs z₂'.re.natAbs := Nat.dvd_gcd (Int.natCast_dvd.mp hq_a1) (Int.natCast_dvd.mp hqa2)
      rw [hcop_a.gcd_eq_one] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)
  have hcop_z2_Δ' : Nat.Coprime Δ'.natAbs z₂'.re.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_Δ : (q : ℤ) ∣ Δ' := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
    have hq_a2 : (q : ℤ) ∣ z₂'.re := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
    have hq_a1b2 : (q : ℤ) ∣ z₁'.re * z₂'.im := by
      have hid : z₁'.re * z₂'.im = Δ' + z₁'.im * z₂'.re := by rw [hΔ'_def]; ring
      rw [hid]; exact dvd_add hq_Δ (dvd_mul_of_dvd_right hq_a2 _)
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq_a1b2 with hqa1 | hqb2
    · have h1 : q ∣ Nat.gcd z₁'.re.natAbs z₂'.re.natAbs := Nat.dvd_gcd (Int.natCast_dvd.mp hqa1) (Int.natCast_dvd.mp hq_a2)
      rw [hcop_a.gcd_eq_one] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)
    · have h1 : q ∣ Int.gcd z₂'.re z₂'.im := Nat.dvd_gcd (Int.natCast_dvd.mp hq_a2) (Int.natCast_dvd.mp hqb2)
      rw [hz₂'_prim] at h1; exact hq.ne_one (Nat.dvd_one.mp h1)
  -- Step 1: Identify LHS `d`-sum with `q_odd.divisors.filter (Squarefree d ∧ Coprime g d)`
  set D_lhs := (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z₁ z₂)
  set D_good := q_odd.divisors.filter (fun d => Squarefree d ∧ Nat.Coprime g d)
  have hstep1 : (∑ d ∈ D_lhs, ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
        (jacobiSym (z₁.1 * z₂.1) d : ℂ)) =
      ∑ d ∈ D_good, ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
        (jacobiSym (z₁'.re * z₂'.re) d : ℂ) := by
    have hsub_g : D_good ⊆ D_lhs := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sf, _⟩
      rcases Nat.mem_divisors.mp hd_div with ⟨hd_q, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_q (by omega)
      have hd_odd : Odd d := odd_of_dvd_odd hq_odd_odd hd_q
      have hd_Δ : d ∣ Δ := dvd_trans hd_q (dvd_trans hq_dvd_Δ' hΔ'_dvd_Δ)
      have hd_le : d ≤ 2 * L ^ 2 := (Nat.le_of_dvd hΔ_pos hd_Δ).trans (z2Det_natAbs_le_of_mem_boxPrimOdd hz₁B hz₂B)
      have hnpd : ¬ p ∣ d := fun h => hnp_qodd (dvd_trans h hd_q)
      refine Finset.mem_filter.mpr ⟨?_, hnpd, Int.natCast_dvd.mpr hd_Δ⟩
      simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd_pos, hd_le⟩, hd_odd, hd_sf⟩
    rw [← Finset.sum_subset hsub_g]
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      have hcop_gd : Nat.Coprime g d := (Finset.mem_filter.mp hd).2.2
      have hprod_re : z₁.1 * z₂.1 = ((g : ℤ) ^ 2) * (z₁'.re * z₂'.re) := by rw [hz1_re, hz2_re]; ring
      have hg2 : jacobiSym ((g : ℤ) ^ 2) d = 1 := by
        rw [sq, jacobiSym.mul_left, ← sq]
        exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_gd)
      rw [hprod_re, jacobiSym.mul_left, hg2, one_mul]
    · intro d hd hnot
      rcases Finset.mem_filter.mp hd with ⟨hd_sqf, hnpd, hd_det⟩
      simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hd_sqf
      have hd_pos : 1 ≤ d := hd_sqf.1.1
      have hd_odd : Odd d := hd_sqf.2.1
      have hd_sf : Squarefree d := hd_sqf.2.2
      have hd_Δ : d ∣ Δ := Int.natCast_dvd.mp hd_det
      have hnot_cop : ¬ Nat.Coprime g d := by
        intro hcop_gd
        apply hnot
        have hd_Δ' : d ∣ Δ'.natAbs := hcop_gd.symm.dvd_of_dvd_mul_left (hΔ_mul.symm ▸ hd_Δ)
        have hcop_d2p : Nat.Coprime d (2 ^ e * p ^ 2) :=
          Nat.Coprime.mul_right ((Nat.coprime_two_right.mpr hd_odd).pow_right e)
            ((hp.coprime_iff_not_dvd.mpr hnpd).symm.pow_right 2)
        have hd_q : d ∣ q_odd := hcop_d2p.dvd_of_dvd_mul_left (hΔ'_fac ▸ hd_Δ')
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_q, by omega⟩, hd_sf, hcop_gd⟩
      have hj0 : jacobiSym (z₁.1 * z₂.1) d = 0 := by
        haveI : NeZero d := ⟨by omega⟩
        have hprod_re : z₁.1 * z₂.1 = ((g : ℤ) ^ 2) * (z₁'.re * z₂'.re) := by rw [hz1_re, hz2_re]; ring
        rw [hprod_re, jacobiSym.mul_left, sq, jacobiSym.mul_left]
        have hg0 : jacobiSym (g : ℤ) d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (fun hg1 => by
          apply hnot_cop; simpa [Int.gcd, Nat.Coprime] using hg1)
        rw [hg0, zero_mul, zero_mul]
      simp [hj0]
  -- Step 2: Biject `d ↦ r = q_odd / d` and apply `jacobiSym_seam_pair_flip` + `seam_sign_d_cancel` (twice!)
  set spinFac : ℤ :=
    jacobiSym (intSign Δ') z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
    jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
    jacobiSym (intSign Δ') z₂'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
    jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
    (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1) *
    gSpin z₁' * gSpin z₂'
  set R_all := q_odd.divisors.filter (fun r => Squarefree (q_odd / r) ∧ Nat.Coprime g (q_odd / r))
  have hstep2 : (∑ d ∈ D_good, ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
        (jacobiSym (z₁'.re * z₂'.re) d : ℂ)) =
      (spinFac : ℂ) * ∑ r ∈ R_all,
        ((Real.exp (-(Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
        (jacobiSym (z₁'.re * z₂'.re) (sqfCoreSeam r) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => q_odd / d) ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sf, hd_cop⟩
      have hd_q : d ∣ q_odd := Nat.dvd_of_mem_divisors hd_div
      have hdiv_back : q_odd / (q_odd / d) = d := Nat.div_div_self hd_q (by omega)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_q, by omega⟩,
        by rw [hdiv_back]; exact hd_sf, by rw [hdiv_back]; exact hd_cop⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1) (by omega)
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1) (by omega)
      rw [← h1, ← h2, heq]
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_div, hsf, hcop⟩
      have hr_q : r ∣ q_odd := Nat.dvd_of_mem_divisors hr_div
      have hdiv_back : q_odd / (q_odd / r) = r := Nat.div_div_self hr_q (by omega)
      exact ⟨q_odd / r, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hr_q, by omega⟩, hsf, hcop⟩, hdiv_back⟩
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, _, _⟩
      have hd_q : d ∣ q_odd := Nat.dvd_of_mem_divisors hd_div
      have hdiv_back : q_odd / (q_odd / d) = d := Nat.div_div_self hd_q (by omega)
      rw [hdiv_back]
      set r := q_odd / d
      have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq_odd_pos hd_q) (Nat.pos_of_dvd_of_pos hd_q (by omega))
      have hd_odd : Odd d := odd_of_dvd_odd hq_odd_odd hd_q
      have hr_odd : Odd r := odd_of_dvd_odd hq_odd_odd (Nat.div_dvd_of_dvd hd_q)
      set m_sr := sqfRootSeam r
      set r_sf := sqfCoreSeam r
      have hr_fac : m_sr ^ 2 * r_sf = r := sqfRootSeam_sq_mul_sqfCoreSeam hr_pos
      have hm_odd : Odd m_sr := odd_of_dvd_odd hr_odd (dvd_trans ⟨m_sr, sq m_sr⟩ ⟨r_sf, hr_fac.symm⟩)
      have hrsf_odd : Odd r_sf := odd_of_dvd_odd hr_odd ⟨m_sr ^ 2, by linarith⟩
      have hfac_Δ' : Δ'.natAbs = d * (2 ^ e * (p * m_sr) ^ 2 * r_sf) := by
        have hmul : d * r = q_odd := Nat.mul_div_cancel' hd_q
        calc Δ'.natAbs = 2 ^ e * p ^ 2 * q_odd := hΔ'_fac
          _ = 2 ^ e * p ^ 2 * (d * r) := by rw [← hmul]
          _ = 2 ^ e * p ^ 2 * (d * (m_sr ^ 2 * r_sf)) := by rw [← hr_fac]
          _ = d * (2 ^ e * (p * m_sr) ^ 2 * r_sf) := by ring
      have hflip := jacobiSym_seam_pair_flip hz₁'_prim hz₂'_prim ha₁'_odd ha₂'_odd hcop_a hd_odd
        (hp_odd.mul hm_odd) hrsf_odd hfac_Δ'
        (hcop_z1_Δ'.coprime_dvd_left ⟨d, by rw [mul_comm]; exact hfac_Δ'⟩)
        (hcop_z2_Δ'.coprime_dvd_left ⟨d, by rw [mul_comm]; exact hfac_Δ'⟩)
      dsimp only at hflip
      have hcancel_d := seam_sign_d_cancel ha₁'_odd ha₂'_odd hmod4' hd_odd
      have hcancel_r := seam_sign_d_cancel ha₁'_odd ha₂'_odd hmod4' hrsf_odd
      have hjs_eq : jacobiSym (z₁'.re * z₂'.re) d = spinFac * jacobiSym (z₁'.re * z₂'.re) r_sf := by
        rw [hflip]
        change ((jacobiSym (intSign z₁'.re) d * (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) *
            jacobiSym (intSign Δ') z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * (if z₁'.re.natAbs % 4 = 3 ∧ r_sf % 4 = 3 then -1 else 1) *
            jacobiSym (intSign z₁'.re) r_sf) *
          ((jacobiSym (intSign z₂'.re) d * (if z₂'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) *
            jacobiSym (intSign Δ') z₂'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
            (if z₂'.re.natAbs % 4 = 3 ∧ r_sf % 4 = 3 then -1 else 1) *
            jacobiSym (intSign z₂'.re) r_sf) *
          (jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
            (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1)) *
          gSpin z₁' * gSpin z₂' * jacobiSym (z₁'.re * z₂'.re) r_sf =
          spinFac * jacobiSym (z₁'.re * z₂'.re) r_sf
        dsimp only [spinFac]
        have hrearr :
            ((jacobiSym (intSign z₁'.re) d * (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) *
              jacobiSym (intSign Δ') z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
              jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * (if z₁'.re.natAbs % 4 = 3 ∧ r_sf % 4 = 3 then -1 else 1) *
              jacobiSym (intSign z₁'.re) r_sf) *
            ((jacobiSym (intSign z₂'.re) d * (if z₂'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) *
              jacobiSym (intSign Δ') z₂'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
              (if z₂'.re.natAbs % 4 = 3 ∧ r_sf % 4 = 3 then -1 else 1) *
              jacobiSym (intSign z₂'.re) r_sf) *
            (jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
              (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1)) *
            gSpin z₁' * gSpin z₂' * jacobiSym (z₁'.re * z₂'.re) r_sf =
            ((jacobiSym (intSign z₁'.re) d * (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1)) *
             (jacobiSym (intSign z₂'.re) d * (if z₂'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1))) *
            ((jacobiSym (intSign z₁'.re) r_sf * (if z₁'.re.natAbs % 4 = 3 ∧ r_sf % 4 = 3 then -1 else 1)) *
             (jacobiSym (intSign z₂'.re) r_sf * (if z₂'.re.natAbs % 4 = 3 ∧ r_sf % 4 = 3 then -1 else 1))) *
            ((jacobiSym (intSign Δ') z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs *
              jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
              jacobiSym (intSign Δ') z₂'.re.natAbs * jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
              jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
              (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1) *
              gSpin z₁' * gSpin z₂') * jacobiSym (z₁'.re * z₂'.re) r_sf) := by ring
        rw [hrearr, hcancel_d, hcancel_r, one_mul, one_mul]
      rw [hjs_eq]; push_cast; ring
  -- Step 3: Truncate `R_all` to `R_mid := R_all.filter (fun r => R_small ≤ r ∧ r ≤ R_hi)`
  set R_mid := R_all.filter (fun r => R_small ≤ r ∧ r ≤ R_hi)
  set R_out := R_all.filter (fun r => ¬ (R_small ≤ r ∧ r ≤ R_hi))
  have hR_mid_eq :
      (∑ r ∈ R_mid,
        ((Real.exp (-(Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
        (jacobiSym (z₁'.re * z₂'.re) (sqfCoreSeam r) : ℂ)) =
      ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
        ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
          ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
            ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
              if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
              else 0 := by
    let F_val : ℕ → ℕ → ℂ := fun m' r_sf =>
      ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
      (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
    -- Rewrite RHS by pulling `(m', r_sf)` outside and `(h, k)` inside
    have hrhs_swap :
        (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
          ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then F_val m' r_sf else 0) =
        ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
            if (m' ^ 2 * r_sf) ∣ q_odd then
              ((∑ h ∈ g.divisors.filter (fun h => h ∣ (q_odd / (m' ^ 2 * r_sf))), (ArithmeticFunction.moebius h : ℂ)) *
               (∑ k ∈ (oddSqf B_sq).filter (fun k => k ^ 2 ∣ (q_odd / (m' ^ 2 * r_sf))), (ArithmeticFunction.moebius k : ℂ))) *
              F_val m' r_sf
            else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m' _ => ?_)
      have hcomm1 : (∑ h ∈ g.divisors, ∑ k ∈ oddSqf B_sq,
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
            (ArithmeticFunction.moebius h : ℂ) * ((ArithmeticFunction.moebius k : ℂ) *
              if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then F_val m' r_sf else 0)) =
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
            ∑ h ∈ g.divisors, ∑ k ∈ oddSqf B_sq,
              (ArithmeticFunction.moebius h : ℂ) * ((ArithmeticFunction.moebius k : ℂ) *
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then F_val m' r_sf else 0) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := oddSqf B_sq)]
        rw [Finset.sum_comm]
      rw [hcomm1]
      refine Finset.sum_congr rfl (fun r_sf _ => ?_)
      by_cases hdvd : (m' ^ 2 * r_sf) ∣ q_odd
      · rw [if_pos hdvd]
        have hlcm_iff : ∀ h k : ℕ, (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd ↔
            (h ∣ (q_odd / (m' ^ 2 * r_sf)) ∧ k ^ 2 ∣ (q_odd / (m' ^ 2 * r_sf))) := by
          intro h k
          have hmul : (m' ^ 2 * r_sf) * (q_odd / (m' ^ 2 * r_sf)) = q_odd := Nat.mul_div_cancel' hdvd
          have hpos : 0 < m' ^ 2 * r_sf := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have h1 : (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd ↔ Nat.lcm (k ^ 2) h ∣ (q_odd / (m' ^ 2 * r_sf)) := by
            conv_lhs => rw [← hmul, show Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf = (m' ^ 2 * r_sf) * Nat.lcm (k ^ 2) h by ring]
            exact mul_dvd_mul_iff_left hpos.ne'
          rw [h1, Nat.lcm_dvd_iff, and_comm]
        simp_rw [hlcm_iff]
        rw [Finset.sum_filter, Finset.sum_mul]
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hk : k ^ 2 ∣ (q_odd / (m' ^ 2 * r_sf))
        · rw [if_pos hk, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          by_cases hh : h ∣ (q_odd / (m' ^ 2 * r_sf))
          · simp only [hh, hk, and_self, ↓reduceIte]; ring
          · simp only [hh, hk, false_and, ↓reduceIte, mul_zero, zero_mul]
        · rw [if_neg hk, zero_mul]
          refine Finset.sum_eq_zero (fun h _ => by simp only [hk, and_false, ↓reduceIte, mul_zero])
      · rw [if_neg hdvd]
        refine Finset.sum_eq_zero (fun h _ => Finset.sum_eq_zero (fun k _ => ?_))
        have hnd : ¬ (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd := fun h1 =>
          hdvd (dvd_trans ⟨Nat.lcm (k ^ 2) h, by ring⟩ h1)
        simp [hnd]
    rw [hrhs_swap]
    have hmob_eval : ∀ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
        ∀ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
        (if (m' ^ 2 * r_sf) ∣ q_odd then
          ((∑ h ∈ g.divisors.filter (fun h => h ∣ (q_odd / (m' ^ 2 * r_sf))), (ArithmeticFunction.moebius h : ℂ)) *
           (∑ k ∈ (oddSqf B_sq).filter (fun k => k ^ 2 ∣ (q_odd / (m' ^ 2 * r_sf))), (ArithmeticFunction.moebius k : ℂ))) *
          F_val m' r_sf
        else 0) =
        if (m' ^ 2 * r_sf) ∣ q_odd ∧ Squarefree (q_odd / (m' ^ 2 * r_sf)) ∧ Nat.Coprime g (q_odd / (m' ^ 2 * r_sf)) then
          F_val m' r_sf
        else 0 := by
      intro m' _ r_sf _
      by_cases hdvd : (m' ^ 2 * r_sf) ∣ q_odd
      · rw [if_pos hdvd]
        set d := q_odd / (m' ^ 2 * r_sf)
        have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hq_odd_pos hdvd) (Nat.pos_of_dvd_of_pos hdvd (by omega))
        have hd_dvd_q : d ∣ q_odd := Nat.div_dvd_of_dvd hdvd
        have hd_odd : Odd d := odd_of_dvd_odd hq_odd_odd hd_dvd_q
        have hh_eq : (∑ h ∈ g.divisors.filter (fun h => h ∣ d), (ArithmeticFunction.moebius h : ℂ)) =
            if Nat.Coprime g d then 1 else 0 := by
          have hR := sum_moebius_divisors_coprime_eq_ite hg_pos hd_pos
          have hC := congr_arg Complex.ofReal hR
          push_cast at hC; split_ifs at hC ⊢ <;> simpa using hC
        have hk_eq : (∑ k ∈ (oddSqf B_sq).filter (fun k => k ^ 2 ∣ d), (ArithmeticFunction.moebius k : ℂ)) =
            if Squarefree d then 1 else 0 := by
          have hset_k : (oddSqf B_sq).filter (fun k => k ^ 2 ∣ d) =
              ((Finset.Icc 1 d).filter (fun k => k ^ 2 ∣ d)).filter (fun k => Squarefree k) := by
            ext k
            simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨⟨hk1, _⟩, _, hksf⟩, hk2⟩
              exact ⟨⟨⟨hk1, Nat.le_of_dvd (by omega) (dvd_trans ⟨k, by ring⟩ hk2)⟩, hk2⟩, hksf⟩
            · rintro ⟨⟨⟨hk1, _⟩, hk2⟩, hksf⟩
              have hk_leB : k ≤ B_sq := by
                by_contra hgt; exact hno_sq' k (by omega) (dvd_trans hk2 hd_dvd_q)
              have hk_odd : Odd k := odd_of_dvd_odd hd_odd (dvd_trans ⟨k, sq k⟩ hk2)
              exact ⟨⟨⟨hk1, hk_leB⟩, hk_odd, hksf⟩, hk2⟩
          rw [hset_k]
          have hdrop : (∑ k ∈ ((Finset.Icc 1 d).filter (fun k => k ^ 2 ∣ d)).filter (fun k => Squarefree k),
              (ArithmeticFunction.moebius k : ℂ)) =
              ∑ k ∈ (Finset.Icc 1 d).filter (fun k => k ^ 2 ∣ d), (ArithmeticFunction.moebius k : ℂ) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot => ?_)
            have hnsf : ¬ Squarefree k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
          rw [hdrop]
          have hR := sum_moebius_sq_divisors_eq_ite_seam hd_pos
          have hC := congr_arg Complex.ofReal hR
          push_cast at hC; split_ifs at hC ⊢ <;> simpa using hC
        rw [hh_eq, hk_eq]
        by_cases hsf : Squarefree d <;> by_cases hcg : Nat.Coprime g d <;> simp [hdvd, hsf, hcg]
      · simp [hdvd]
    rw [Finset.sum_congr rfl (fun m' hm' => Finset.sum_congr rfl (fun r_sf hr_sf => hmob_eval m' hm' r_sf hr_sf))]
    let S_pairs := (((Finset.Icc 1 B_sq).filter Odd) ×ˢ
      (oddSqf R_hi).filter (fun r => r.divisors.card ≤ T_bad)).filter
      (fun mr => R_small ≤ mr.1 ^ 2 * mr.2 ∧ mr.1 ^ 2 * mr.2 ≤ R_hi ∧
        (mr.1 ^ 2 * mr.2) ∣ q_odd ∧ Squarefree (q_odd / (mr.1 ^ 2 * mr.2)) ∧ Nat.Coprime g (q_odd / (mr.1 ^ 2 * mr.2)))
    have hsigma :
        (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
            if (m' ^ 2 * r_sf) ∣ q_odd ∧ Squarefree (q_odd / (m' ^ 2 * r_sf)) ∧ Nat.Coprime g (q_odd / (m' ^ 2 * r_sf)) then
              F_val m' r_sf
            else 0) =
        ∑ mr ∈ S_pairs, F_val mr.1 mr.2 := by
      have h1 : ∀ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
          (∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
            if (m' ^ 2 * r_sf) ∣ q_odd ∧ Squarefree (q_odd / (m' ^ 2 * r_sf)) ∧ Nat.Coprime g (q_odd / (m' ^ 2 * r_sf)) then
              F_val m' r_sf else 0) =
          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => r.divisors.card ≤ T_bad),
            if R_small ≤ m' ^ 2 * r_sf ∧ m' ^ 2 * r_sf ≤ R_hi ∧ (m' ^ 2 * r_sf) ∣ q_odd ∧
               Squarefree (q_odd / (m' ^ 2 * r_sf)) ∧ Nat.Coprime g (q_odd / (m' ^ 2 * r_sf)) then
              F_val m' r_sf else 0 := fun m' _ => by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp only [Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl h1, ← Finset.sum_product', ← Finset.sum_filter]
    rw [hsigma]
    refine Finset.sum_bij (fun r _ => (sqfRootSeam r, sqfCoreSeam r)) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrA, hR1, hR2⟩
      rcases Finset.mem_filter.mp hrA with ⟨hr_div, hsf_q, hcop_q⟩
      have hr_q : r ∣ q_odd := Nat.dvd_of_mem_divisors hr_div
      have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_q (by omega)
      have hr_odd : Odd r := odd_of_dvd_odd hq_odd_odd hr_q
      have hfac := sqfRootSeam_sq_mul_sqfCoreSeam hr_pos
      have hm_pos := sqfRootSeam_pos hr_pos
      have hc_pos := sqfCoreSeam_pos hr_pos
      have hc_sf := sqfCoreSeam_squarefree hr_pos
      have hm_odd : Odd (sqfRootSeam r) := odd_of_dvd_odd hr_odd (dvd_trans ⟨sqfRootSeam r, sq _⟩ ⟨sqfCoreSeam r, hfac.symm⟩)
      have hc_odd : Odd (sqfCoreSeam r) := odd_of_dvd_odd hr_odd ⟨sqfRootSeam r ^ 2, by linarith⟩
      have hm_le : sqfRootSeam r ≤ B_sq := by
        by_contra hgt; exact hno_sq' (sqfRootSeam r) (by omega) (dvd_trans ⟨sqfCoreSeam r, hfac.symm⟩ hr_q)
      have hc_le : sqfCoreSeam r ≤ R_hi := (Nat.le_of_dvd hr_pos ⟨sqfRootSeam r ^ 2, by linarith⟩).trans hR2
      have hc_tau : (sqfCoreSeam r).divisors.card ≤ T_bad := by
        have hc_Δ : sqfCoreSeam r ∣ Δ := dvd_trans ⟨sqfRootSeam r ^ 2, by linarith⟩
          (dvd_trans hr_q (dvd_trans hq_dvd_Δ' hΔ'_dvd_Δ))
        exact (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hc_Δ)).trans htau_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_odd⟩,
          Finset.mem_filter.mpr ⟨?_, hc_tau⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hc_pos, hc_le⟩, hc_odd, hc_sf⟩
      · rwa [hfac]
      · rwa [hfac]
      · rwa [hfac]
      · rwa [hfac]
      · rwa [hfac]
    · intro r₁ hr₁ r₂ hr₂ heq
      have hr1_pos : 1 ≤ r₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1) (by omega)
      have hr2_pos : 1 ≤ r₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1) (by omega)
      have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
      dsimp only at h1 h2
      rw [← sqfRootSeam_sq_mul_sqfCoreSeam hr1_pos, ← sqfRootSeam_sq_mul_sqfCoreSeam hr2_pos, h1, h2]
    · intro mr hmr
      rcases Finset.mem_filter.mp hmr with ⟨hpr, hR1, hR2, hdvd, hsf_q, hcop_q⟩
      rcases Finset.mem_product.mp hpr with ⟨hm, hc⟩
      have hm1 : 1 ≤ mr.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hc_sf : Squarefree mr.2 := by
        have := (Finset.mem_filter.mp hc).1
        simp only [oddSqf, Finset.mem_filter] at this; exact this.2.2
      have hpos : 1 ≤ mr.1 ^ 2 * mr.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have huniq := sqf_decomp_seam_unique (sqfRootSeam_pos hpos) hm1 (sqfCoreSeam_squarefree hpos) hc_sf
        (sqfRootSeam_sq_mul_sqfCoreSeam hpos)
      refine ⟨mr.1 ^ 2 * mr.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hsf_q, hcop_q⟩, hR1, hR2⟩,
        Prod.ext huniq.1 huniq.2⟩
    · intro r hr
      have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1) (by omega)
      dsimp only [F_val]; rw [sqfRootSeam_sq_mul_sqfCoreSeam hr_pos]
  -- Step 4: Bound the `R_out` tail (`r < R_small` or `r > R_hi` => `|log(d/D)| ≥ log W`)
  let g_R : ℕ → ℂ := fun r =>
    ((Real.exp (-(Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
    (jacobiSym (z₁'.re * z₂'.re) (sqfCoreSeam r) : ℂ)
  have hsplit_R : (∑ r ∈ R_all, g_R r) = (∑ r ∈ R_mid, g_R r) + (∑ r ∈ R_out, g_R r) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext r; simp only [R_mid, R_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hgoal_rew :
      (∑ d ∈ D_lhs, ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
          (jacobiSym (z₁.1 * z₂.1) d : ℂ)) -
      (spinFac : ℂ) *
        (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
          ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                else 0) =
      (spinFac : ℂ) * ∑ r ∈ R_out, g_R r := by
    rw [hstep1, hstep2]
    change (spinFac : ℂ) * (∑ r ∈ R_all, g_R r) - (spinFac : ℂ) * _ = _
    rw [hsplit_R, mul_add]
    change (spinFac : ℂ) * (∑ r ∈ R_mid, g_R r) + (spinFac : ℂ) * (∑ r ∈ R_out, g_R r) - (spinFac : ℂ) * _ = _
    have hR' : (∑ r ∈ R_mid, g_R r) =
        ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
          ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
                if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                  ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                else 0 := hR_mid_eq
    rw [hR', add_sub_cancel_left]
  rw [hgoal_rew, norm_mul]
  have hspin_norm : ‖(spinFac : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    have habs_le : ∀ {x y : ℤ}, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun {x y} hx hy => by
      rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy
    have hjs1 : ∀ a b, |(jacobiSym a b : ℤ)| ≤ 1 := fun a b => by
      rcases jacobiSym.trichotomy a b with h | h | h <;> (rw [h]; norm_num)
    have hite1 : ∀ (P : Prop) [Decidable P], |(if P then (-1 : ℤ) else 1)| ≤ 1 := fun P _ => by split_ifs <;> norm_num
    have hsp1 : |gSpin z₁'| ≤ 1 := by
      rcases sq_eq_one_iff.mp (gSpin_sq_eq_one hz₁'_prim) with h1 | h1 <;> (rw [h1]; norm_num)
    have hsp2 : |gSpin z₂'| ≤ 1 := by
      rcases sq_eq_one_iff.mp (gSpin_sq_eq_one hz₂'_prim) with h1 | h1 <;> (rw [h1]; norm_num)
    have hZ : |spinFac| ≤ 1 := by
      dsimp only [spinFac]
      refine habs_le ?_ hsp2; refine habs_le ?_ hsp1; refine habs_le ?_ (hite1 _)
      refine habs_le ?_ (hjs1 _ _); refine habs_le ?_ (hjs1 _ _); refine habs_le ?_ (hjs1 _ _)
      refine habs_le ?_ (hjs1 _ _); refine habs_le ?_ (hjs1 _ _); exact habs_le (hjs1 _ _) (hjs1 _ _)
    exact_mod_cast hZ
  have hRout_norm : ‖∑ r ∈ R_out, g_R r‖ ≤
      (Δ.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_out : ∀ r ∈ R_out, ‖g_R r‖ ≤ Real.exp (-(Real.log W ^ 2)) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrA, hout⟩
      have hr_q : r ∣ q_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrA).1
      have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_q (by omega)
      have hd_pos : 1 ≤ q_odd / r := Nat.div_pos (Nat.le_of_dvd hq_odd_pos hr_q) (by omega)
      have hmul_q : (q_odd / r) * r = q_odd := Nat.div_mul_cancel hr_q
      have hmul_qR : ((q_odd / r : ℕ) : ℝ) * (r : ℝ) = (q_odd : ℝ) := by exact_mod_cast hmul_q
      have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
      have hrposR : (0 : ℝ) < (r : ℝ) := by positivity
      have hdposR : (0 : ℝ) < ((q_odd / r : ℕ) : ℝ) := by positivity
      have hexp_le : Real.exp (-(Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ^ 2)) ≤ Real.exp (-(Real.log W ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hsq_ge : Real.log W ^ 2 ≤ Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ^ 2 := by
          by_cases hlt : r < R_small
          · have hΔ'_ge : (Δ_cut : ℝ) ≤ (Δ'.natAbs : ℝ) := by
              rw [hΔ'_nat]; exact_mod_cast hΔ_ge
            have he_leR : ((2 ^ e : ℕ) : ℝ) ≤ (E_bad : ℝ) := by
              rw [← hΔ'_nat] at he_le; exact_mod_cast he_le
            have hq_ge : (D : ℝ) * W * (R_small : ℝ) ≤ (q_odd : ℝ) := by
              have hfacR : (Δ'.natAbs : ℝ) = ((2 ^ e : ℕ) : ℝ) * (p : ℝ) ^ 2 * (q_odd : ℝ) := by
                have := congr_arg (Nat.cast (R := ℝ)) hΔ'_fac
                simpa [Nat.cast_mul, Nat.cast_pow] using this
              have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.pos; positivity
              have h1 : (E_bad : ℝ) * (p : ℝ) ^ 2 * ((D : ℝ) * W * (R_small : ℝ)) ≤
                  (E_bad : ℝ) * (p : ℝ) ^ 2 * (q_odd : ℝ) := by
                calc (E_bad : ℝ) * (p : ℝ) ^ 2 * ((D : ℝ) * W * (R_small : ℝ))
                    = (E_bad : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ) := by ring
                  _ ≤ (Δ_cut : ℝ) := hΔ_cond
                  _ ≤ (Δ'.natAbs : ℝ) := hΔ'_ge
                  _ = ((2 ^ e : ℕ) : ℝ) * (p : ℝ) ^ 2 * (q_odd : ℝ) := hfacR
                  _ ≤ (E_bad : ℝ) * (p : ℝ) ^ 2 * (q_odd : ℝ) := by gcongr
              have hEp2_pos : (0 : ℝ) < (E_bad : ℝ) * (p : ℝ) ^ 2 := by
                have hE1 : (0 : ℝ) < (E_bad : ℝ) := by
                  have hE_ge1 : 1 ≤ E_bad :=
                    (Nat.one_le_pow e 2 (by norm_num)).trans (by simpa [e, hΔ'_nat] using he_le)
                  positivity
                positivity
              exact le_of_mul_le_mul_left h1 hEp2_pos
            have hr_le : (r : ℝ) ≤ (R_small : ℝ) := by exact_mod_cast hlt.le
            have hdiv_ge : W ≤ ((q_odd / r : ℕ) : ℝ) / (D : ℝ) := by
              rw [le_div_iff₀ hDpos]
              have hmr : W * (D : ℝ) * (r : ℝ) ≤ ((q_odd / r : ℕ) : ℝ) * (r : ℝ) := by
                rw [hmul_qR]
                calc W * (D : ℝ) * (r : ℝ) = (D : ℝ) * W * (r : ℝ) := by ring
                  _ ≤ (D : ℝ) * W * (R_small : ℝ) := mul_le_mul_of_nonneg_left hr_le (by positivity)
                  _ ≤ (q_odd : ℝ) := hq_ge
              exact le_of_mul_le_mul_right hmr hrposR
            have hlog_ge : Real.log W ≤ Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) :=
              Real.log_le_log (by linarith) hdiv_ge
            exact pow_le_pow_left₀ (Real.log_nonneg hW) hlog_ge 2
          · have hgt : R_hi < r := by omega
            have hΔ_le : (Δ : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by exact_mod_cast z2Det_natAbs_le_of_mem_boxPrimOdd hz₁B hz₂B
            have hq_le : (p : ℝ) ^ 2 * (q_odd : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
              have h1 : p ^ 2 * q_odd ≤ Δ := Nat.le_of_dvd hΔ_pos
                (dvd_trans ⟨2 ^ e, by rw [hΔ'_fac]; ring⟩ hΔ'_dvd_Δ)
              have h1R : (p : ℝ) ^ 2 * (q_odd : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast h1
              exact h1R.trans hΔ_le
            have hr_ge : (R_hi : ℝ) ≤ (r : ℝ) := by exact_mod_cast hgt.le
            have hdiv_le : ((q_odd / r : ℕ) : ℝ) / (D : ℝ) ≤ 1 / W := by
              rw [div_le_div_iff₀ hDpos (by linarith : (0 : ℝ) < W), one_mul]
              have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.pos; positivity
              have h1 : (p : ℝ) ^ 2 * (((q_odd / r : ℕ) : ℝ) * W * (r : ℝ)) ≤ (p : ℝ) ^ 2 * ((D : ℝ) * (r : ℝ)) := by
                calc (p : ℝ) ^ 2 * (((q_odd / r : ℕ) : ℝ) * W * (r : ℝ))
                    = ((p : ℝ) ^ 2 * (q_odd : ℝ)) * W := by rw [← hmul_qR]; ring
                  _ ≤ (2 * (L : ℝ) ^ 2) * W := mul_le_mul_of_nonneg_right hq_le (by linarith)
                  _ ≤ (p : ℝ) ^ 2 * (D : ℝ) * (R_hi : ℝ) := hRhi_cond
                  _ ≤ (p : ℝ) ^ 2 * (D : ℝ) * (r : ℝ) := by gcongr
                  _ = (p : ℝ) ^ 2 * ((D : ℝ) * (r : ℝ)) := by ring
              have h2 := le_of_mul_le_mul_left h1 hp2pos
              exact le_of_mul_le_mul_right h2 hrposR
            have hlog_le : Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ≤ -Real.log W := by
              have h1 := Real.log_le_log (by positivity) hdiv_le
              rwa [one_div, Real.log_inv] at h1
            have hneg : Real.log W ≤ -Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) := le_neg.mpr hlog_le
            calc Real.log W ^ 2 ≤ (-Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (Real.log_nonneg hW) hneg 2
              _ = Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ^ 2 := neg_sq _
        exact neg_le_neg hsq_ge
      dsimp only [g_R]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_intCast]
      have hj : |(jacobiSym (z₁'.re * z₂'.re) (sqfCoreSeam r) : ℝ)| ≤ 1 := by
        rcases jacobiSym.trichotomy (z₁'.re * z₂'.re) (sqfCoreSeam r) with h | h | h <;> (rw [h]; norm_num)
      calc Real.exp (-(Real.log (((q_odd / r : ℕ) : ℝ) / (D : ℝ)) ^ 2)) *
            |(jacobiSym (z₁'.re * z₂'.re) (sqfCoreSeam r) : ℝ)|
          ≤ Real.exp (-(Real.log W ^ 2)) * 1 := mul_le_mul hexp_le hj (abs_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (-(Real.log W ^ 2)) := mul_one _
    have hcard_Rout : R_out.card ≤ Δ.divisors.card := by
      have hsub : R_out ⊆ Δ.divisors := by
        intro r hr
        have hr_q : r ∣ q_odd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        exact Nat.mem_divisors.mpr ⟨dvd_trans hr_q (dvd_trans hq_dvd_Δ' hΔ'_dvd_Δ), by omega⟩
      exact Finset.card_le_card hsub
    calc _ ≤ ∑ _r ∈ R_out, Real.exp (-(Real.log W ^ 2)) := Finset.sum_le_sum hterm_out
      _ = (R_out.card : ℝ) * Real.exp (-(Real.log W ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Rout) (Real.exp_nonneg _)
  calc ‖(spinFac : ℂ)‖ * ‖∑ r ∈ R_out, g_R r‖
      ≤ 1 * ((Δ.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2))) :=
        mul_le_mul hspin_norm hRout_norm (norm_nonneg _) (by norm_num)
    _ = (Δ.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2)) := one_mul _

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

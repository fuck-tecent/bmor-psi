import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdBounds

/-!
# Smooth-Product Watt Sieve: Range 2 `(m₂, f₂)`-Poisson 4-Case Bound

Exports `range2_m2_f2_poisson_eval`, combining `m₂`-Poisson (`poisson_twisted_c2`),
`r₂ = 0` (Case 2.2), and `r₂ ≠ 0` (`range2_inner_fiber_eval` + Cases 2.3, 2.4, 2.5).
-/

noncomputable section

open scoped BigOperators Classical ComplexConjugate FourierTransform Topology
open Filter MeasureTheory Set Real
open Goldbach.Dyadic2k.HighModulus

namespace Bfi47Spec.Watt

/-- Summability of `r ↦ (1 + A * |r|)⁻¹ ^ 4` over `r ≠ 0` (`A > 0`). -/
private theorem summable_inv_one_add_pow4_ne_zero {A : ℝ} (hA : 0 < A) :
    Summable (fun r : ℤ => if r = 0 then (0 : ℝ) else (1 + A * |(r : ℝ)|)⁻¹ ^ 4) := by
  have hpos : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
    (f := fun r : ℤ => A⁻¹ ^ 2 * (if r = 0 then (0 : ℝ) else ((r.natAbs : ℝ) ^ (2 : ℝ))⁻¹))
    (fun r => ?_) ?_
  · split_ifs with hr
    · simp
    · have hbase : A * |(r : ℝ)| ≤ 1 + A * |(r : ℝ)| := by linarith
      have hge1 : (1 : ℝ) ≤ 1 + A * |(r : ℝ)| := by linarith [mul_nonneg hA.le (abs_nonneg (r : ℝ))]
      have h42 : (1 + A * |(r : ℝ)|) ^ 2 ≤ (1 + A * |(r : ℝ)|) ^ 4 := pow_le_pow_right₀ hge1 (by omega)
      have hinv : (1 + A * |(r : ℝ)|)⁻¹ ^ 4 ≤ (A * |(r : ℝ)|)⁻¹ ^ 2 := by
        rw [inv_pow, inv_pow]
        refine inv_anti₀ (by have : 0 < |(r : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hr); positivity) ?_
        exact (pow_le_pow_left₀ (by positivity) hbase 2).trans h42
      refine hinv.trans_eq ?_
      rw [Real.rpow_two, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, mul_inv, mul_pow, inv_pow, inv_pow]
  · refine Summable.mul_left _ ?_
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · exact hpos.congr fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hn]
    · exact hpos.congr fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hn]

/-- Single `(w, ν)` summability and 3-case (`2.3`, `2.4`, `2.5`) bound inside Range 2. -/
private theorem range2_wν_bound {Φ₂ W₂ : ℝ → ℂ} {F₂ M₂ KΦ KW : ℝ}
    {R c₀ A₀ h w ν : ℕ} [NeZero R] {l σ : ℤ}
    (hF₂ : 0 < F₂) (hM₂ : 0 < M₂) (hKΦ : 0 ≤ KΦ) (hKW : 0 ≤ KW)
    (hc₀ : 1 ≤ c₀) (hA₀ : 1 ≤ A₀) (hcop_c₀ : R.Coprime c₀)
    (hl : l ≠ 0) (hσ : |σ| = 1)
    (hh_dvd : h ∣ R) (hw_dvd : w ∣ h) (hν_dvd : ν ∣ R / h)
    (hcopB : (R / h).Coprime (A₀ / Nat.gcd h A₀))
    (hw : w.Coprime (R / h) ∧ ((h / w : ℕ) : ℤ) ∣ l)
    (hΦ_sm : ContDiff ℝ 4 Φ₂) (hΦ_supp : ∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ)))
    (hFW_R' : ∀ r₂' : ℤ,
      ‖𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ))‖ ≤ 24 * KW * M₂ * (1 + (M₂ / ((R / h : ℕ) : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4) :
    let h₁ := Nat.gcd h A₀
    let h₂ := h / h₁
    let R' := R / h
    let B_f := A₀ / h₁
    let h_l := h / w
    let l' : ℤ := l / (h_l : ℤ)
    let term_wν : ℤ → ℂ := fun r₂' =>
      if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then 0 else
      𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) *
        (((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) * ((ArithmeticFunction.moebius ν : ℤ) : ℂ) *
          ∑' k_f : ℤ,
            if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
            then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
            else 0)
    Summable (fun r₂' : ℤ => ‖term_wν r₂'‖) ∧
      ‖∑' r₂' : ℤ, term_wν r₂'‖ ≤
        576 * KΦ * KW * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (
          (if ((R' / ν : ℕ) : ℤ) ∣ l' then 8 * (R' : ℝ) / M₂ else 0) +
          (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ)) +
          ∑ ν₁ ∈ ν.divisors,
            let ν₂ := ν / ν₁
            ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
              ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                  l' * (B_f : ℤ) * σ * (ν : ℤ)
                if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                  (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                    (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                else 0) := by
  intro h₁ h₂ R' B_f h_l l' term_wν
  have hR_pos : 0 < R := NeZero.pos R
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh_dvd hR_pos
  have hR'_pos : 0 < R' := Nat.div_pos (Nat.le_of_dvd hR_pos hh_dvd) hh_pos
  have hR'_R : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
  have hh₁_pos : 0 < h₁ := Nat.gcd_pos_of_pos_left A₀ hh_pos
  have hh₂_pos : 0 < h₂ := Nat.div_pos (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h A₀)) hh₁_pos
  have hh₂_R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast hh₂_pos
  have hν_pos : 0 < ν := Nat.pos_of_dvd_of_pos hν_dvd hR'_pos
  have hν_R : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
  have hw_pos : 0 < w := Nat.pos_of_dvd_of_pos hw_dvd hh_pos
  have hcop_R'c₀ : R'.Coprime c₀ := hcop_c₀.coprime_dvd_left (Nat.div_dvd_of_dvd hh_dvd)
  have hσ_sq : σ * σ = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hσ with h | h <;> rw [h] <;> decide
  have hσ_ne : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  have hprod_pos : (0 : ℝ) < ((h₂ * ν : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hh₂_pos hν_pos
  have hΦs := fourier_scaled_bump_c4 hF₂ hKΦ hprod_pos hΦ_sm hΦ_supp hΦ_bd
  have hl'_ne : l' ≠ 0 := by
    intro h0
    have := Int.mul_ediv_cancel' hw.2
    rw [show l / (h_l : ℤ) = 0 from h0, mul_zero] at this
    exact hl this.symm
  set F_sub : ℝ := F₂ / ((h₂ : ℝ) * (ν : ℝ))
  have hFsub_eq : F₂ / ((h₂ * ν : ℕ) : ℝ) = F_sub := by unfold F_sub; push_cast; rfl
  have hFsub_pos : 0 < F_sub := by unfold F_sub; positivity
  have hFΦ_dec (k_f : ℤ) :
      ‖𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))‖ ≤
        24 * KΦ * F_sub * (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4 := by
    have h1 := hΦs.2.2 ((k_f : ℝ) / (R' : ℝ))
    rw [hFsub_eq] at h1
    refine h1.trans_eq ?_
    have habs : F_sub * |(k_f : ℝ) / (R' : ℝ)| = (F_sub / (R' : ℝ)) * |(k_f : ℝ)| := by
      rw [abs_div, abs_of_pos hR'_R]; ring
    rw [habs]

  let K_pref : ℝ := 576 * KΦ * KW * (h_l : ℝ) * M₂ * F_sub
  have hKpref_nn : 0 ≤ K_pref := by unfold K_pref; positivity
  let f23 (r₂' : ℤ) : ℝ :=
    if r₂' = 0 then 0 else
    if ((R' / ν : ℕ) : ℤ) ∣ l' then (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 else 0
  let f24 (r₂' : ℤ) : ℝ :=
    if r₂' = 0 then 0 else
    ∑' k_f : ℤ, if k_f = 0 then (0 : ℝ) else
      if k_f * r₂' * ((w * c₀ : ℕ) : ℤ) = l' * (B_f : ℤ) * σ * (ν : ℤ) then 1 else 0
  let f25_nu1 (ν₁ : ℕ) (r₂' : ℤ) : ℝ :=
    let ν₂ := ν / ν₁
    if r₂' = 0 ∨ ¬ ((ν₂ : ℤ) ∣ r₂') then 0 else
    ∑' k_f : ℤ, if k_f = 0 ∨ ¬ ((ν₁ : ℤ) ∣ k_f) then (0 : ℝ) else
      let N_c : ℤ := k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
      if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
        (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4
      else 0
  have hpt (r₂' : ℤ) :
      ‖term_wν r₂'‖ ≤ K_pref * (f23 r₂' + f24 r₂' + ∑ ν₁ ∈ ν.divisors, f25_nu1 ν₁ r₂') := by
    unfold term_wν
    by_cases hr : r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs
    · rw [ite_eq_left hr, norm_zero]
      refine mul_nonneg hKpref_nn (add_nonneg (add_nonneg ?_ ?_) ?_)
      · unfold f23; split_ifs <;> positivity
      · unfold f24; split_ifs
        · exact le_rfl
        · exact tsum_nonneg fun k => by split_ifs <;> positivity
      · exact Finset.sum_nonneg fun ν₁ _ => by
          unfold f25_nu1; dsimp only; split_ifs
          · exact le_rfl
          · exact tsum_nonneg fun k => by split_ifs <;> positivity
    · push Not at hr
      rw [ite_eq_right (by tauto), norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := hFW_R' r₂'
      have h2 := norm_moebius_C_le_one w
      have h3 := norm_moebius_C_le_one ν
      -- Bound the `∑' k_f` by splitting into `k_f = 0`, `k_f ≠ 0 ∧ N_c = 0`, `k_f ≠ 0 ∧ N_c ≠ 0`!
      have hkf_sum_norm : Summable (fun k_f : ℤ =>
          ‖if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
           then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
           else 0‖) := by
        have hdom : Summable (fun k_f : ℤ => (24 * KΦ * F_sub) *
            ((if k_f = 0 then (1 : ℝ) else 0) +
             (if k_f = 0 then (0 : ℝ) else (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4))) :=
          ((summable_ite_eq_single (0 : ℤ) (1 : ℝ)).add (summable_inv_one_add_pow4_ne_zero (A := F_sub / (R' : ℝ)) (by positivity))).mul_left _
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k_f => ?_) hdom
        split_ifs with hd hk0
        · subst hk0; simpa using hFΦ_dec 0
        · simpa using hFΦ_dec k_f
        · simp; positivity
        · simp; positivity
      -- Summability of each of the 3 split `k_f`-pieces:
      let g0 (k_f : ℤ) : ℝ :=
        if k_f = 0 ∧ ((R' / ν : ℕ) : ℤ) ∣ l' then (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 else 0
      let g1 (k_f : ℤ) : ℝ :=
        if k_f = 0 then (0 : ℝ) else
          if k_f * r₂' * ((w * c₀ : ℕ) : ℤ) = l' * (B_f : ℤ) * σ * (ν : ℤ) then 1 else 0
      let g2 (ν₁ : ℕ) (k_f : ℤ) : ℝ :=
        let ν₂ := ν / ν₁
        if r₂' = 0 ∨ ¬ ((ν₂ : ℤ) ∣ r₂') then 0 else
        if k_f = 0 ∨ ¬ ((ν₁ : ℤ) ∣ k_f) then (0 : ℝ) else
          let N_c : ℤ := k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
          if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
            (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4
          else 0
      have hg0_sum : Summable g0 :=
        Summable.of_nonneg_of_le (fun _ => by unfold g0; split_ifs <;> positivity)
          (fun k => by
            unfold g0
            by_cases hk : k = 0
            · subst hk; simp only [true_and, ite_true]; split_ifs; exact le_rfl; positivity
            · simp [hk])
          (summable_ite_eq_single (0 : ℤ) ((1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4))
      have hg1_sum : Summable g1 := by
        have hD_ne : l' * (B_f : ℤ) * σ * (ν : ℤ) ≠ 0 := by
          have hBf_pos : 0 < B_f := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right h A₀)) hh₁_pos
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl'_ne (by exact_mod_cast hBf_pos.ne')) hσ_ne)
            (by exact_mod_cast hν_pos.ne')
        let k₀ : ℤ := (l' * (B_f : ℤ) * σ * (ν : ℤ)) / (r₂' * ((w * c₀ : ℕ) : ℤ))
        refine Summable.of_nonneg_of_le (fun _ => by unfold g1; split_ifs <;> positivity)
          (fun k => ?_) (summable_ite_eq_single k₀ (1 : ℝ))
        unfold g1
        by_cases hk0 : k = 0
        · rw [ite_eq_left hk0]; split_ifs <;> norm_num
        · rw [ite_eq_right hk0]
          by_cases heq : k * r₂' * ((w * c₀ : ℕ) : ℤ) = l' * (B_f : ℤ) * σ * (ν : ℤ)
          · have hrM : r₂' * ((w * c₀ : ℕ) : ℤ) ≠ 0 :=
              mul_ne_zero hr.1 (by exact_mod_cast (Nat.mul_pos hw_pos (by omega)).ne')
            have hkeq : k = k₀ := by
              unfold k₀
              have hmul : k * (r₂' * ((w * c₀ : ℕ) : ℤ)) = l' * (B_f : ℤ) * σ * (ν : ℤ) := by linarith
              rw [← hmul, Int.mul_ediv_cancel _ hrM]
            rw [ite_eq_left heq, ite_eq_left hkeq]
          · rw [ite_eq_right heq]; split_ifs <;> norm_num
      have hg2_sum (ν₁ : ℕ) : Summable (g2 ν₁) := by
        refine Summable.of_nonneg_of_le (fun _ => by unfold g2; dsimp only; split_ifs <;> positivity)
          (fun k => ?_) ((summable_inv_one_add_pow4_ne_zero (A := F_sub / (R' : ℝ)) (by positivity)).mul_left
            ((1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4))
        unfold g2; dsimp only
        by_cases hk0 : k = 0
        · simp [hk0]
        · rw [ite_eq_right hk0]; split_ifs <;> try (simp; positivity)
          exact le_rfl
      have hkf_point (k_f : ℤ) :
          (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 *
            ‖if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
             then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
             else 0‖ ≤
            (24 * KΦ * F_sub) * (g0 k_f + g1 k_f + ∑ ν₁ ∈ ν.divisors, g2 ν₁ k_f) := by
        by_cases hd : (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
        · rw [ite_eq_left hd]
          have hF := hFΦ_dec k_f
          have hinv_le1 : (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 ≤ 1 := by
            refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
            linarith [mul_nonneg (by positivity : 0 ≤ M₂ / (R' : ℝ)) (abs_nonneg (r₂' : ℝ))]
          have hinv_kf_le1 : (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4 ≤ 1 := by
            refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
            linarith [mul_nonneg (by positivity : 0 ≤ F_sub / (R' : ℝ)) (abs_nonneg (k_f : ℝ))]
          by_cases hk0 : k_f = 0
          · -- Case 2.3 (`k_f = 0`): `(R' : ℤ) ∣ -l' * B_f * σ * ν` ⇒ `(R'/ν : ℤ) ∣ l'`!
            have hdiv_l' : ((R' / ν : ℕ) : ℤ) ∣ l' := by
              rw [hk0, zero_mul, zero_mul, zero_mul, zero_sub] at hd
              have hd1 : (R' : ℤ) ∣ l' * (B_f : ℤ) * (ν : ℤ) := by
                have hneg : (R' : ℤ) ∣ l' * (B_f : ℤ) * σ * (ν : ℤ) := dvd_neg.mp hd
                have hmul : l' * (B_f : ℤ) * (ν : ℤ) = (l' * (B_f : ℤ) * σ * (ν : ℤ)) * σ := by
                  calc l' * (B_f : ℤ) * (ν : ℤ) = l' * (B_f : ℤ) * (ν : ℤ) * (σ * σ) := by rw [hσ_sq, mul_one]
                    _ = (l' * (B_f : ℤ) * σ * (ν : ℤ)) * σ := by ring
                rw [hmul]; exact dvd_mul_of_dvd_left hneg σ
              have hR'eq : (R' : ℤ) = ((R' / ν : ℕ) : ℤ) * (ν : ℤ) := by
                exact_mod_cast (by rw [mul_comm]; exact (Nat.mul_div_cancel' hν_dvd).symm)
              rw [hR'eq] at hd1
              have hd2 : ((R' / ν : ℕ) : ℤ) ∣ l' * (B_f : ℤ) :=
                (mul_dvd_mul_iff_right (by exact_mod_cast hν_pos.ne' : (ν : ℤ) ≠ 0)).mp hd1
              have hcop_q : (R' / ν).Coprime B_f := hcopB.coprime_dvd_left (Nat.div_dvd_of_dvd hν_dvd)
              have hnat : (R' / ν) ∣ l'.natAbs * B_f := by
                have h1 := Int.natAbs_dvd_natAbs.mpr hd2
                rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
                exact h1
              exact Int.natCast_dvd.mpr (hcop_q.dvd_of_dvd_mul_right hnat)
            have hg0_eq : g0 k_f = (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 := by
              unfold g0; rw [ite_eq_left ⟨hk0, hdiv_l'⟩]
            have hnn1 : 0 ≤ g1 k_f := by unfold g1; rw [ite_eq_left hk0]
            have hnn2 : 0 ≤ ∑ ν₁ ∈ ν.divisors, g2 ν₁ k_f :=
              Finset.sum_nonneg fun ν₁ _ => by unfold g2; dsimp only; split_ifs <;> positivity
            calc (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * ‖𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))‖
                ≤ (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * (24 * KΦ * F_sub * 1) := by
                  gcongr; exact hF.trans (mul_le_mul_of_nonneg_left hinv_kf_le1 (by positivity))
              _ = (24 * KΦ * F_sub) * g0 k_f := by rw [hg0_eq]; ring
              _ ≤ (24 * KΦ * F_sub) * (g0 k_f + g1 k_f + ∑ ν₁ ∈ ν.divisors, g2 ν₁ k_f) := by
                  gcongr; linarith
          · by_cases hNc0 : k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ) = 0
            · -- Case 2.4 (`k_f ≠ 0`, `N_c = 0`)!
              have heq : k_f * r₂' * ((w * c₀ : ℕ) : ℤ) = l' * (B_f : ℤ) * σ * (ν : ℤ) := by
                push_cast; linarith
              have hg1_eq : g1 k_f = 1 := by unfold g1; rw [ite_eq_right hk0, ite_eq_left heq]
              have hnn0 : 0 ≤ g0 k_f := by unfold g0; split_ifs <;> positivity
              have hnn2 : 0 ≤ ∑ ν₁ ∈ ν.divisors, g2 ν₁ k_f :=
                Finset.sum_nonneg fun ν₁ _ => by unfold g2; dsimp only; split_ifs <;> positivity
              calc (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * ‖𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))‖
                  ≤ 1 * (24 * KΦ * F_sub * 1) := by
                    refine mul_le_mul hinv_le1 (hF.trans (mul_le_mul_of_nonneg_left hinv_kf_le1 (by positivity)))
                      (norm_nonneg _) zero_le_one
                _ = (24 * KΦ * F_sub) * g1 k_f := by rw [hg1_eq]; ring
                _ ≤ (24 * KΦ * F_sub) * (g0 k_f + g1 k_f + ∑ ν₁ ∈ ν.divisors, g2 ν₁ k_f) := by
                    gcongr; linarith
            · -- Case 2.5 (`k_f ≠ 0`, `N_c ≠ 0`): `ν ∣ k_f * r₂'` ⇒ pick `ν₁ := gcd ν k_f.natAbs ∈ ν.divisors`!
              have hν_dvd_prod : ν ∣ k_f.natAbs * r₂'.natAbs := by
                have h1 : (ν : ℤ) ∣ k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ) :=
                  dvd_trans (Int.natCast_dvd_natCast.mpr hν_dvd) hd
                have h2 : (ν : ℤ) ∣ k_f * (w : ℤ) * r₂' * (c₀ : ℤ) := by
                  have h3 := dvd_add h1 (dvd_mul_left (ν : ℤ) (l' * (B_f : ℤ) * σ))
                  simpa using h3
                have hnat : ν ∣ (k_f.natAbs * r₂'.natAbs) * (w * c₀) := by
                  have h4 := Int.natAbs_dvd_natAbs.mpr h2
                  have heq_abs : (k_f * (w : ℤ) * r₂' * (c₀ : ℤ)).natAbs =
                      (k_f.natAbs * r₂'.natAbs) * (w * c₀) := by
                    simp only [Int.natAbs_mul, Int.natAbs_natCast]; ring
                  rwa [heq_abs] at h4
                have hcop_νwc : ν.Coprime (w * c₀) :=
                  (hw.1.symm.coprime_dvd_left hν_dvd).mul_right (hcop_R'c₀.coprime_dvd_left hν_dvd)
                exact hcop_νwc.dvd_of_dvd_mul_right hnat
              let ν₁ := Nat.gcd ν k_f.natAbs
              have hν₁_mem : ν₁ ∈ ν.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ν k_f.natAbs, hν_pos.ne'⟩
              have hν₁_dvd_k : (ν₁ : ℤ) ∣ k_f := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ν k_f.natAbs)
              have hν₂_dvd_r : ((ν / ν₁ : ℕ) : ℤ) ∣ r₂' := by
                have hν₁_pos : 0 < ν₁ := Nat.gcd_pos_of_pos_left _ hν_pos
                have hcop_div : (ν / ν₁).Coprime (k_f.natAbs / ν₁) := Nat.coprime_div_gcd_div_gcd hν₁_pos
                have h1 : ν₁ * (ν / ν₁) ∣ ν₁ * ((k_f.natAbs / ν₁) * r₂'.natAbs) := by
                  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ν k_f.natAbs), ← mul_assoc,
                    Nat.mul_div_cancel' (Nat.gcd_dvd_right ν k_f.natAbs)]
                  exact hν_dvd_prod
                exact Int.natCast_dvd.mpr (hcop_div.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hν₁_pos).mp h1))
              have hg2_val : g2 ν₁ k_f =
                  (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4 := by
                unfold g2; dsimp only
                rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_left ⟨hNc0, hd⟩]
              have hsingle : g2 ν₁ k_f ≤ ∑ d₁ ∈ ν.divisors, g2 d₁ k_f :=
                Finset.single_le_sum (f := fun d₁ => g2 d₁ k_f)
                  (fun d₁ _ => by unfold g2; dsimp only; split_ifs <;> positivity) hν₁_mem
              have hnn0 : 0 ≤ g0 k_f := by unfold g0; split_ifs <;> positivity
              have hnn1 : 0 ≤ g1 k_f := by unfold g1; rw [ite_eq_right hk0]; split_ifs <;> positivity
              calc (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * ‖𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))‖
                  ≤ (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 *
                      (24 * KΦ * F_sub * (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4) := by gcongr
                _ = (24 * KΦ * F_sub) * g2 ν₁ k_f := by rw [hg2_val]; ring
                _ ≤ (24 * KΦ * F_sub) * (g0 k_f + g1 k_f + ∑ d₁ ∈ ν.divisors, g2 d₁ k_f) := by
                    gcongr; linarith
        · rw [ite_eq_right hd, norm_zero, mul_zero]
          refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)
          · unfold g0; split_ifs <;> positivity
          · unfold g1; split_ifs <;> positivity
          · exact Finset.sum_nonneg fun d₁ _ => by unfold g2; dsimp only; split_ifs <;> positivity
      -- Sum `hkf_point` over `k_f : ℤ`!
      have hsum_rhs : Summable (fun k_f : ℤ => (24 * KΦ * F_sub) *
          (g0 k_f + g1 k_f + ∑ ν₁ ∈ ν.divisors, g2 ν₁ k_f)) :=
        ((hg0_sum.add hg1_sum).add (summable_sum fun ν₁ _ => hg2_sum ν₁)).mul_left _
      have hkf_total :
          (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 *
            ‖∑' k_f : ℤ,
                if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
                then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
                else 0‖ ≤
            (24 * KΦ * F_sub) * (f23 r₂' + f24 r₂' + ∑ ν₁ ∈ ν.divisors, f25_nu1 ν₁ r₂') := by
        let kf_t (k_f : ℤ) : ℂ :=
          if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
          then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
          else 0
        have h1 : (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * ‖∑' k_f : ℤ, kf_t k_f‖ ≤
            ∑' k_f : ℤ, (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * ‖kf_t k_f‖ := by
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hkf_sum_norm) (by positivity)
        refine h1.trans (((hkf_sum_norm.mul_left _).tsum_le_tsum hkf_point hsum_rhs).trans_eq ?_)
        rw [tsum_mul_left, Summable.tsum_add (hg0_sum.add hg1_sum)
            (summable_sum fun ν₁ _ => hg2_sum ν₁),
          Summable.tsum_add hg0_sum hg1_sum,
          Summable.tsum_finsetSum (fun ν₁ _ => hg2_sum ν₁)]
        refine congrArg ((24 * KΦ * F_sub) * ·) ?_
        have hg0_eq : (∑' k_f : ℤ, g0 k_f) = f23 r₂' := by
          unfold g0 f23
          rw [ite_eq_right hr.1]
          by_cases hd : ((R' / ν : ℕ) : ℤ) ∣ l'
          · rw [ite_eq_left hd]
            have : (fun k_f : ℤ => if k_f = 0 ∧ ((R' / ν : ℕ) : ℤ) ∣ l'
                then (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 else 0) =
              fun k_f : ℤ => if k_f = 0 then (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 else 0 :=
              funext fun k => by
                by_cases hk : k = 0
                · rw [ite_eq_left ⟨hk, hd⟩, ite_eq_left hk]
                · rw [ite_eq_right (fun h => hk h.1), ite_eq_right hk]
            rw [this, tsum_ite_eq]
          · rw [ite_eq_right hd]
            exact (tsum_congr fun k => ite_eq_right (fun h => hd h.2)).trans tsum_zero
        have hg1_eq : (∑' k_f : ℤ, g1 k_f) = f24 r₂' := by
          unfold g1 f24; rw [ite_eq_right hr.1]
        have hg2_eq (ν₁ : ℕ) : (∑' k_f : ℤ, g2 ν₁ k_f) = f25_nu1 ν₁ r₂' := by
          unfold g2 f25_nu1
          by_cases hc : r₂' = 0 ∨ ¬ ((ν / ν₁ : ℕ) : ℤ) ∣ r₂'
          · rw [ite_eq_left hc]; exact (tsum_congr fun k => ite_eq_left hc).trans tsum_zero
          · rw [ite_eq_right hc]; exact tsum_congr fun k => ite_eq_right hc
        rw [hg0_eq, hg1_eq]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun ν₁ _ => hg2_eq ν₁)
      calc ‖𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ))‖ *
            (‖((ArithmeticFunction.moebius w : ℤ) : ℂ)‖ * (h_l : ℝ) *
              ‖((ArithmeticFunction.moebius ν : ℤ) : ℂ)‖ * ‖∑' k_f : ℤ, _‖)
          ≤ (24 * KW * M₂ * (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4) *
              (1 * (h_l : ℝ) * 1 * ‖∑' k_f : ℤ, _‖) := by gcongr
        _ = (24 * KW * (h_l : ℝ) * M₂) * ((1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 * ‖∑' k_f : ℤ, _‖) := by ring
        _ ≤ (24 * KW * (h_l : ℝ) * M₂) *
              ((24 * KΦ * F_sub) * (f23 r₂' + f24 r₂' + ∑ ν₁ ∈ ν.divisors, f25_nu1 ν₁ r₂')) := by gcongr
        _ = K_pref * (f23 r₂' + f24 r₂' + ∑ ν₁ ∈ ν.divisors, f25_nu1 ν₁ r₂') := by unfold K_pref; ring
  -- Now sum `hpt` over `r₂' : ℤ` and evaluate each of the 3 pieces (`f23`, `f24`, `f25_nu1`)!
  have hf23_sum : Summable f23 := by
    refine Summable.of_nonneg_of_le (fun _ => by unfold f23; split_ifs <;> positivity)
      (fun r => by
        unfold f23
        by_cases hr : r = 0
        · simp [hr]
        · rw [ite_eq_right hr, ite_eq_right hr]; split_ifs
          · exact le_rfl
          · positivity)
      (summable_inv_one_add_pow4_ne_zero (A := M₂ / (R' : ℝ)) (by positivity))
  have hf24_sum : Summable f24 := by
    let D_val : ℤ := l' * (B_f : ℤ) * σ * (ν : ℤ)
    have hD_ne : D_val ≠ 0 := by
      have hBf_pos : 0 < B_f := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right h A₀)) hh₁_pos
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl'_ne (by exact_mod_cast hBf_pos.ne')) hσ_ne)
        (by exact_mod_cast hν_pos.ne')
    let S_fin : Finset ℤ := D_val.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})
    refine summable_of_ne_finset_zero (s := S_fin) fun r hr => ?_
    unfold f24
    by_cases hr0 : r = 0
    · rw [ite_eq_left hr0]
    · rw [ite_eq_right hr0]
      refine (tsum_congr fun k => ?_).trans tsum_zero
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0]
      · rw [ite_eq_right hk0]
        refine ite_eq_right fun heq => hr ?_
        have hrd : r ∣ D_val := ⟨k * ((w * c₀ : ℕ) : ℤ), by unfold D_val; linarith⟩
        have hnat : r.natAbs ∣ D_val.natAbs := Int.natAbs_dvd_natAbs.mpr hrd
        rw [Finset.mem_biUnion]
        refine ⟨r.natAbs, Nat.mem_divisors.mpr ⟨hnat, (Int.natAbs_pos.mpr hD_ne).ne'⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases Int.natAbs_eq r with hp | hn
        · exact Or.inl hp
        · exact Or.inr hn
  have hf25_sum (ν₁ : ℕ) : Summable (f25_nu1 ν₁) := by
    have hbound_k : (∑' k_f : ℤ, if k_f = 0 then (0 : ℝ) else (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4) ≤
        8 * (R' : ℝ) / F_sub := by
      have h1 := tsum_inv_one_add_pow4_ne_zero (A := F_sub / (R' : ℝ)) (by positivity)
      rwa [div_div_eq_mul_div] at h1
    refine Summable.of_nonneg_of_le
      (fun r => by unfold f25_nu1; dsimp only; split_ifs; exact le_rfl; exact tsum_nonneg fun k => by split_ifs <;> positivity)
      (fun r => ?_)
      ((summable_inv_one_add_pow4_ne_zero (A := M₂ / (R' : ℝ)) (by positivity)).mul_right (8 * (R' : ℝ) / F_sub))
    unfold f25_nu1; dsimp only
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [ite_eq_right hr0]
      by_cases hcond : r = 0 ∨ ¬ ((ν / ν₁ : ℕ) : ℤ) ∣ r
      · rw [ite_eq_left hcond]; positivity
      · rw [ite_eq_right hcond]
        have hdom_k : Summable (fun k_f : ℤ => (1 + (M₂ / (R' : ℝ)) * |(r : ℝ)|)⁻¹ ^ 4 *
            (if k_f = 0 then (0 : ℝ) else (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4)) :=
          (summable_inv_one_add_pow4_ne_zero (A := F_sub / (R' : ℝ)) (by positivity)).mul_left _
        have hsum_k : Summable (fun k_f : ℤ => if k_f = 0 ∨ ¬ ((ν₁ : ℤ) ∣ k_f) then (0 : ℝ) else
            let N_c : ℤ := k_f * (w : ℤ) * r * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
            if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
              (1 + (M₂ / (R' : ℝ)) * |(r : ℝ)|)⁻¹ ^ 4 * (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4
            else 0) :=
          Summable.of_nonneg_of_le (fun k => by dsimp only; split_ifs <;> positivity) (fun k => by
            by_cases hk0 : k = 0
            · simp [hk0]
            · rw [ite_eq_right hk0]; dsimp only; split_ifs <;> try (simp; positivity)
              exact le_rfl) hdom_k
        refine (hsum_k.tsum_le_tsum (fun k => by
          by_cases hk0 : k = 0
          · simp [hk0]
          · rw [ite_eq_right hk0]; dsimp only; split_ifs <;> try (simp; positivity)
            exact le_rfl) hdom_k).trans ?_
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hbound_k (by positivity)
  have hsum_all : Summable (fun r₂' : ℤ => K_pref * (f23 r₂' + f24 r₂' + ∑ ν₁ ∈ ν.divisors, f25_nu1 ν₁ r₂')) :=
    ((hf23_sum.add hf24_sum).add (summable_sum fun ν₁ _ => hf25_sum ν₁)).mul_left K_pref
  have hterm_norm_sum : Summable (fun r₂' : ℤ => ‖term_wν r₂'‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsum_all
  refine ⟨hterm_norm_sum, (norm_tsum_le_tsum_norm hterm_norm_sum).trans
    ((hterm_norm_sum.tsum_le_tsum hpt hsum_all).trans ?_)⟩
  rw [tsum_mul_left, Summable.tsum_add (hf23_sum.add hf24_sum)
      (summable_sum fun ν₁ _ => hf25_sum ν₁),
    Summable.tsum_add hf23_sum hf24_sum,
    Summable.tsum_finsetSum (fun ν₁ _ => hf25_sum ν₁)]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hKpref_nn
  · -- Evaluate `∑' r₂', f23 r₂' ≤ if (R'/ν : ℤ) ∣ l' then 8 * R' / M₂ else 0`!
    unfold f23
    by_cases hd : ((R' / ν : ℕ) : ℤ) ∣ l'
    · rw [ite_eq_left hd]
      have hcongr : (fun r₂' : ℤ => if r₂' = 0 then (0 : ℝ) else
          if ((R' / ν : ℕ) : ℤ) ∣ l' then (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 else 0) =
        fun r₂' : ℤ => if r₂' = 0 then (0 : ℝ) else (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 :=
        funext fun r => by
          by_cases hr : r = 0
          · simp [hr]
          · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_left hd]
      rw [hcongr]
      have h1 := tsum_inv_one_add_pow4_ne_zero (A := M₂ / (R' : ℝ)) (by positivity)
      rwa [div_div_eq_mul_div] at h1
    · rw [ite_eq_right hd]
      exact le_of_eq ((tsum_congr fun r => by
        by_cases hr : r = 0
        · simp [hr]
        · rw [ite_eq_right hr, ite_eq_right hd]).trans tsum_zero)
  · -- Evaluate `∑' r₂', f24 r₂' ≤ 2 * τ(|l' * B_f * ν|)`!
    have hD_ne : l' * (B_f : ℤ) * σ * (ν : ℤ) ≠ 0 := by
      have hBf_pos : 0 < B_f := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right h A₀)) hh₁_pos
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl'_ne (by exact_mod_cast hBf_pos.ne')) hσ_ne)
        (by exact_mod_cast hν_pos.ne')
    have h1 := count_prod_eq_divisors (M := w * c₀) hD_ne (Nat.mul_pos hw_pos (by omega))
    have habs_eq : (l' * (B_f : ℤ) * σ * (ν : ℤ)).natAbs = (l' * (B_f : ℤ) * (ν : ℤ)).natAbs := by
      have hσ_abs : σ.natAbs = 1 := by
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hσ with h | h <;> rw [h] <;> decide
      simp only [Int.natAbs_mul, hσ_abs, mul_one]
    rw [habs_eq] at h1
    unfold f24
    exact h1
  · -- Reindex `f25_nu1 ν₁` by `r₂' = ν₂ * r₂''` and `k_f = ν₁ * k_f'`!
    refine Finset.sum_le_sum fun ν₁ hν₁ => le_of_eq ?_
    have hν₁_dvd : ν₁ ∣ ν := (Nat.mem_divisors.mp hν₁).1
    have hν₁_pos : 0 < ν₁ := Nat.pos_of_dvd_of_pos hν₁_dvd hν_pos
    have hν₂_pos : 0 < ν / ν₁ := Nat.div_pos (Nat.le_of_dvd hν_pos hν₁_dvd) hν₁_pos
    have hstep_r : (∑' r₂' : ℤ, f25_nu1 ν₁ r₂') =
        ∑' r₂' : ℤ, if ((ν / ν₁ : ℕ) : ℤ) ∣ r₂' then f25_nu1 ν₁ r₂' else 0 :=
      tsum_congr fun r₂' => by
        by_cases hd : ((ν / ν₁ : ℕ) : ℤ) ∣ r₂'
        · rw [ite_eq_left hd]
        · rw [ite_eq_right hd]; unfold f25_nu1; rw [ite_eq_left (Or.inr hd)]
    rw [hstep_r, tsum_int_dvd_eq hν₂_pos]
    refine tsum_congr fun r₂'' => ?_
    unfold f25_nu1
    have hν₂_ne : ((ν / ν₁ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hν₂_pos.ne'
    by_cases hr0 : r₂'' = 0
    · rw [ite_eq_left hr0, ite_eq_left (Or.inl (by rw [hr0, mul_zero]))]
    · rw [ite_eq_right hr0, ite_eq_right (not_or.mpr ⟨mul_ne_zero hν₂_ne hr0, not_not.mpr (dvd_mul_right _ _)⟩)]
      have hstep_k :
          (∑' k_f : ℤ, if k_f = 0 ∨ ¬ ((ν₁ : ℤ) ∣ k_f) then (0 : ℝ) else
            let N_c : ℤ := k_f * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
            if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
              (1 + (M₂ / (R' : ℝ)) * |((((ν / ν₁ : ℕ) : ℤ) * r₂'' : ℤ) : ℝ)|)⁻¹ ^ 4 *
                (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4
            else 0) =
          ∑' k_f : ℤ, if (ν₁ : ℤ) ∣ k_f then
            (if k_f = 0 ∨ ¬ ((ν₁ : ℤ) ∣ k_f) then (0 : ℝ) else
              let N_c : ℤ := k_f * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
              if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                (1 + (M₂ / (R' : ℝ)) * |((((ν / ν₁ : ℕ) : ℤ) * r₂'' : ℤ) : ℝ)|)⁻¹ ^ 4 *
                  (1 + (F_sub / (R' : ℝ)) * |(k_f : ℝ)|)⁻¹ ^ 4
              else 0)
          else 0 := tsum_congr fun k_f => by
            by_cases hd : (ν₁ : ℤ) ∣ k_f
            · rw [ite_eq_left hd]
            · rw [ite_eq_right hd, ite_eq_left (Or.inr hd)]
      rw [hstep_k, tsum_int_dvd_eq hν₁_pos]
      refine tsum_congr fun k_f' => ?_
      have hν₁_ne : (ν₁ : ℤ) ≠ 0 := by exact_mod_cast hν₁_pos.ne'
      by_cases hk0 : k_f' = 0
      · rw [ite_eq_left hk0, ite_eq_left (Or.inl (by rw [hk0, mul_zero]))]
      · rw [ite_eq_right hk0, ite_eq_right (not_or.mpr ⟨mul_ne_zero hν₁_ne hk0, not_not.mpr (dvd_mul_right _ _)⟩)]
        have habs_r : (M₂ / (R' : ℝ)) * |((((ν / ν₁ : ℕ) : ℤ) * r₂'' : ℤ) : ℝ)| =
            (M₂ * ((ν / ν₁ : ℕ) : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)| := by
          rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (by exact_mod_cast hν₂_pos : (0 : ℝ) < ((ν / ν₁ : ℕ) : ℝ))]
          ring
        have habs_k : (F_sub / (R' : ℝ)) * |(((ν₁ : ℤ) * k_f' : ℤ) : ℝ)| =
            (F_sub * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)| := by
          rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (by exact_mod_cast hν₁_pos : (0 : ℝ) < (ν₁ : ℝ))]
          ring
        rw [habs_r, habs_k]

/-- Single `h ∈ R.divisors` bound combining `range2_inner_fiber_eval` and `range2_wν_bound`. -/
private theorem range2_h_bound {Φ₂ W₂ : ℝ → ℂ} {F₂ M₂ KΦ KW : ℝ}
    {R c₀ A₀ h : ℕ} [NeZero R] {l σ : ℤ}
    (hF₂ : 0 < F₂) (hM₂ : 0 < M₂) (hKΦ : 0 ≤ KΦ) (hKW : 0 ≤ KW)
    (hc₀ : 1 ≤ c₀) (hA₀ : 1 ≤ A₀) (hcop_c₀ : R.Coprime c₀)
    (hl : l ≠ 0) (hσ : |σ| = 1) (hh : h ∈ R.divisors)
    (hΦ_sm : ContDiff ℝ 4 Φ₂) (hΦ_supp : ∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ)))
    (hFW_decay : ∀ r₂ : ℤ, ‖𝓕 W₂ ((r₂ : ℝ) / (R : ℝ))‖ ≤ 24 * KW * M₂ * (1 + (M₂ / (R : ℝ)) * |(r₂ : ℝ)|)⁻¹ ^ 4) :
    ‖∑' r₂' : ℤ,
        if r₂' = 0 ∨ ¬ (R / h).Coprime r₂'.natAbs then (0 : ℂ)
        else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) *
          (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
            ∑ u : (ZMod R)ˣ,
              if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R)
              then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0)‖ ≤
      if h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊ then
        ∑ w ∈ h.divisors,
          if _hw : w.Coprime (R / h) ∧ ((h / w : ℕ) : ℤ) ∣ l then
            ∑ ν ∈ (R / h).divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / ((h / Nat.gcd h A₀ : ℕ) : ℝ)⌋₊),
              576 * KΦ * KW * ((h / w : ℕ) : ℝ) * M₂ * (F₂ / (((h / Nat.gcd h A₀ : ℕ) : ℝ) * (ν : ℝ))) * (
                (if (((R / h) / ν : ℕ) : ℤ) ∣ (l / ((h / w : ℕ) : ℤ)) then 8 * ((R / h : ℕ) : ℝ) / M₂ else 0) +
                (2 * (((l / ((h / w : ℕ) : ℤ)) * ((A₀ / Nat.gcd h A₀ : ℕ) : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ)) +
                ∑ ν₁ ∈ ν.divisors,
                  ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                    ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                      let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) -
                        (l / ((h / w : ℕ) : ℤ)) * ((A₀ / Nat.gcd h A₀ : ℕ) : ℤ) * σ * (ν : ℤ)
                      if N_c ≠ 0 ∧ ((R / h : ℕ) : ℤ) ∣ N_c then
                        (1 + (M₂ * ((ν / ν₁ : ℕ) : ℝ) / ((R / h : ℕ) : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                          (1 + ((F₂ / (((h / Nat.gcd h A₀ : ℕ) : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / ((R / h : ℕ) : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                      else 0)
          else 0
      else 0 := by
  let h₁ := Nat.gcd h A₀
  let h₂ := h / h₁
  let R' := R / h
  let B_f := A₀ / h₁
  let Inner : ℤ → ℂ := fun r₂ =>
    ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
      ∑ u : (ZMod R)ˣ,
        if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
        then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0
  change ‖∑' r₂' : ℤ, if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then (0 : ℂ)
      else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')‖ ≤ _
  have hR_pos : 0 < R := NeZero.pos R
  have hh_dvd : h ∣ R := (Nat.mem_divisors.mp hh).1
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh_dvd hR_pos
  have hR'_pos : 0 < R' := Nat.div_pos (Nat.le_of_dvd hR_pos hh_dvd) hh_pos
  have hhR'_eq : h * R' = R := Nat.mul_div_cancel' hh_dvd
  have hh₁_pos : 0 < h₁ := Nat.gcd_pos_of_pos_left A₀ hh_pos
  have hh₂_pos : 0 < h₂ := Nat.div_pos (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h A₀)) hh₁_pos
  have hR'_R : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
  have hh₂_R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast hh₂_pos
  have hInner_eval (r₂' : ℤ) (hr₂' : r₂' ≠ 0) (hcop_r₂' : R'.Coprime r₂'.natAbs) :=
    range2_inner_fiber_eval (A₀ := A₀) (l := l) hF₂ hKΦ hcop_c₀ hσ hh_dvd hr₂' hcop_r₂' hΦ_sm hΦ_supp hΦ_bd
  have hFW_R' (r₂' : ℤ) :
      ‖𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ))‖ ≤ 24 * KW * M₂ * (1 + (M₂ / (R' : ℝ)) * |(r₂' : ℝ)|)⁻¹ ^ 4 := by
    have hfrac : (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) = ((h : ℤ) * r₂' : ℤ) / (R : ℝ) := by push_cast; rfl
    have h1 := hFW_decay ((h : ℤ) * r₂')
    rw [hfrac]
    refine h1.trans_eq ?_
    have hdiv : (M₂ / (R : ℝ)) * |(((h : ℤ) * r₂' : ℤ) : ℝ)| = (M₂ / (R' : ℝ)) * |(r₂' : ℝ)| := by
      have hRR' : (R : ℝ) = (h : ℝ) * (R' : ℝ) := by exact_mod_cast hhR'_eq.symm
      rw [hRR', Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (by exact_mod_cast hh_pos : (0 : ℝ) < (h : ℝ))]
      field_simp [(by exact_mod_cast hh_pos : (0 : ℝ) < (h : ℝ)).ne', hR'_R.ne']
    rw [hdiv]
  by_cases hh2_le : h₂ ≤ ⌊2 * F₂⌋₊
  · rw [ite_eq_left hh2_le]
    by_cases hcopB : R'.Coprime B_f
    · let term_wν (w ν : ℕ) (r₂' : ℤ) : ℂ :=
        let h_l := h / w
        if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
          if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then 0 else
          let l' : ℤ := l / (h_l : ℤ)
          𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) *
            (((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) * ((ArithmeticFunction.moebius ν : ℤ) : ℂ) *
              ∑' k_f : ℤ,
                if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
                then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
                else 0)
        else 0
      have hterm_wν_sum (w : ℕ) (hw_mem : w ∈ h.divisors) (ν : ℕ)
          (hν : ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊)) :
          Summable (fun r₂' : ℤ => ‖term_wν w ν r₂'‖) := by
        by_cases hw : w.Coprime R' ∧ ((h / w : ℕ) : ℤ) ∣ l
        · have h1 := (range2_wν_bound hF₂ hM₂ hKΦ hKW hc₀ hA₀ hcop_c₀ hl hσ hh_dvd
            (Nat.mem_divisors.mp hw_mem).1 (Nat.mem_divisors.mp (Finset.mem_filter.mp hν).1).1
            hcopB hw hΦ_sm hΦ_supp hΦ_bd hFW_R').1
          exact h1.congr fun r₂' => by unfold term_wν; rw [dite_eq_left hw]
        · exact summable_zero.congr fun r₂' => by unfold term_wν; rw [dite_eq_right hw, norm_zero]
      have hswap :
          (∑' r₂' : ℤ,
              if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then (0 : ℂ)
              else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')) =
            ∑ w ∈ h.divisors, ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
              ∑' r₂' : ℤ, term_wν w ν r₂' := by
        have hpoint (r₂' : ℤ) :
            (if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then (0 : ℂ)
             else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')) =
            ∑ w ∈ h.divisors, ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
              term_wν w ν r₂' := by
          by_cases hr : r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs
          · rw [ite_eq_left hr]
            refine (Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun ν _ => ?_).symm
            unfold term_wν; dsimp only
            by_cases hw : w.Coprime R' ∧ ((h / w : ℕ) : ℤ) ∣ l
            · rw [dite_eq_left hw, ite_eq_left hr]
            · rw [dite_eq_right hw]
          · push Not at hr
            rw [ite_eq_right (by tauto)]
            dsimp only [Inner]
            rw [hInner_eval r₂' hr.1 hr.2, dite_eq_left hcopB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w.Coprime R' ∧ ((h / w : ℕ) : ℤ) ∣ l
            · dsimp only
              rw [dite_eq_left hw, ← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => ?_
              unfold term_wν; dsimp only; rw [dite_eq_left hw, ite_eq_right (by tauto)]; ring
            · dsimp only
              rw [dite_eq_right hw, mul_zero]
              exact (Finset.sum_eq_zero fun ν _ => by unfold term_wν; dsimp only; rw [dite_eq_right hw]).symm
        rw [tsum_congr hpoint]
        rw [Summable.tsum_finsetSum (fun w hw_mem =>
          summable_sum fun ν hν => (hterm_wν_sum w hw_mem ν hν).of_norm)]
        refine Finset.sum_congr rfl fun w hw_mem => ?_
        exact Summable.tsum_finsetSum (fun ν hν => (hterm_wν_sum w hw_mem ν hν).of_norm)
      rw [hswap]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw_mem => ?_)
      by_cases hw : w.Coprime R' ∧ ((h / w : ℕ) : ℤ) ∣ l
      · rw [dite_eq_left hw]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν hν => ?_)
        have hbd := (range2_wν_bound hF₂ hM₂ hKΦ hKW hc₀ hA₀ hcop_c₀ hl hσ hh_dvd
          (Nat.mem_divisors.mp hw_mem).1 (Nat.mem_divisors.mp (Finset.mem_filter.mp hν).1).1
          hcopB hw hΦ_sm hΦ_supp hΦ_bd hFW_R').2
        have hcongr : (∑' r₂' : ℤ, term_wν w ν r₂') =
            ∑' r₂' : ℤ,
              if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then 0 else
              𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) *
                (((ArithmeticFunction.moebius w : ℤ) : ℂ) * ((h / w : ℕ) : ℂ) * ((ArithmeticFunction.moebius ν : ℤ) : ℂ) *
                  ∑' k_f : ℤ,
                    if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - (l / ((h / w : ℕ) : ℤ)) * (B_f : ℤ) * σ * (ν : ℤ))
                    then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
                    else 0) :=
          tsum_congr fun r₂' => by unfold term_wν; rw [dite_eq_left hw]
        rw [hcongr]
        exact hbd
      · rw [dite_eq_right hw]
        have h0 : (∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊), ∑' r₂' : ℤ, term_wν w ν r₂') = 0 :=
          Finset.sum_eq_zero fun ν _ => (tsum_congr fun r₂' => by unfold term_wν; rw [dite_eq_right hw]).trans tsum_zero
        rw [h0, norm_zero]
    · have h0 : (∑' r₂' : ℤ,
          if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then (0 : ℂ)
          else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')) = 0 :=
        (tsum_congr fun r₂' => by
          by_cases hr : r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs
          · rw [ite_eq_left hr]
          · push Not at hr
            rw [ite_eq_right (by tauto)]
            dsimp only [Inner]
            rw [hInner_eval r₂' hr.1 hr.2, dite_eq_right hcopB, mul_zero]).trans tsum_zero
      rw [h0, norm_zero]
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun ν _ => mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)
        · split_ifs <;> positivity
        · positivity
        · exact Finset.sum_nonneg fun ν₁ _ => tsum_nonneg fun r => by
            split_ifs
            · exact le_rfl
            · exact tsum_nonneg fun k => by split_ifs <;> positivity
      · exact le_rfl
  · rw [ite_eq_right hh2_le]
    have hfl0 : ⌊2 * F₂ / (h₂ : ℝ)⌋₊ = 0 := by
      refine Nat.floor_eq_zero.mpr ?_
      rw [div_lt_one hh₂_R]
      have hlt : ⌊2 * F₂⌋₊ < h₂ := by omega
      have h1 : 2 * F₂ < (⌊2 * F₂⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one (2 * F₂)
      have h2 : (⌊2 * F₂⌋₊ + 1 : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast hlt
      linarith
    have h0 : (∑' r₂' : ℤ,
        if r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs then (0 : ℂ)
        else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')) = 0 :=
      (tsum_congr fun r₂' => by
        by_cases hr : r₂' = 0 ∨ ¬ R'.Coprime r₂'.natAbs
        · rw [ite_eq_left hr]
        · push Not at hr
          rw [ite_eq_right (by tauto)]
          dsimp only [Inner]
          rw [hInner_eval r₂' hr.1 hr.2]
          split_ifs with hcopB
          · have hs0 : (∑ w ∈ h.divisors,
                let h_l := h / w
                if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
                  let l' : ℤ := l / (h_l : ℤ)
                  ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
                    ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
                      ((ArithmeticFunction.moebius ν : ℤ) : ℂ) *
                        ∑' k_f : ℤ,
                          if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
                          then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
                          else 0
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun w _ => ?_
              dsimp only; split_ifs
              · have hemp : R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊) = ∅ := by
                  rw [hfl0, Finset.filter_eq_empty_iff]
                  intro ν hν; have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hν).1 hR'_pos; omega
                rw [hemp, Finset.sum_empty, mul_zero]
              · rfl
            rw [hs0, mul_zero]
          · rw [mul_zero]).trans tsum_zero
    rw [h0, norm_zero]


/-- Exact evaluation of the inner `(f₂, m₂)` Kloosterman sum for fixed `(R, l ≠ 0, c₀, A₀, σ)`
in Range 2, via `m₂`-Poisson, `r₂ = 0` vs `r₂ ≠ 0`, `range2_inner_fiber_eval`, and Cases 2.2–2.5. -/
theorem range2_m2_f2_poisson_eval {Φ₂ W₂ : ℝ → ℂ} {F₂ M₂ KΦ KW : ℝ}
    {R c₀ A₀ : ℕ} [NeZero R] {l σ : ℤ}
    (hF₂ : 0 < F₂) (hM₂ : 0 < M₂) (hKΦ : 0 ≤ KΦ) (hKW : 0 ≤ KW)
    (hc₀ : 1 ≤ c₀) (hA₀ : 1 ≤ A₀) (hcop_c₀ : R.Coprime c₀)
    (hl : l ≠ 0) (hσ : |σ| = 1)
    (hΦ_sm : ContDiff ℝ 4 Φ₂) (hΦ_supp : ∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ)))
    (hW_sm : ContDiff ℝ 4 W₂) (hW_supp : ∀ x ∉ Set.Icc (M₂ / 2) (2 * M₂), W₂ x = 0)
    (hW_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ KW * M₂ ^ (-(k : ℤ))) :
    ‖∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
        Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
          kloostermanSum R (l : ZMod R)
            ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)‖ ≤
      -- Case 2.2 (`r₂ = 0`):
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
        if R ∣ A₀ * f₂ then 2 * KΦ * KW * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0) +
      -- Cases 2.3 + 2.4 + 2.5 (`r₂ ≠ 0`, indexed by `h₁ ∈ A₀.divisors`, `h₂ ∈ Icc 1 ⌊2 F₂⌋₊` with `h = h₁ * h₂ ∣ R`):
      ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
        let h := h₁ * h₂
        if _h_dvd : h ∣ R then
          let R' := R / h
          let B_f := A₀ / h₁
          ∑ w ∈ h.divisors,
            let h_l := h / w
            if _hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
              let l' : ℤ := l / (h_l : ℤ)
              ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
                576 * KΦ * KW * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (
                  -- Case 2.3 (`k_f = 0`):
                  (if ((R' / ν : ℕ) : ℤ) ∣ l' then 8 * (R' : ℝ) / M₂ else 0) +
                  -- Case 2.4 (`k_f ≠ 0`, `N_cong = 0`):
                  (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ)) +
                  -- Case 2.5 (`k_f ≠ 0`, `N_cong ≠ 0`):
                  ∑ ν₁ ∈ ν.divisors,
                    let ν₂ := ν / ν₁
                    ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                      ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                        let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                          l' * (B_f : ℤ) * σ * (ν : ℤ)
                        if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                          (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                            (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                        else 0)
            else 0
        else 0 := by
  have hR_pos : 0 < R := NeZero.pos R
  have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hσ_sq : σ * σ = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hσ with h | h <;> rw [h] <;> decide
  have hσ_ne : σ ≠ 0 := fun h => by simp [h] at hσ
  -- Step 1: `W₂` Fourier decay and summability.
  have hFW_decay (r₂ : ℤ) :
      ‖𝓕 W₂ ((r₂ : ℝ) / (R : ℝ))‖ ≤ 24 * KW * M₂ * (1 + (M₂ / (R : ℝ)) * |(r₂ : ℝ)|)⁻¹ ^ 4 := by
    have h1 := fourier_c4_scaled_decay (a := 1 / 2) (b := 2) (L := M₂) (K := KW) (by norm_num)
      hM₂ hKW hW_sm (fun x hx => hW_supp x (fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩))
      (fun x => by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) x)
      (fun x => hW_bd 4 le_rfl x) ((r₂ : ℝ) / (R : ℝ))
    refine h1.trans_eq ?_
    have habs : M₂ * |(r₂ : ℝ) / (R : ℝ)| = (M₂ / (R : ℝ)) * |(r₂ : ℝ)| := by
      rw [abs_div, abs_of_pos hR_R]; ring
    rw [habs]; ring
  have hFW_sum : Summable (fun r₂ : ℤ => ‖𝓕 W₂ ((r₂ : ℝ) / (R : ℝ))‖) := by
    have hdom : Summable (fun r₂ : ℤ => (24 * KW * M₂) *
        (if r₂ = 0 then (1 : ℝ) else (1 + (M₂ / (R : ℝ)) * |(r₂ : ℝ)|)⁻¹ ^ 4)) := by
      have hnz : Summable (fun r₂ : ℤ => if r₂ = 0 then (0 : ℝ) else (1 + (M₂ / (R : ℝ)) * |(r₂ : ℝ)|)⁻¹ ^ 4) := by
        have hpos : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := Real.summable_nat_rpow_inv.mpr (by norm_num)
        refine Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
          (f := fun r : ℤ => ((R : ℝ) / M₂) ^ 2 * (if r = 0 then (0 : ℝ) else ((r.natAbs : ℝ) ^ (2 : ℝ))⁻¹))
          (fun r => ?_) ?_
        · split_ifs with hr
          · simp
          · have hbase : (M₂ / (R : ℝ)) * |(r : ℝ)| ≤ 1 + (M₂ / (R : ℝ)) * |(r : ℝ)| := by linarith
            have hge1 : (1 : ℝ) ≤ 1 + (M₂ / (R : ℝ)) * |(r : ℝ)| := by linarith [mul_nonneg (by positivity : 0 ≤ M₂ / (R : ℝ)) (abs_nonneg (r : ℝ))]
            have h42 : (1 + (M₂ / (R : ℝ)) * |(r : ℝ)|) ^ 2 ≤ (1 + (M₂ / (R : ℝ)) * |(r : ℝ)|) ^ 4 :=
              pow_le_pow_right₀ hge1 (by omega)
            have hinv : (1 + (M₂ / (R : ℝ)) * |(r : ℝ)|)⁻¹ ^ 4 ≤ ((M₂ / (R : ℝ)) * |(r : ℝ)|)⁻¹ ^ 2 := by
              rw [inv_pow, inv_pow]
              refine inv_anti₀ (by
                have : 0 < |(r : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hr)
                positivity) ?_
              exact (pow_le_pow_left₀ (by positivity) hbase 2).trans h42
            refine hinv.trans_eq ?_
            rw [Real.rpow_two, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, mul_inv, mul_pow, inv_div]
            ring
        · refine Summable.mul_left _ ?_
          rw [summable_int_iff_summable_nat_and_neg]
          constructor
          · exact hpos.congr fun n => by
              rcases eq_or_ne n 0 with rfl | hn
              · simp
              · simp [hn]
          · exact hpos.congr fun n => by
              rcases eq_or_ne n 0 with rfl | hn
              · simp
              · simp [hn]
      have hadd := (summable_ite_eq_single (0 : ℤ) (1 : ℝ)).add hnz
      exact (hadd.congr fun r => by split_ifs <;> ring).mul_left (24 * KW * M₂)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₂ => ?_) hdom
    refine (hFW_decay r₂).trans ?_
    split_ifs with hr
    · subst hr; simp
    · exact le_rfl
  -- Step 2: Apply `m₂`-Poisson (`poisson_twisted_c2`) for each `(f₂, u)` and pull `∑' r₂` outside!
  have hstep1 :
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
          Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
            kloostermanSum R (l : ZMod R)
              ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹)) =
        ∑' r₂ : ℤ, 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) *
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
            ∑ u : (ZMod R)ˣ,
              if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
              then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0 := by
    have hinner_m2 (f₂ : ℕ) (u : (ZMod R)ˣ) :
        (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            W₂ (m₂ : ℝ) * ZMod.stdAddChar
              (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * ((u⁻¹ : (ZMod R)ˣ) : ZMod R))) =
          ∑' r₂ : ℤ,
            if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
            then 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) else 0 := by
      let a_val : ZMod R := (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R)
      let a_int : ℤ := (a_val.val : ℤ)
      have ha_cast : (a_int : ZMod R) = a_val := by
        unfold a_int; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hrewrite :
          (∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
              W₂ (m₂ : ℝ) * ZMod.stdAddChar
                (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * ((u⁻¹ : (ZMod R)ˣ) : ZMod R))) =
            ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊, W₂ (m₂ : ℝ) * ZMod.stdAddChar ((a_int * (m₂ : ℤ) : ℤ) : ZMod R) := by
        refine Finset.sum_congr rfl fun m₂ _ => congrArg (W₂ (m₂ : ℝ) * ·) (congrArg ZMod.stdAddChar ?_)
        push_cast; rw [ha_cast]; unfold a_val; push_cast; ring
      rw [hrewrite, poisson_twisted_c2 (A := M₂ / 2) (B := 2 * M₂) (by positivity) (by linarith)
        (hW_sm.of_le (by norm_num)) hW_supp a_int,
        tsum_int_zmod_eq_shift (R := R) (fun r => 𝓕 W₂ ((r : ℝ) / (R : ℝ))) a_int]
      refine tsum_congr fun r₂ => ?_
      have hiff : ((r₂ : ZMod R) = -(a_int : ZMod R)) ↔ (a_val = -(r₂ : ZMod R)) := by
        rw [ha_cast]; constructor <;> intro h <;> rw [h, neg_neg]
      by_cases h : (r₂ : ZMod R) = -(a_int : ZMod R)
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    have hsum_single (f₂ : ℕ) (u : (ZMod R)ˣ) :
        Summable (fun r₂ : ℤ =>
          Φ₂ (f₂ : ℝ) * ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) *
            (if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
             then 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) else 0)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₂ => ?_) (hFW_sum.mul_left ‖Φ₂ (f₂ : ℝ)‖)
      have hch : ‖ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R))‖ = 1 := (ZMod.toCircle _).norm_coe
      rw [norm_mul, norm_mul, hch, mul_one]
      split_ifs
      · exact le_rfl
      · simp; positivity
    calc (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            Φ₂ (f₂ : ℝ) * W₂ (m₂ : ℝ) *
              kloostermanSum R (l : ZMod R)
                ((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹))
        = ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ u : (ZMod R)ˣ,
            Φ₂ (f₂ : ℝ) * ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) *
              ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
                W₂ (m₂ : ℝ) * ZMod.stdAddChar
                  (((((A₀ * f₂ * m₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹) * ((u⁻¹ : (ZMod R)ˣ) : ZMod R)) := by
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          simp only [kloostermanSum, AddChar.map_add_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          refine Finset.sum_congr rfl fun m₂ _ => by ring
      _ = ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ u : (ZMod R)ˣ, ∑' r₂ : ℤ,
            Φ₂ (f₂ : ℝ) * ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) *
              (if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
               then 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun u _ => ?_
          rw [hinner_m2 f₂ u, tsum_mul_left]
      _ = ∑' r₂ : ℤ, ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ u : (ZMod R)ˣ,
            Φ₂ (f₂ : ℝ) * ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) *
              (if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
               then 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) else 0) := by
          rw [Summable.tsum_finsetSum (fun f₂ _ => summable_sum fun u _ => hsum_single f₂ u)]
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          rw [Summable.tsum_finsetSum (fun u _ => hsum_single f₂ u)]
      _ = ∑' r₂ : ℤ, 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) *
            ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
              ∑ u : (ZMod R)ˣ,
                if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
                then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0 := by
          refine tsum_congr fun r₂ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hstep1]
  -- Define `Inner r₂` and prove `Summable (fun r₂ => ‖𝓕 W₂ (r₂ / R) * Inner r₂‖)`.
  let Inner (r₂ : ℤ) : ℂ :=
    ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
      ∑ u : (ZMod R)ˣ,
        if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
        then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0
  have hInner_bd (r₂ : ℤ) : ‖Inner r₂‖ ≤ (⌊2 * F₂⌋₊ : ℝ) * KΦ * (R : ℝ) := by
    unfold Inner
    refine (norm_sum_le _ _).trans ?_
    have hper (f₂ : ℕ) : ‖Φ₂ (f₂ : ℝ) * ∑ u : (ZMod R)ˣ,
        if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
        then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0‖ ≤ KΦ * (R : ℝ) := by
      rw [norm_mul]
      have h1 : ‖Φ₂ (f₂ : ℝ)‖ ≤ KΦ := by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) (f₂ : ℝ)
      have h2 : ‖∑ u : (ZMod R)ˣ,
          if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(r₂ : ZMod R)
          then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0‖ ≤ (R : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun u _ => by
          split_ifs
          · exact le_of_eq ((ZMod.toCircle _).norm_coe)
          · simp).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact_mod_cast (by rw [ZMod.card_units_eq_totient]; exact Nat.totient_le R)
      exact mul_le_mul h1 h2 (norm_nonneg _) hKΦ
    refine (Finset.sum_le_sum fun f₂ _ => hper f₂).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : (⌊2 * F₂⌋₊ + 1 - 1 : ℕ) = ⌊2 * F₂⌋₊ := by omega
    rw [hcard]; ring_nf; exact le_rfl
  have hterm_sum : Summable (fun r₂ : ℤ => 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₂ => ?_)
      (hFW_sum.mul_right ((⌊2 * F₂⌋₊ : ℝ) * KΦ * (R : ℝ)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hInner_bd r₂) (norm_nonneg _)
  -- Split `∑' r₂` into `r₂ = 0` (Case 2.2) + `r₂ ≠ 0` (grouped by `h = gcd R |r₂| ∈ R.divisors`).
  have hsplit0 :
      (∑' r₂ : ℤ, 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂) =
        𝓕 W₂ ((0 : ℝ) / (R : ℝ)) * Inner 0 +
          ∑' r₂ : ℤ, if r₂ = 0 then (0 : ℂ) else 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂ := by
    have hsub : (∑' r₂ : ℤ, if r₂ = 0 then 𝓕 W₂ ((0 : ℝ) / (R : ℝ)) * Inner 0 else (0 : ℂ)) +
        (∑' r₂ : ℤ, if r₂ = 0 then (0 : ℂ) else 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂) =
        ∑' r₂ : ℤ, 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂ := by
      have h1 : Summable (fun r₂ : ℤ => if r₂ = 0 then 𝓕 W₂ ((0 : ℝ) / (R : ℝ)) * Inner 0 else (0 : ℂ)) :=
        summable_ite_eq_single 0 _
      have h2 : Summable (fun r₂ : ℤ => if r₂ = 0 then (0 : ℂ) else 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₂ => by
          split_ifs
          · simp; positivity
          · exact le_rfl) hterm_sum.norm)
      rw [← h1.tsum_add h2]
      refine tsum_congr fun r₂ => by
        by_cases hr : r₂ = 0
        · subst hr; simp
        · simp [hr]
    rw [← hsub, tsum_ite_eq]
  change ‖∑' r₂ : ℤ, 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂‖ ≤ _
  rw [hsplit0]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  -- ===== Case 2.2 (`r₂ = 0`) =====
  · rw [norm_mul]
    have hFW0 : ‖𝓕 W₂ ((0 : ℝ) / (R : ℝ))‖ ≤ 2 * KW * M₂ := by
      have h1 := norm_fourier_compact_le (a := M₂ / 2) (b := 2 * M₂) (K := KW) (by linarith) hKW
        hW_sm.continuous hW_supp (fun x => by simpa [iteratedDeriv_zero] using hW_bd 0 (by omega) x)
        ((0 : ℝ) / (R : ℝ))
      nlinarith
    have hI0 : ‖Inner 0‖ ≤ ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, if R ∣ A₀ * f₂ then KΦ * (Nat.gcd R l.natAbs : ℝ) else 0 := by
      unfold Inner
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f₂ _ => ?_)
      have hcond (u : (ZMod R)ˣ) :
          ((((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -((0 : ℤ) : ZMod R)) ↔
            R ∣ A₀ * f₂ := by
        simp only [Int.cast_zero, neg_zero]
        have hmul0 : ((((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = 0) ↔
            ((A₀ * f₂ : ℕ) : ZMod R) = 0 := by
          constructor
          · intro h
            have h1 := congrArg (fun z : ZMod R => z * (u : ZMod R) * (c₀ : ZMod R) * (σ : ZMod R)) h
            simp only [zero_mul] at h1
            have hσR : (σ : ZMod R) * (σ : ZMod R) = 1 := by rw [← Int.cast_mul, hσ_sq, Int.cast_one]
            have hcR : (c₀ : ZMod R)⁻¹ * (c₀ : ZMod R) = 1 := by
              rw [mul_comm]
              exact ZMod.mul_inv_of_unit _ (by
                rw [← ZMod.coe_unitOfCoprime c₀ hcop_c₀.symm]; exact Units.isUnit _)
            have huR : ((u⁻¹ : (ZMod R)ˣ) : ZMod R) * (u : ZMod R) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            calc ((A₀ * f₂ : ℕ) : ZMod R)
                = ((A₀ * f₂ : ℕ) : ZMod R) * ((σ : ZMod R) * (σ : ZMod R)) *
                    ((c₀ : ZMod R)⁻¹ * (c₀ : ZMod R)) * (((u⁻¹ : (ZMod R)ˣ) : ZMod R) * (u : ZMod R)) := by
                  rw [hσR, hcR, huR, mul_one, mul_one, mul_one]
              _ = ((((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R)) *
                    (u : ZMod R) * (c₀ : ZMod R) * (σ : ZMod R) := by push_cast; ring
              _ = 0 := h1
          · intro h; rw [Int.cast_natCast, h, zero_mul, zero_mul, zero_mul]
        rw [hmul0, ZMod.natCast_eq_zero_iff]
      by_cases hdvd : R ∣ A₀ * f₂
      · rw [ite_eq_left hdvd, norm_mul]
        have hsum_kl : (∑ u : (ZMod R)ˣ,
            if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -((0 : ℤ) : ZMod R)
            then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0) = kloostermanSum R (l : ZMod R) 0 := by
          unfold kloostermanSum
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [ite_eq_left ((hcond u).mpr hdvd), zero_mul, add_zero]
        rw [hsum_kl]
        have h1 : ‖Φ₂ (f₂ : ℝ)‖ ≤ KΦ := by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by omega) (f₂ : ℝ)
        have h2 := norm_kloostermanSum_zero_right_le R hl
        exact mul_le_mul h1 h2 (norm_nonneg _) hKΦ
      · rw [ite_eq_right hdvd]
        have hsum0 : (∑ u : (ZMod R)ˣ,
            if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -((0 : ℤ) : ZMod R)
            then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => ite_eq_right (mt (hcond u).mp hdvd)
        rw [hsum0, mul_zero, norm_zero]
    calc ‖𝓕 W₂ ((0 : ℝ) / (R : ℝ))‖ * ‖Inner 0‖
        ≤ (2 * KW * M₂) * ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
            if R ∣ A₀ * f₂ then KΦ * (Nat.gcd R l.natAbs : ℝ) else 0 :=
          mul_le_mul hFW0 hI0 (norm_nonneg _) (by positivity)
      _ = ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
            if R ∣ A₀ * f₂ then 2 * KΦ * KW * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f₂ _ => by split_ifs <;> ring
  -- ===== Cases 2.3 + 2.4 + 2.5 (`r₂ ≠ 0`) =====
  · -- Partition `r₂ ≠ 0` by `h = Nat.gcd R r₂.natAbs ∈ R.divisors`, with `r₂ = h * r₂'`.
    have hnz_sum : Summable (fun r₂ : ℤ => if r₂ = 0 then (0 : ℂ) else 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r₂ => by
        split_ifs
        · simp; positivity
        · exact le_rfl) hterm_sum.norm)
    have hgroup_h :
        (∑' r₂ : ℤ, if r₂ = 0 then (0 : ℂ) else 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂) =
          ∑ h ∈ R.divisors,
            ∑' r₂' : ℤ,
              if r₂' = 0 ∨ ¬ (R / h).Coprime r₂'.natAbs then (0 : ℂ)
              else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂') := by
      have hper_h (h : ℕ) (hh : h ∈ R.divisors) :
          (∑' r₂ : ℤ, if r₂ ≠ 0 ∧ Nat.gcd R r₂.natAbs = h then 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂ else 0) =
            ∑' r₂' : ℤ,
              if r₂' = 0 ∨ ¬ (R / h).Coprime r₂'.natAbs then (0 : ℂ)
              else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂') := by
        have hh_dvd : h ∣ R := (Nat.mem_divisors.mp hh).1
        have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh_dvd hR_pos
        have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast hh_pos.ne'
        have hinj : Function.Injective (fun r₂' : ℤ => (h : ℤ) * r₂') := mul_right_injective₀ hh0
        have heq_f (r₂' : ℤ) :
            (if (h : ℤ) * r₂' ≠ 0 ∧ Nat.gcd R ((h : ℤ) * r₂').natAbs = h
             then 𝓕 W₂ (((((h : ℤ) * r₂' : ℤ) : ℝ)) / (R : ℝ)) * Inner ((h : ℤ) * r₂') else 0) =
            (if r₂' = 0 ∨ ¬ (R / h).Coprime r₂'.natAbs then (0 : ℂ)
             else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')) := by
          have hgcd_iff : (Nat.gcd R ((h : ℤ) * r₂').natAbs = h) ↔ (R / h).Coprime r₂'.natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            have hR_eq : R = h * (R / h) := (Nat.mul_div_cancel' hh_dvd).symm
            conv_lhs => rw [hR_eq]
            rw [Nat.gcd_mul_left]
            exact ⟨fun he => Nat.eq_of_mul_eq_mul_left hh_pos (by simpa using he),
              fun hc => by rw [hc.gcd_eq_one, mul_one]⟩
          have hne_iff : ((h : ℤ) * r₂' ≠ 0) ↔ r₂' ≠ 0 := by
            rw [ne_eq, mul_eq_zero, not_or]
            exact ⟨fun h => h.2, fun h => ⟨hh0, h⟩⟩
          by_cases hcond : r₂' = 0 ∨ ¬ (R / h).Coprime r₂'.natAbs
          · rw [ite_eq_left hcond]
            refine ite_eq_right fun ⟨h1, h2⟩ => hcond.elim (hne_iff.mp h1) (fun hn => hn (hgcd_iff.mp h2))
          · push Not at hcond
            rw [ite_eq_left ⟨hne_iff.mpr hcond.1, hgcd_iff.mpr hcond.2⟩, ite_eq_right (by tauto)]
            push_cast; rfl
        rw [← tsum_congr heq_f]
        exact (hinj.tsum_eq fun r₂ hr₂ => by
          simp only [Function.mem_support, ne_eq] at hr₂
          by_cases hc : r₂ ≠ 0 ∧ Nat.gcd R r₂.natAbs = h
          · have hdvd : (h : ℤ) ∣ r₂ := by
              rw [← hc.2]
              exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right R r₂.natAbs)
            rcases hdvd with ⟨r₂', rfl⟩
            exact ⟨r₂', rfl⟩
          · rw [ite_eq_right hc] at hr₂; exact absurd rfl hr₂).symm
      have hpart_sum :
          (∑' r₂ : ℤ, if r₂ = 0 then (0 : ℂ) else 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂) =
            ∑' r₂ : ℤ, ∑ h ∈ R.divisors,
              if r₂ ≠ 0 ∧ Nat.gcd R r₂.natAbs = h then 𝓕 W₂ ((r₂ : ℝ) / (R : ℝ)) * Inner r₂ else 0 := by
        refine tsum_congr fun r₂ => ?_
        by_cases hr0 : r₂ = 0
        · rw [ite_eq_left hr0]; exact (Finset.sum_eq_zero fun h _ => ite_eq_right (by simp [hr0])).symm
        · rw [ite_eq_right hr0]
          have hmem : Nat.gcd R r₂.natAbs ∈ R.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left R r₂.natAbs, hR_pos.ne'⟩
          rw [Finset.sum_eq_single (Nat.gcd R r₂.natAbs)]
          · rw [ite_eq_left ⟨hr0, rfl⟩]
          · intro h _ hne; exact ite_eq_right (fun hc => hne hc.2.symm)
          · intro hnot; exact absurd hmem hnot
      rw [hpart_sum, Summable.tsum_finsetSum]
      · exact Finset.sum_congr rfl hper_h
      · intro h _
        exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun r₂ => by
            split_ifs
            · exact le_rfl
            · simp; positivity) hterm_sum.norm)
    rw [hgroup_h]
    -- For each `h ∈ R.divisors`, evaluate `Inner (h * r₂')` via `unitFiberSum` + `f₂`-Poisson!
    -- First show `Inner (h * r₂') = 0` unless `h₂ := h / gcd h A₀ ≤ ⌊2 * F₂⌋₊`.
    have hper_h_bound (h : ℕ) (hh : h ∈ R.divisors) :=
      range2_h_bound (Φ₂ := Φ₂) (W₂ := W₂) (A₀ := A₀) (l := l) hF₂ hM₂ hKΦ hKW hc₀ hA₀ hcop_c₀ hl hσ hh hΦ_sm hΦ_supp hΦ_bd hFW_decay
    let G (h₁ h₂ : ℕ) : ℝ :=
      let h := h₁ * h₂
      if h_dvd : h ∣ R then
        let R' := R / h
        let B_f := A₀ / h₁
        ∑ w ∈ h.divisors,
          let h_l := h / w
          if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
            let l' : ℤ := l / (h_l : ℤ)
            ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
              576 * KΦ * KW * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (
                (if ((R' / ν : ℕ) : ℤ) ∣ l' then 8 * (R' : ℝ) / M₂ else 0) +
                (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ)) +
                ∑ ν₁ ∈ ν.divisors,
                  let ν₂ := ν / ν₁
                  ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                    ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                      let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                        l' * (B_f : ℤ) * σ * (ν : ℤ)
                      if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                        (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                          (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                      else 0)
          else 0
      else 0
    have hG_nn (p : ℕ × ℕ) : 0 ≤ G p.1 p.2 := by
      unfold G; dsimp only
      split_ifs
      · refine Finset.sum_nonneg fun w _ => ?_
        split_ifs
        · refine Finset.sum_nonneg fun ν _ => mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)
          · split_ifs <;> positivity
          · positivity
          · exact Finset.sum_nonneg fun ν₁ _ => tsum_nonneg fun r => by
              split_ifs
              · exact le_rfl
              · exact tsum_nonneg fun k => by split_ifs <;> positivity
        · exact le_rfl
      · exact le_rfl
    have hsum_h :
        (∑ h ∈ R.divisors,
            ‖∑' r₂' : ℤ,
                if r₂' = 0 ∨ ¬ (R / h).Coprime r₂'.natAbs then (0 : ℂ)
                else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')‖) ≤
          ∑ h ∈ R.divisors,
            if h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊ then G (Nat.gcd h A₀) (h / Nat.gcd h A₀) else 0 := by
      refine Finset.sum_le_sum fun h hh => ?_
      have h1 : ‖∑' r₂' : ℤ,
          if r₂' = 0 ∨ ¬ (R / h).Coprime r₂'.natAbs then (0 : ℂ)
          else 𝓕 W₂ (((h : ℤ) * r₂' : ℝ) / (R : ℝ)) * Inner ((h : ℤ) * r₂')‖ ≤
        if h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊ then G (Nat.gcd h A₀) (h / Nat.gcd h A₀) else 0 := by
        have hraw := hper_h_bound h hh
        have hh_dvd : h ∣ R := (Nat.mem_divisors.mp hh).1
        have hmul : Nat.gcd h A₀ * (h / Nat.gcd h A₀) = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h A₀)
        refine hraw.trans_eq ?_
        by_cases hle : h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊
        · rw [ite_eq_left hle, ite_eq_left hle]
          unfold G; simp only [hmul, dite_eq_left hh_dvd]
        · rw [ite_eq_right hle, ite_eq_right hle]
      exact h1
    refine (norm_sum_le _ _).trans (hsum_h.trans ?_)
    rw [← Finset.sum_filter]
    change _ ≤ ∑ h₁ ∈ A₀.divisors, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, G h₁ h₂
    rw [← Finset.sum_product']
    let φ : ℕ → ℕ × ℕ := fun h => (Nat.gcd h A₀, h / Nat.gcd h A₀)
    have hφ_inj : Set.InjOn φ (R.divisors.filter (fun h => h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊) : Set ℕ) := by
      intro x _ y _ hxy
      have h1 : x = (φ x).1 * (φ x).2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x A₀)).symm
      have h2 : y = (φ y).1 * (φ y).2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y A₀)).symm
      rw [h1, h2, hxy]
    have hφ_sub : (R.divisors.filter (fun h => h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊)).image φ ⊆
        A₀.divisors ×ˢ Finset.Icc 1 ⌊2 * F₂⌋₊ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨h, hh, rfl⟩
      have hh_mem := Finset.mem_filter.mp hh
      have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hh_mem.1).1 hR_pos
      have hg_pos : 0 < Nat.gcd h A₀ := Nat.gcd_pos_of_pos_left A₀ hh_pos
      rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨⟨Nat.gcd_dvd_right h A₀, by omega⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h A₀)) hg_pos, hh_mem.2⟩⟩
    calc (∑ h ∈ R.divisors.filter (fun h => h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊), G (Nat.gcd h A₀) (h / Nat.gcd h A₀))
        = ∑ p ∈ (R.divisors.filter (fun h => h / Nat.gcd h A₀ ≤ ⌊2 * F₂⌋₊)).image φ, G p.1 p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => G p.1 p.2) (fun x hx y hy hxy => hφ_inj hx hy hxy)).symm
      _ ≤ ∑ p ∈ A₀.divisors ×ˢ Finset.Icc 1 ⌊2 * F₂⌋₊, G p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun p _ _ => hG_nn p)

end Bfi47Spec.Watt
end

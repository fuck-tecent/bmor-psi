import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI3Aux
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI3Prep

/-!
# Type I Dispersion Closure (Bilinear Reduction)

Provides `boxRoughCount_bilinear_sub_gaussPos_typeI_le`: bilinear-to-Gaussian reduction
for `α ≡ 1` and `|β r| ≤ 1` supported on `oddSqfModuli D`, with error
`≪ X^(3/4) / (log X)^10` (avoiding any `C_div = X^ε` loss).
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-! ## Section 1: Non-Coprime Bilinear-to-Gaussian Reduction for `α ≡ 1` -/

section BilinearReductionTypeI

/-- For a primary primitive `w` whose odd norm `m` is divisible by `d₀ >= 1`, the count of
`k₁ ∈ Icc 1 (K / d₀)` with `w ∣ ⟨2 * d₀ * k₁, c⟩` is at most `K / m + 1`. -/
private lemma card_Icc_primary_dvd_scaled_le {w : GaussianInt} {K d₀ c : ℕ}
    (hpri : IsPrimary w) (hprim : IsPrimitive w) (hd₀ : 1 ≤ d₀) (hd₀_dvd : d₀ ∣ w.norm.natAbs) :
    ((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
      w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), (c : ℤ)⟩ : GaussianInt))).card ≤
      K / w.norm.natAbs + 1 := by
  have hre_odd : ¬ (2 : ℤ) ∣ w.re := by intro hd; have := Int.emod_eq_zero_of_dvd hd; linarith [hpri.1]
  have him_even : (2 : ℤ) ∣ w.im := Int.dvd_of_emod_eq_zero hpri.2.1
  have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have hm_pos : 0 < w.norm.natAbs := by
    have hne : w.re ≠ 0 := by intro h0; exact hre_odd (h0 ▸ dvd_zero 2)
    have hsq_pos : (0 : ℤ) < w.re ^ 2 := sq_pos_of_ne_zero hne
    have hpos : 0 < w.norm := by rw [gnorm_eq]; linarith [sq_nonneg w.im]
    omega
  have hm_odd : Odd w.norm.natAbs := by
    have h1 : ¬ (2 : ℤ) ∣ w.norm := by
      rw [gnorm_eq]; intro hd
      have h2 : (2 : ℤ) ∣ w.im ^ 2 := dvd_pow him_even (by norm_num)
      have h3 : (2 : ℤ) ∣ w.re * w.re := by
        have : w.re * w.re = w.re ^ 2 + w.im ^ 2 - w.im ^ 2 := by ring
        rw [this]; exact dvd_sub hd h2
      exact hre_odd (Int.prime_two.dvd_or_dvd h3 |>.elim id id)
    rw [Nat.odd_iff]
    by_contra hne
    have hev : 2 ∣ w.norm.natAbs := by omega
    have : (2 : ℤ) ∣ w.norm := by rw [← Int.natAbs_of_nonneg hwn_nn]; exact_mod_cast hev
    exact h1 this
  have hcop_re : Nat.Coprime w.re.natAbs w.norm.natAbs := by
    have hcop_rw : Nat.Coprime w.re.natAbs w.im.natAbs := by
      unfold IsPrimitive at hprim; rwa [Int.gcd] at hprim
    have hg : Nat.gcd w.re.natAbs w.norm.natAbs ∣ w.im.natAbs ^ 2 := by
      have h1 : (Nat.gcd w.re.natAbs w.norm.natAbs : ℤ) ∣ w.norm := by
        rw [← Int.natAbs_of_nonneg hwn_nn]; exact_mod_cast Nat.gcd_dvd_right _ _
      have h2 : (Nat.gcd w.re.natAbs w.norm.natAbs : ℤ) ∣ w.re :=
        Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have h3 : (Nat.gcd w.re.natAbs w.norm.natAbs : ℤ) ∣ w.im ^ 2 := by
        have : w.im ^ 2 = w.norm - w.re ^ 2 := by rw [gnorm_eq]; ring
        rw [this]; exact dvd_sub h1 (dvd_pow h2 (by norm_num))
      rw [← Int.natAbs_sq] at h3; exact_mod_cast h3
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_one_of_dvd_one ((hcop_rw.symm.pow_left 2).gcd_eq_one ▸ Nat.dvd_gcd hg (Nat.gcd_dvd_left _ _)))
  set m := w.norm.natAbs
  set q := m / d₀
  have hq_mul : d₀ * q = m := Nat.mul_div_cancel' hd₀_dvd
  have hq_pos : 0 < q := by by_contra h0; push Not at h0; interval_cases q; simp at hq_mul; omega
  have hq_odd : Odd q := by rw [← hq_mul] at hm_odd; exact (Nat.odd_mul.mp hm_odd).2
  have hcop_re_q : Nat.Coprime w.re.natAbs q := hcop_re.coprime_dvd_right ⟨d₀, by linarith⟩
  set S : Finset ℕ := (Finset.Icc (1 : ℕ) (K / d₀)).filter
    (fun k₁ : ℕ => w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), (c : ℤ)⟩ : GaussianInt))
  have hmod_eq : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ % q = k₂ % q := by
    intro k₁ hk₁ k₂ hk₂
    rcases (Finset.mem_filter.mp hk₁).2 with ⟨z₁, hz₁⟩
    rcases (Finset.mem_filter.mp hk₂).2 with ⟨z₂, hz₂⟩
    have hdiff : w * (z₁ - z₂) = (⟨(2 * (d₀ : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))), 0⟩ : GaussianInt) := by
      rw [mul_sub, ← hz₁, ← hz₂]
      apply Zsqrtd.ext
      · simp; ring
      · simp
    have hmul_star : (w.norm : ℤ) * (z₁ - z₂).re = 2 * (d₀ : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) * w.re := by
      have h1 := congrArg (fun g => (star w * g).re) hdiff
      have hL : (star w * (w * (z₁ - z₂))).re = w.norm * (z₁ - z₂).re := by
        have hst : star w * w = (w.norm : GaussianInt) := by rw [mul_comm]; exact mul_star_eq_norm w
        rw [← mul_assoc, hst]; simp
      have hR : (star w * (⟨2 * (d₀ : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)), 0⟩ : GaussianInt)).re =
          2 * (d₀ : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) * w.re := by simp; ring
      rw [hL, hR] at h1; exact h1
    have hdvd_m : ((d₀ * q : ℕ) : ℤ) ∣ (d₀ : ℤ) * ((2 * w.re) * ((k₁ : ℤ) - (k₂ : ℤ))) := by
      refine ⟨(z₁ - z₂).re, ?_⟩
      rw [hq_mul, Int.natAbs_of_nonneg hwn_nn]
      linarith [hmul_star]
    have hdvd_q : (q : ℤ) ∣ (2 * w.re) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      rcases hdvd_m with ⟨t, ht⟩
      refine ⟨t, mul_left_cancel₀ (by exact_mod_cast (by omega : d₀ ≠ 0) : (d₀ : ℤ) ≠ 0) ?_⟩
      push_cast at ht; linarith
    have hcop2re : IsCoprime (q : ℤ) (2 * w.re) := by
      have h1 : Nat.Coprime q (2 * w.re.natAbs) := (Nat.coprime_two_right.mpr hq_odd).mul_right hcop_re_q.symm
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Int.natAbs_mul]; simpa using h1
    have hdvd_diff : (q : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := hcop2re.dvd_of_dvd_mul_left hdvd_q
    have hzm : ((k₁ : ℕ) : ZMod q) = ((k₂ : ℕ) : ZMod q) := by
      have hsub := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k₁ : ℤ) - (k₂ : ℤ)) q).mpr hdvd_diff
      simp only [Int.cast_sub, Int.cast_natCast] at hsub; exact sub_eq_zero.mp hsub
    exact (ZMod.natCast_eq_natCast_iff' k₁ k₂ q).mp hzm
  by_cases hne : S.Nonempty
  · have hinj : Set.InjOn (fun k : ℕ => k / q) (S : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hqeq
      have hr := hmod_eq k₁ hk₁ k₂ hk₂
      have h1 := Nat.div_add_mod k₁ q; have h2 := Nat.div_add_mod k₂ q
      dsimp only at hqeq; rw [hqeq, hr] at h1; exact h1.symm.trans h2
    have hmaps : ∀ k ∈ S, k / q ∈ Finset.Icc 0 ((K / d₀) / q) := fun k hk =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
    have hcard := Finset.card_le_card_of_injOn (fun k : ℕ => k / q) hmaps hinj
    rw [Nat.card_Icc, Nat.sub_zero, Nat.div_div_eq_div_mul, hq_mul] at hcard
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Count of `w ∈ primaryPrimitiveSet M` with `d₀ ∣ w.norm.natAbs`. -/
private lemma card_primaryPrimitiveSet_norm_dvd_le {M d₀ : ℕ} (hM : 1 ≤ M) (hd₀ : 1 ≤ d₀) :
    (((primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs)).card : ℝ) ≤
      (d₀.divisors.card : ℝ) * (2 * (M : ℝ) / (d₀ : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) := by
  by_cases hle : d₀ ≤ 2 * M
  · set J := 2 * M / d₀
    have hJ1 : 1 ≤ J := (Nat.le_div_iff_mul_le hd₀).mpr (by linarith)
    have hmaps : ∀ w ∈ (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs),
        w.norm.natAbs / d₀ ∈ Finset.Icc 1 J := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwP, hdvd⟩
      have hpp := mem_primaryPrimitiveSet_iff.mp hwP
      have hwn_nn : 0 ≤ w.norm := by omega
      have hwn_le : w.norm.natAbs ≤ 2 * M := by exact_mod_cast (Int.natAbs_of_nonneg hwn_nn ▸ hpp.2.1)
      have hwn_ge : M ≤ w.norm.natAbs := by exact_mod_cast (Int.natAbs_of_nonneg hwn_nn ▸ hpp.1)
      have hq_mul : d₀ * (w.norm.natAbs / d₀) = w.norm.natAbs := Nat.mul_div_cancel' hdvd
      have hj1 : 1 ≤ w.norm.natAbs / d₀ := by
        by_contra h0; push Not at h0; interval_cases (w.norm.natAbs / d₀); simp at hq_mul; omega
      exact Finset.mem_Icc.mpr ⟨hj1, (Nat.le_div_iff_mul_le hd₀).mpr (by linarith)⟩
    have hfib : (((primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs)).card : ℝ) =
        ∑ j ∈ Finset.Icc 1 J,
          ((((primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs)).filter
            (fun w => w.norm.natAbs / d₀ = j)).card : ℝ) := by
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps]
    rw [hfib]
    have hper_j : ∀ j ∈ Finset.Icc 1 J,
        ((((primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs)).filter
          (fun w => w.norm.natAbs / d₀ = j)).card : ℝ) ≤
        (d₀.divisors.card : ℝ) * (j.divisors.card : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      set F := ((primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs)).filter
        (fun w => w.norm.natAbs / d₀ = j)
      by_cases hodd : Odd (d₀ * j)
      · have hF_spec : ∀ w ∈ F, IsPrimary w ∧ IsPrimitive w ∧ w.norm = ((d₀ * j : ℕ) : ℤ) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hw1, hj_eq⟩
          rcases Finset.mem_filter.mp hw1 with ⟨hwP, hdvd⟩
          have hpp := mem_primaryPrimitiveSet_iff.mp hwP
          have hwn_nn : 0 ≤ w.norm := by omega
          have heq_nat : w.norm.natAbs = d₀ * j := by rw [← hj_eq, Nat.mul_div_cancel' hdvd]
          exact ⟨hpp.2.2.1, hpp.2.2.2, by rw [← Int.natAbs_of_nonneg hwn_nn, heq_nat]⟩
        have h1 := card_primaryPrimitive_norm_eq_le_divisors (m := d₀ * j) (by nlinarith) hodd hF_spec
        have h2 := card_divisors_mul_le d₀ j
        exact_mod_cast h1.trans h2
      · have hemp : F = ∅ := by
          ext w; simp only [F, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hwP, hdvd⟩, hj_eq⟩
          have hpp := mem_primaryPrimitiveSet_iff.mp hwP
          have hwn_nn : 0 ≤ w.norm := by omega
          have heq_nat : w.norm.natAbs = d₀ * j := by rw [← hj_eq, Nat.mul_div_cancel' hdvd]
          have hre_odd : ¬ (2 : ℤ) ∣ w.re := by intro hd; have := Int.emod_eq_zero_of_dvd hd; linarith [hpp.2.2.1.1]
          have him_even : (2 : ℤ) ∣ w.im := Int.dvd_of_emod_eq_zero hpp.2.2.1.2.1
          have hnot2 : ¬ (2 : ℤ) ∣ w.norm := by
            rw [gnorm_eq]; intro hd
            have h3 : (2 : ℤ) ∣ w.re * w.re := by
              have : w.re * w.re = w.re ^ 2 + w.im ^ 2 - w.im ^ 2 := by ring
              rw [this]; exact dvd_sub hd (dvd_pow him_even (by norm_num))
            exact hre_odd (Int.prime_two.dvd_or_dvd h3 |>.elim id id)
          have hodd_w : Odd w.norm.natAbs := by
            rw [Nat.odd_iff]; by_contra hev
            exact hnot2 (by rw [← Int.natAbs_of_nonneg hwn_nn]; exact_mod_cast (by omega : 2 ∣ w.norm.natAbs))
          exact hodd (heq_nat ▸ hodd_w)
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    have hJ_le : (J : ℝ) ≤ 2 * (M : ℝ) / (d₀ : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hd₀)]
      exact_mod_cast Nat.div_mul_le_self (2 * M) d₀
    have hlogJ_le : Real.log (J : ℝ) + 1 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
      have hle2M : (J : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast Nat.div_le_self (2 * M) d₀
      linarith [Real.log_le_log (by exact_mod_cast hJ1 : (0 : ℝ) < (J : ℝ)) hle2M]
    have hlogJ_nn : 0 ≤ Real.log (J : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      linarith [Real.log_nonneg h1]
    calc _ ≤ ∑ j ∈ Finset.Icc 1 J, (d₀.divisors.card : ℝ) * (j.divisors.card : ℝ) := Finset.sum_le_sum hper_j
      _ = (d₀.divisors.card : ℝ) * ∑ j ∈ Finset.Icc 1 J, (j.divisors.card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (d₀.divisors.card : ℝ) * ((J : ℝ) * (Real.log (J : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_divisors_card_le hJ1) (Nat.cast_nonneg _)
      _ ≤ (d₀.divisors.card : ℝ) * ((2 * (M : ℝ) / (d₀ : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hJ_le hlogJ_le hlogJ_nn (by positivity)) (Nat.cast_nonneg _)
      _ = (d₀.divisors.card : ℝ) * (2 * (M : ℝ) / (d₀ : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) := by ring
  · have hemp : (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hwP, hdvd⟩
      have hpp := mem_primaryPrimitiveSet_iff.mp hwP
      have hwn_nn : 0 ≤ w.norm := by omega
      have hwn_pos : 0 < w.norm.natAbs := by omega
      have hwn_le : w.norm.natAbs ≤ 2 * M := by exact_mod_cast (Int.natAbs_of_nonneg hwn_nn ▸ hpp.2.1)
      have := Nat.le_of_dvd hwn_pos hdvd; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have h1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
    have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by linarith [Real.log_nonneg h1]
    positivity

/-- Uniform Type I bilinear-to-Gaussian reduction (`α ≡ 1`, `|β r| ≤ 1` supported on `oddSqfModuli D`)
with sharp non-coprime tail (no `C_div = X^ε` loss). -/
theorem boxRoughCount_bilinear_sub_gaussPos_typeI_le {X z₀ M D : ℕ} {Cd : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hM : 1 ≤ M) (hCd_pos : 0 < Cd)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cd * (n : ℝ) ^ ((1 : ℝ) / 20))
    (β : ℕ → ℝ) (hβ : ∀ r, |β r| ≤ 1) (hβ_supp : ∀ r, r ∉ oddSqfModuli D → β r = 0) :
    |(∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then β r * (boxRoughCount X z₀ (m * r) : ℝ) else 0) -
      (∑ z ∈ zBox X M, β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z)| ≤
      8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ)) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) +
      16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
  set boxPairs := Finset.Icc (1 : ℕ) (boxK X) ×ˢ boxRoughs X z₀
  set S_arith : ℝ := ∑ kb ∈ boxPairs,
    ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
      β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)
  set S_gauss : ℝ := ∑ kb ∈ boxPairs,
    ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
      β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)
  have hLHS_eq : (∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then β r * (boxRoughCount X z₀ (m * r) : ℝ) else 0) = S_arith := by
    have h1 : ∀ m ∈ Finset.Icc M (2 * M), ∀ r ∈ Finset.Icc 1 (X / M),
        (if 2 ≤ m * r ∧ m * r ≤ X then β r * (boxRoughCount X z₀ (m * r) : ℝ) else 0) =
        ∑ kb ∈ boxPairs, if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then β r else 0 := by
      intro m _ r _
      by_cases hmr : 2 ≤ m * r ∧ m * r ≤ X
      · rw [ite_eq_left hmr, boxRoughCount_eq_sum_pairs]
        dsimp only [boxPairs]
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      · rw [ite_eq_right hmr]; symm
        refine Finset.sum_eq_zero fun kb hkb => ?_
        have hkb' := Finset.mem_product.mp hkb
        have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
        exact ite_eq_right fun (heq : (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r) => hmr ⟨heq ▸ hbnd.1, heq ▸ hbnd.2.1⟩
    rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun r hr => h1 m hm r hr))]
    have hswap : ∀ m ∈ Finset.Icc M (2 * M),
        (∑ r ∈ Finset.Icc 1 (X / M), ∑ kb ∈ boxPairs,
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then β r else 0) =
        ∑ kb ∈ boxPairs, ∑ r ∈ Finset.Icc 1 (X / M),
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then β r else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    dsimp only [S_arith]
    refine Finset.sum_congr rfl fun kb hkb => ?_
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.mp hm
    by_cases hdvd : m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4
    · rw [ite_eq_left hdvd]
      set q := ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m
      have hmq : m * q = (2 * kb.1) ^ 2 + kb.2 ^ 4 := Nat.mul_div_cancel' hdvd
      have hq1 : 1 ≤ q := by by_contra h0; push Not at h0; interval_cases q; simp at hmq; omega
      have hq_le : q ≤ X / M := (Nat.le_div_iff_mul_le hM).mpr (by
        calc q * M ≤ q * m := Nat.mul_le_mul_left q hm'.1
          _ = m * q := mul_comm _ _
          _ ≤ X := hmq ▸ hbnd.2.1)
      rw [Finset.sum_eq_single q]
      · exact ite_eq_left hmq.symm
      · intro r _ hne; exact ite_eq_right fun heq => hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (heq.symm.trans hmq.symm))
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hq1, hq_le⟩) hnot
    · rw [ite_eq_right hdvd]; exact Finset.sum_eq_zero fun r _ => ite_eq_right fun heq => hdvd ⟨r, heq⟩
  have hRHS_eq : (∑ z ∈ zBox X M, β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) = S_gauss := by
    have hexp : (∑ z ∈ zBox X M, β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) =
        ∑ w ∈ primaryPrimitiveSet M, ∑ kb ∈ boxPairs, ∑ z ∈ zBox X M,
          if w * z = (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) then β z.norm.natAbs else 0 := by
      have h1 : ∀ z ∈ zBox X M,
          β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z =
          ∑ w ∈ primaryPrimitiveSet M, ∑ kb ∈ boxPairs,
            if w * z = (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) then β z.norm.natAbs else 0 := by
        intro z _; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold gaussPosWeight; dsimp only [boxPairs]
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp, Finset.sum_comm]
    dsimp only [S_gauss]
    refine Finset.sum_congr rfl fun kb hkb => ?_
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' := mem_primaryPrimitiveSet_iff.mp hw
    have hw_ne0 : w ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hw'; omega
    have hwn_pos : (0 : ℤ) < w.norm := by omega
    by_cases hdvd : w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)
    · rw [ite_eq_left hdvd]
      rcases hdvd with ⟨z0, hz0_eq⟩
      have hnorm_eq : w.norm * z0.norm = ((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℤ) := by
        have h1 : (w * z0).norm = w.norm * z0.norm := Zsqrtd.norm_mul w z0
        rw [← hz0_eq, gnorm_eq] at h1; dsimp only at h1
        linarith [show ((kb.2 : ℤ) ^ 2) ^ 2 = (kb.2 : ℤ) ^ 4 by ring]
      have hz0_norm_pos : (1 : ℤ) ≤ z0.norm := by
        have hpos : (0 : ℤ) < w.norm * z0.norm := by
          rw [hnorm_eq]; exact_mod_cast (by omega : 0 < (2 * kb.1) ^ 2 + kb.2 ^ 4)
        nlinarith only [hpos, hwn_pos]
      have hnat_mul : w.norm.natAbs * z0.norm.natAbs = (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
        have h1 : ((w.norm.natAbs * z0.norm.natAbs : ℕ) : ℤ) = ((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℤ) := by
          push_cast; rw [abs_of_nonneg hwn_pos.le, abs_of_nonneg (by omega : 0 ≤ z0.norm)]; exact hnorm_eq
        exact_mod_cast h1
      have hz0_mem : z0 ∈ zBox X M := mem_zBox_iff.mpr ⟨hz0_norm_pos, by
        have hwM : M ≤ w.norm.natAbs := by exact_mod_cast (Int.natAbs_of_nonneg hwn_pos.le ▸ hw'.1)
        have hle_nat : z0.norm.natAbs ≤ X / M := (Nat.le_div_iff_mul_le hM).mpr (by
          calc z0.norm.natAbs * M ≤ z0.norm.natAbs * w.norm.natAbs := Nat.mul_le_mul_left _ hwM
            _ = (2 * kb.1) ^ 2 + kb.2 ^ 4 := by rw [mul_comm, hnat_mul]
            _ ≤ X := hbnd.2.1)
        have : (z0.norm.natAbs : ℤ) ≤ (X / M : ℤ) := by exact_mod_cast hle_nat
        rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ z0.norm)] at this⟩
      have hz0_div : z0.norm.natAbs = ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs := by
        rw [← hnat_mul, Nat.mul_div_cancel_left _ (by omega : 0 < w.norm.natAbs)]
      rw [Finset.sum_eq_single z0]
      · rw [ite_eq_left hz0_eq.symm, hz0_div]
      · intro z _ hne; exact ite_eq_right fun heq => hne (mul_left_cancel₀ hw_ne0 (heq.trans hz0_eq))
      · intro hnot; exact absurd hz0_mem hnot
    · rw [ite_eq_right hdvd]; exact Finset.sum_eq_zero fun z _ => ite_eq_right fun heq => hdvd ⟨z, heq.symm⟩
  -- Coprime pairs cancel identically by `gaussian_factorization_of_a2_plus_b4`
  have hcop_cancel : ∀ kb ∈ boxPairs, Nat.Coprime (2 * kb.1) kb.2 →
      (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
      (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
          β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) = 0 := by
    intro kb hkb hcop
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    have heq_sum : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
          β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) =
        ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m) := by
      refine Finset.sum_bij (fun w _ => w.norm.natAbs) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        have hpp := mem_primaryPrimitiveSet_iff.mp hw'.1
        have hwn_nn : 0 ≤ w.norm := by omega
        have hm_icc : w.norm.natAbs ∈ Finset.Icc M (2 * M) := Finset.mem_Icc.mpr
          ⟨by exact_mod_cast (Int.natAbs_of_nonneg hwn_nn ▸ hpp.1),
           by exact_mod_cast (Int.natAbs_of_nonneg hwn_nn ▸ hpp.2.1)⟩
        have hdvd : w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          rcases hw'.2 with ⟨z, hz⟩
          have h1 : (w * z).norm = w.norm * z.norm := Zsqrtd.norm_mul w z
          rw [← hz, gnorm_eq] at h1; dsimp only at h1
          have h2 : (2 * (kb.1 : ℤ)) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2 = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at h1
          have hzn_nn : 0 ≤ z.norm := by nlinarith only [h1, hpp.1, hM, Nat.zero_le ((2 * kb.1) ^ 2 + kb.2 ^ 4)]
          have h3 : ((w.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1.symm
          exact ⟨z.norm.natAbs, (by exact_mod_cast h3 : w.norm.natAbs * z.norm.natAbs = _).symm⟩
        exact Finset.mem_filter.mpr ⟨hm_icc, hdvd⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw1' := Finset.mem_filter.mp hw₁; have hw2' := Finset.mem_filter.mp hw₂
        have hpp1 := mem_primaryPrimitiveSet_iff.mp hw1'.1; have hpp2 := mem_primaryPrimitiveSet_iff.mp hw2'.1
        have hwn1_nn : 0 ≤ w₁.norm := by omega
        have hwn2_nn : 0 ≤ w₂.norm := by omega
        have hdvd : w₁.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          rcases hw1'.2 with ⟨z, hz⟩
          have h1 : (w₁ * z).norm = w₁.norm * z.norm := Zsqrtd.norm_mul w₁ z
          rw [← hz, gnorm_eq] at h1; dsimp only at h1
          have h2 : (2 * (kb.1 : ℤ)) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2 = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at h1
          have hzn_nn : 0 ≤ z.norm := by nlinarith only [h1, hpp1.1, hM, Nat.zero_le ((2 * kb.1) ^ 2 + kb.2 ^ 4)]
          have h3 : ((w₁.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; rw [abs_of_nonneg hwn1_nn, abs_of_nonneg hzn_nn]; exact h1.symm
          exact ⟨z.norm.natAbs, (by exact_mod_cast h3 : w₁.norm.natAbs * z.norm.natAbs = _).symm⟩
        obtain ⟨w0, _, huniq⟩ := gaussian_factorization_of_a2_plus_b4 (a := 2 * kb.1) (b := kb.2)
          (d := w₁.norm.natAbs) (even_two_mul kb.1) hbnd.2.2 hcop hdvd
        have h1eq : w₁ = w0 := huniq w₁ ⟨hpp1.2.2.1, hw1'.2, (Int.natAbs_of_nonneg hwn1_nn).symm⟩
        have h2eq : w₂ = w0 := huniq w₂ ⟨hpp2.2.2.1, hw2'.2, by rw [← Int.natAbs_of_nonneg hwn2_nn, heq]⟩
        exact h1eq.trans h2eq.symm
      · intro m hm
        have hm' := Finset.mem_filter.mp hm; have hm_icc := Finset.mem_Icc.mp hm'.1
        obtain ⟨w, ⟨hw_pri, hw_dvd, hw_norm⟩, _⟩ :=
          gaussian_factorization_of_a2_plus_b4 (a := 2 * kb.1) (b := kb.2) (d := m)
            (even_two_mul kb.1) hbnd.2.2 hcop hm'.2
        have hα_prim : IsPrimitive (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) := by
          unfold IsPrimitive
          rw [Int.gcd, show (2 * (kb.1 : ℤ)).natAbs = 2 * kb.1 by exact_mod_cast Int.natAbs_natCast (2 * kb.1),
            show ((kb.2 : ℤ) ^ 2).natAbs = kb.2 ^ 2 by exact_mod_cast Int.natAbs_natCast (kb.2 ^ 2)]
          exact hcop.pow_right 2
        have hw_pp : w ∈ primaryPrimitiveSet M := mem_primaryPrimitiveSet_iff.mpr
          ⟨by rw [hw_norm]; exact_mod_cast hm_icc.1, by rw [hw_norm]; exact_mod_cast hm_icc.2,
           hw_pri, isPrimitive_of_dvd hw_dvd hα_prim⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hw_pp, hw_dvd⟩, by rw [hw_norm]; exact Int.natAbs_natCast m⟩
    rw [heq_sum, sub_self]
  rw [hLHS_eq, hRHS_eq]
  dsimp only [S_arith, S_gauss]
  rw [← Finset.sum_sub_distrib]
  have hfilt :
      (∑ kb ∈ boxPairs,
        ((∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
         (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)))) =
      ∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        ((∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
         (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun kb hkb => ?_
    by_cases hc : Nat.Coprime (2 * kb.1) kb.2
    · rw [ite_eq_right (not_not.mpr hc)]; exact hcop_cancel kb hkb hc
    · rw [ite_eq_left hc]
  rw [hfilt]
  -- Split into arithmetic non-coprime count + Gaussian non-coprime count
  have hsplit_abs :
      |∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        ((∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
         (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)))| ≤
      (∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        (((Finset.Icc (1 : ℕ) (2 * M)).filter (fun m =>
          m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D)).card : ℝ)) +
      (∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        (((primaryPrimitiveSet M).filter (fun w =>
          w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs ∈ oddSqfModuli D)).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun kb _ => ?_)
    have h1 : |∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)| ≤
        (((Finset.Icc (1 : ℕ) (2 * M)).filter (fun m =>
          m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D)).card : ℝ) := by
      have hsub : (Finset.Icc M (2 * M)).filter (fun m =>
            m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D) ⊆
          (Finset.Icc (1 : ℕ) (2 * M)).filter (fun m =>
            m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D) := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; exact ⟨⟨by omega, hm.1.2⟩, hm.2⟩
      have hrew : (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) =
          ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m =>
            m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m) := by
        symm; refine Finset.sum_subset (fun m hm => by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
          (fun m hm hnot => hβ_supp _ (fun hmem => hnot (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, hmem⟩)))
      rw [hrew]
      calc _ ≤ ∑ _m ∈ (Finset.Icc M (2 * M)).filter (fun m =>
                m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D), (1 : ℝ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hβ _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub
    have h2 : |∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
          β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)| ≤
        (((primaryPrimitiveSet M).filter (fun w =>
          w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs ∈ oddSqfModuli D)).card : ℝ) := by
      have hrew : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt)),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) =
          ∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
            w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) ∧
            ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs ∈ oddSqfModuli D),
            β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs) := by
        symm; refine Finset.sum_subset (fun w hw => by simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)
          (fun w hw hnot => hβ_supp _ (fun hmem => hnot (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, hmem⟩)))
      rw [hrew]
      calc _ ≤ ∑ _w ∈ (primaryPrimitiveSet M).filter (fun w =>
                w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) ∧
                ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs ∈ oddSqfModuli D), (1 : ℝ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => hβ _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  -- Bound the arithmetic part directly via `noncoprime_sqf_quotient_count_le` at `R = 2 * M`
  have harith := noncoprime_sqf_quotient_count_le (X := X) (z₀ := z₀) (R := 2 * M) (D := D)
    hX hz₀ (by omega) hCd_pos hdiv
  -- Bound the Gaussian part via `d₀ = Nat.gcd (2 * k) (b^2)` and `d₀ ∣ w.norm.natAbs`
  have hgauss :
      (∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        (((primaryPrimitiveSet M).filter (fun w =>
          w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs ∈ oddSqfModuli D)).card : ℝ)) ≤
      16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
    set P₂ := boxP2 X; set K := boxK X
    set S_g : Finset ((ℕ × ℕ) × GaussianInt) :=
      ((boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).sigma
        (fun kb => (primaryPrimitiveSet M).filter (fun w =>
          w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs ∈ oddSqfModuli D))).map
        ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
    set T_g : Finset (ℕ × ℕ × GaussianInt × ℕ) :=
      (Finset.Icc z₀ (P₂ ^ 2)).biUnion fun d₀ =>
        ((Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2)).biUnion fun b =>
          ((primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs)).biUnion fun w =>
            ((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
              w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt))).image
              (fun k₁ => (d₀, b, w, k₁))
    have hSg_eq : (∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        (((primaryPrimitiveSet M).filter (fun w =>
          w ∣ (⟨(2 * (kb.1 : ℤ)), ((kb.2 : ℤ) ^ 2)⟩ : GaussianInt) ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs ∈ oddSqfModuli D)).card : ℝ)) = (S_g.card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1; dsimp only [S_g]; rw [Finset.card_map, Finset.card_sigma]
    have hcard_le : S_g.card ≤ T_g.card := by
      have hex : ∀ x ∈ S_g, ∃ y ∈ T_g,
          y.1 * y.2.2.2 = x.1.1 ∧ y.2.1 = x.1.2 ∧ y.2.2.1 = x.2 := by
        intro x hx
        dsimp only [S_g] at hx
        rcases Finset.mem_map.mp hx with ⟨⟨⟨k, b⟩, w⟩, hsig, hxeq⟩
        change ((k, b), w) = x at hxeq; subst hxeq
        rcases Finset.mem_sigma.mp hsig with ⟨hkb, hw⟩
        dsimp only at hkb hw
        rcases Finset.mem_filter.mp hkb with ⟨hkbP, hncop⟩
        rcases Finset.mem_product.mp hkbP with ⟨hkI, hbR⟩
        have hkI' := Finset.mem_Icc.mp hkI
        have hb' := mem_boxRoughs_iff.mp hbR
        have hbI' := Finset.mem_Icc.mp hb'.1
        have hhbnd := box_pair_bounds_and_odd hX hz₀ hkI hbR
        rcases Finset.mem_filter.mp hw with ⟨hwP, hwdvd, hdmem⟩
        have hpp := mem_primaryPrimitiveSet_iff.mp hwP
        have hd' := mem_oddSqfModuli_iff3.mp hdmem
        set d₀ := Nat.gcd (2 * k) (b ^ 2)
        have hb2_odd : Odd (b ^ 2) := hhbnd.2.2.pow
        have hd₀_dvd_2k : d₀ ∣ 2 * k := Nat.gcd_dvd_left _ _
        have hd₀_dvd_b2 : d₀ ∣ b ^ 2 := Nat.gcd_dvd_right _ _
        have hd₀_odd : Odd d₀ := by
          rcases hd₀_dvd_b2 with ⟨r, hr⟩; rw [hr] at hb2_odd; exact (Nat.odd_mul.mp hb2_odd).1
        have hd₀_dvd_k : d₀ ∣ k := (Nat.coprime_two_right.mpr hd₀_odd).dvd_of_dvd_mul_left hd₀_dvd_2k
        have hd₀_ne1 : d₀ ≠ 1 := fun h1 =>
          hncop ((Nat.coprime_iff_gcd_eq_one.mpr h1).coprime_dvd_right ⟨b, by ring⟩)
        have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left (b ^ 2) (by omega)
        have hmf_pr : Nat.Prime d₀.minFac := Nat.minFac_prime hd₀_ne1
        have hmf_ge : z₀ ≤ d₀.minFac := by
          by_contra hlt
          exact hb'.2 _ hmf_pr (by omega)
            (hmf_pr.dvd_of_dvd_pow ((Nat.minFac_dvd d₀).trans hd₀_dvd_b2))
        have hd₀_ge_z₀ : z₀ ≤ d₀ := hmf_ge.trans (Nat.minFac_le hd₀_pos)
        have hd₀_le_P2sq : d₀ ≤ P₂ ^ 2 :=
          (Nat.le_of_dvd (by nlinarith [hbI'.1, (box_params_ge hX).1]) hd₀_dvd_b2).trans
            (Nat.pow_le_pow_left hbI'.2 2)
        set k₁ := k / d₀; set c₁ := b ^ 2 / d₀
        have hk_eq : d₀ * k₁ = k := Nat.mul_div_cancel' hd₀_dvd_k
        have hb2_eq : d₀ * c₁ = b ^ 2 := Nat.mul_div_cancel' hd₀_dvd_b2
        have hwn_nn : 0 ≤ w.norm := by omega
        have hwn_pos : 0 < w.norm.natAbs := by omega
        have hwn_dvd_n : w.norm.natAbs ∣ (2 * k) ^ 2 + b ^ 4 := by
          rcases hwdvd with ⟨z, hz⟩
          have h1 : (w * z).norm = w.norm * z.norm := Zsqrtd.norm_mul w z
          rw [← hz, gnorm_eq] at h1; dsimp only at h1
          have h2 : (2 * (k : ℤ)) ^ 2 + ((b : ℤ) ^ 2) ^ 2 = (((2 * k) ^ 2 + b ^ 4 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at h1
          have hzn_nn : 0 ≤ z.norm := by nlinarith only [h1, hpp.1, hM, Nat.zero_le ((2 * k) ^ 2 + b ^ 4)]
          have h3 : ((w.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * k) ^ 2 + b ^ 4 : ℕ) : ℤ) := by
            push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1.symm
          exact ⟨z.norm.natAbs, (by exact_mod_cast h3 : w.norm.natAbs * z.norm.natAbs = _).symm⟩
        have hdm_eq : (((2 * k) ^ 2 + b ^ 4) / w.norm.natAbs) * w.norm.natAbs =
            d₀ ^ 2 * ((2 * k₁) ^ 2 + c₁ ^ 2) := by
          rw [Nat.div_mul_cancel hwn_dvd_n]
          have hb4 : b ^ 4 = (b ^ 2) ^ 2 := by ring
          rw [← hk_eq, hb4, ← hb2_eq]; ring
        have hd₀_dvd_wn : d₀ ∣ w.norm.natAbs :=
          dvd_of_sqf_mul_eq_sq_mul hd'.2.2.2 hwn_pos.ne' hd₀_pos.ne' hdm_eq
        have hk1_mem : k₁ ∈ (Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
            w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · by_contra h0; push Not at h0; interval_cases k₁; simp at hk_eq; omega
          · exact (Nat.le_div_iff_mul_le hd₀_pos).mpr (by rw [mul_comm, hk_eq]; exact hkI'.2)
          · rw [hk_eq]; simpa using hwdvd
        have hb_mem : b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX).1; omega, hbI'.2⟩, hd₀_dvd_b2⟩
        have hy_mem : (d₀, b, w, k₁) ∈ T_g :=
          Finset.mem_biUnion.mpr ⟨d₀, Finset.mem_Icc.mpr ⟨hd₀_ge_z₀, hd₀_le_P2sq⟩,
            Finset.mem_biUnion.mpr ⟨b, hb_mem,
              Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hwP, hd₀_dvd_wn⟩,
                Finset.mem_image.mpr ⟨k₁, hk1_mem, rfl⟩⟩⟩⟩
        exact ⟨(d₀, b, w, k₁), hy_mem, hk_eq, rfl, rfl⟩
      choose f hf_mem hf_k hf_b hf_w using hex
      have hinj : Set.InjOn (fun x => if h : x ∈ S_g then f x h else (0, 0, 0, 0)) (S_g : Set _) := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hx₁' := Finset.mem_coe.mp hx₁; have hx₂' := Finset.mem_coe.mp hx₂
        dsimp only at heq; rw [dite_eq_left hx₁', dite_eq_left hx₂'] at heq
        have hk1 := hf_k x₁ hx₁'; have hk2 := hf_k x₂ hx₂'
        have hb1 := hf_b x₁ hx₁'; have hb2 := hf_b x₂ hx₂'
        have hw1 := hf_w x₁ hx₁'; have hw2 := hf_w x₂ hx₂'
        rw [heq] at hk1 hb1 hw1
        exact Prod.ext (Prod.ext (hk1.symm.trans hk2) (hb1.symm.trans hb2)) (hw1.symm.trans hw2)
      have hmaps : Set.MapsTo (fun x => if h : x ∈ S_g then f x h else (0, 0, 0, 0)) (S_g : Set _) (T_g : Set _) :=
        fun x hx => by have hx' := Finset.mem_coe.mp hx; dsimp only; rw [dite_eq_left hx']; exact Finset.mem_coe.mpr (hf_mem x hx')
      exact Finset.card_le_card_of_injOn _ hmaps hinj
    have hTg_R : (T_g.card : ℝ) ≤
        16 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
          (P₂ : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
      have h1 : T_g.card ≤
          ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
            ∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
              ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs),
                ((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                  w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt))).card := by
        dsimp only [T_g]
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d₀ _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => Finset.card_image_le)
      have h1R : (T_g.card : ℝ) ≤
          ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
            ∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
              ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs),
                (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                  w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ) := by
        exact_mod_cast h1
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
        have h1' : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
        linarith [Real.log_nonneg h1']
      have hd0_le : ∀ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
          (∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
            ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs),
              (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ)) ≤
          (2 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (P₂ : ℝ)) *
            (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by
        intro d₀ hd₀
        have hd₀_1 : 1 ≤ d₀ := le_trans (by omega : 1 ≤ z₀) (Finset.mem_Icc.mp hd₀).1
        have hd₀_posR : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd₀_1
        have hper_w : ∀ b : ℕ, ∀ w ∈ (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs),
            (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
              w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ) ≤
            (K : ℝ) / (M : ℝ) + 1 := by
          intro b w hw
          rcases Finset.mem_filter.mp hw with ⟨hwP, hdvd⟩
          have hpp := mem_primaryPrimitiveSet_iff.mp hwP
          have hc := card_Icc_primary_dvd_scaled_le (K := K) (c := b ^ 2) hpp.2.2.1 hpp.2.2.2 hd₀_1 hdvd
          have hcast : (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
              w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ) ≤
              ((K / w.norm.natAbs : ℕ) : ℝ) + 1 := by exact_mod_cast hc
          have hwn_ge : (M : ℝ) ≤ (w.norm.natAbs : ℝ) := by
            have hnn : 0 ≤ w.norm := by omega
            exact_mod_cast (Int.natAbs_of_nonneg hnn ▸ hpp.1)
          have hdiv1 : ((K / w.norm.natAbs : ℕ) : ℝ) ≤ (K : ℝ) / (w.norm.natAbs : ℝ) := by
            rw [le_div_iff₀ (lt_of_lt_of_le hM_pos hwn_ge)]; exact_mod_cast Nat.div_mul_le_self K _
          have hdiv2 : (K : ℝ) / (w.norm.natAbs : ℝ) ≤ (K : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM_pos hwn_ge
          linarith
        have hsum_b :
            (∑ b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
              ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs),
                (((Finset.Icc (1 : ℕ) (K / d₀)).filter (fun k₁ : ℕ =>
                  w ∣ (⟨(2 * ((d₀ * k₁ : ℕ) : ℤ)), ((b ^ 2 : ℕ) : ℤ)⟩ : GaussianInt))).card : ℝ)) ≤
            ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) *
              ((d₀.divisors.card : ℝ) * (2 * (M : ℝ) / (d₀ : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) *
              ((K : ℝ) / (M : ℝ) + 1) := by
          calc _ ≤ ∑ _b ∈ (Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2),
                    ∑ _w ∈ (primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs), ((K : ℝ) / (M : ℝ) + 1) :=
                  Finset.sum_le_sum fun b _ => Finset.sum_le_sum (hper_w b)
            _ = (((Finset.Icc (1 : ℕ) P₂).filter (fun b => d₀ ∣ b ^ 2)).card : ℝ) *
                  (((primaryPrimitiveSet M).filter (fun w => d₀ ∣ w.norm.natAbs)).card : ℝ) *
                  ((K : ℝ) / (M : ℝ) + 1) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) *
                  ((d₀.divisors.card : ℝ) * (2 * (M : ℝ) / (d₀ : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) *
                  ((K : ℝ) / (M : ℝ) + 1) := by
                  have hb := card_Icc_dvd_sq_le (B := P₂) hd₀_1
                  have hw := card_primaryPrimitiveSet_norm_dvd_le hM hd₀_1
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hb hw (Nat.cast_nonneg _) (by positivity)) (by positivity)
        have hpow_eq : (d₀ : ℝ) ^ ((1 : ℝ) / 20) / (Real.sqrt (d₀ : ℝ) * (d₀ : ℝ)) =
            (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by
          rw [Real.sqrt_eq_rpow]
          have h32 : (d₀ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) = (d₀ : ℝ) ^ ((3 : ℝ) / 2) := by
            calc (d₀ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) = (d₀ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (d₀ : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hd₀_posR]; congr 1; norm_num
          rw [h32, ← Real.rpow_sub hd₀_posR]; congr 1; norm_num
        have hM_cancel : (2 * (M : ℝ) / (d₀ : ℝ)) * ((K : ℝ) / (M : ℝ) + 1) =
            2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ) := by
          field_simp [hM_pos.ne', hd₀_posR.ne']
        calc _ ≤ ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) *
                  ((d₀.divisors.card : ℝ) * (2 * (M : ℝ) / (d₀ : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) *
                  ((K : ℝ) / (M : ℝ) + 1) := hsum_b
          _ = ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (d₀.divisors.card : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
                ((2 * (M : ℝ) / (d₀ : ℝ)) * ((K : ℝ) / (M : ℝ) + 1)) := by ring
          _ = ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (d₀.divisors.card : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
                (2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ)) := by rw [hM_cancel]
          _ ≤ ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (Cd * (d₀ : ℝ) ^ ((1 : ℝ) / 20)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
                (2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ)) := by
                have hdiv0 := hdiv d₀ hd₀_1
                have hA : 0 ≤ (P₂ : ℝ) / Real.sqrt (d₀ : ℝ) := by positivity
                have hB : 0 ≤ (Real.log ((2 * M : ℕ) : ℝ) + 1) * (2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ)) := by positivity
                have hmul1 := mul_le_mul_of_nonneg_left hdiv0 hA
                have hmul2 := mul_le_mul_of_nonneg_right hmul1 hB
                linarith [show ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (d₀.divisors.card : ℝ) *
                    (Real.log ((2 * M : ℕ) : ℝ) + 1) * (2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ)) =
                    (((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (d₀.divisors.card : ℝ)) *
                    ((Real.log ((2 * M : ℕ) : ℝ) + 1) * (2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ))) by ring,
                  show ((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (Cd * (d₀ : ℝ) ^ ((1 : ℝ) / 20)) *
                    (Real.log ((2 * M : ℕ) : ℝ) + 1) * (2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ)) =
                    (((P₂ : ℝ) / Real.sqrt (d₀ : ℝ)) * (Cd * (d₀ : ℝ) ^ ((1 : ℝ) / 20))) *
                    ((Real.log ((2 * M : ℕ) : ℝ) + 1) * (2 * ((K : ℝ) + (M : ℝ)) / (d₀ : ℝ))) by ring]
          _ = (2 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (P₂ : ℝ)) *
                ((d₀ : ℝ) ^ ((1 : ℝ) / 20) / (Real.sqrt (d₀ : ℝ) * (d₀ : ℝ))) := by ring
          _ = (2 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (P₂ : ℝ)) *
                (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by rw [hpow_eq]
      calc (T_g.card : ℝ)
          ≤ ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2),
              (2 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (P₂ : ℝ)) *
                (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := h1R.trans (Finset.sum_le_sum hd0_le)
        _ = (2 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (P₂ : ℝ)) *
              ∑ d₀ ∈ Finset.Icc z₀ (P₂ ^ 2), (d₀ : ℝ) ^ (-(29 : ℝ) / 20) := by rw [← Finset.mul_sum]
        _ ≤ (2 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (P₂ : ℝ)) *
              (8 / ((z₀ : ℝ) ^ ((9 : ℝ) / 20))) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_29_20_tail_le (by omega)) (by positivity)
        _ = 16 * Cd * ((K : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
              (P₂ : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by ring
    rw [hSg_eq]
    exact (by exact_mod_cast hcard_le : (S_g.card : ℝ) ≤ (T_g.card : ℝ)).trans hTg_R
  exact hsplit_abs.trans (add_le_add harith hgauss)

end BilinearReductionTypeI


end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
